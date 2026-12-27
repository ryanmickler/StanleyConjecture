import StanleyConj.HookRibbonInitialDegreeSubstitution

/-!
# Rank factors with a prescribed constant pivot

Codex, `bdd_circular_facets.md` §2, Lemma 3 at 52e4bc7 (unpublished). We
add constants below the prescribed exponents to make the pivot
invertible at the origin. Over a prime field larger than the rank, the
terms at a common maximum cannot cancel.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset Matrix MvPolynomial
open scoped MonomialOrder

variable {E : Type} {m : MonomialOrder E} {q p r : ℕ} [Fact q.Prime]

/-- A sum of fewer than q monic polynomials over the prime field
attains its proposed upper degree if one summand does. -/
theorem monic_sum_degree {d : E →₀ ℕ} (g : Fin r → MvPolynomial E (ZMod q)) (hq : r < q)
    (hm : ∀ k, m.Monic (g k)) (hl : ∀ k, m.degree (g k) ≼[m] d) :
    (m.degree (∑ k, g k) ≼[m] d) ∧
    ((∃ k, m.degree (g k) = d) → (∑ k, g k) ≠ 0 ∧ m.degree (∑ k, g k) = d) := by
  classical
  have he := m.degree_sum_le.trans (Finset.sup_le (s := univ) fun i _ => hl i)
  refine ⟨he,?_⟩
  rintro ⟨k,hk⟩
  let T := univ.filter fun i => m.degree (g i) = d
  have ht : T.card < q := lt_of_le_of_lt (by simpa using card_le_univ T) hq
  have hp : 0 < T.card := card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  have hc : coeff d (∑ k, g k) = (T.card : ZMod q) := by
    unfold T
    rw [coeff_sum,← sum_boole]
    apply sum_congr rfl
    intro i _
    split
    next h => rw [← h]; exact hm i
    next h =>
      exact m.coeff_eq_zero_of_lt (lt_of_le_of_ne (hl i) (fun hh => h (m.toSyn.injective hh)))
  have hh : d ∈ (∑ k, g k).support := mem_support_iff.mpr (by
    rw [hc]
    exact fun h => Nat.not_dvd_of_pos_of_lt hp ht ((ZMod.natCast_eq_zero_iff _ _).mp h))
  exact ⟨fun h => by simp [h] at hh,m.toSyn.injective (le_antisymm he (m.le_degree hh))⟩

/-- A factor entry with exponent translated up by one variable
and a specified constant below it. -/
def factorEntry (e : E) (d : E →₀ ℕ) (a : ZMod q) :=
  monomial (d + Finsupp.single e 1) (1 : ZMod q) + C a

/-- The constant term does not alter the leading exponent. -/
theorem factorEntry_degree (m : MonomialOrder E) (e : E) (d : E →₀ ℕ) (a : ZMod q) :
    m.Monic (factorEntry e d a) ∧ m.degree (factorEntry e d a) = d + Finsupp.single e 1 := by
  classical
  have he := m.degree_monomial (d := d + Finsupp.single e 1) (1 : ZMod q)
  rw [ite_eq_right one_ne_zero] at he
  have hl : m.degree (C a : MvPolynomial E (ZMod q)) ≺[m]
      m.degree (monomial (d + Finsupp.single e 1) (1 : ZMod q)) := by
    rw [he,m.degree_C,map_zero,m.toSyn_lt_iff_ne_zero]
    rw [ne_eq,m.toSyn_eq_zero_iff]
    simp
  exact ⟨m.monic_monomial_one.add_of_lt hl,(m.degree_add_of_lt hl).trans he⟩

/-- Evaluation of a factor at the origin gives its prescribed constant. -/
theorem factorEntry_zero (e : E) (d : E →₀ ℕ) (a : ZMod q) :
    constantCoeff (factorEntry e d a) = a := by
  classical
  change coeff 0 (factorEntry e d a) = a
  rw [factorEntry,coeff_add]
  simp [coeff_monomial]

/-- The common shift in the rank factor substitution. -/
def factorShift (B : E →₀ ℕ) (e : E) :=
  B + Finsupp.single e 1 + Finsupp.single e 1

/-- The rank-r product has the required upper degree and attains
it if at least one of its rank-one terms is prescribed. -/
theorem rankFactor_degree (e : E) (B d : E →₀ ℕ) (u v : Fin r → E →₀ ℕ)
    (a b : Fin r → ZMod q) (hq : r < q)
    (h : ∀ k, u k + v k ≼[m] B + d) :
    let y := ∑ k, factorEntry e (u k) (a k) * factorEntry e (v k) (b k)
    (m.degree y ≼[m] factorShift B e + d) ∧
      ((∃ k, u k + v k = B + d) → y ≠ 0 ∧ m.degree y = factorShift B e + d) := by
  let g (k) := factorEntry e (u k) (a k) * factorEntry e (v k) (b k)
  have hm (k) : m.Monic (g k) :=
    (factorEntry_degree m _ _ _).1.mul (factorEntry_degree m _ _ _).1
  have hd (k) : m.degree (g k) =
      (u k + v k) + (Finsupp.single e 1 + Finsupp.single e 1) := by
    obtain ⟨h₁,e₁⟩ := factorEntry_degree m e (u k) (a k)
    obtain ⟨h₂,e₂⟩ := factorEntry_degree m e (v k) (b k)
    unfold g
    rw [m.degree_mul h₁.ne_zero h₂.ne_zero,e₁,e₂]
    ac_rfl
  have he : factorShift B e + d = (B + d) + (Finsupp.single e 1 + Finsupp.single e 1) := by
    unfold factorShift
    ac_rfl
  have hl (k) : m.degree (g k) ≼[m] factorShift B e + d := by
    rw [hd,he,map_add _ _ (_ + _),map_add _ (B+d)]
    exact add_le_add_left (h k) _
  obtain ⟨ha,hb⟩ := monic_sum_degree g hq hm hl
  exact ⟨ha,fun ⟨k,hk⟩ => hb ⟨k,by rw [hd,hk,he]⟩⟩

end SymFun.HookRibbon.Circular
