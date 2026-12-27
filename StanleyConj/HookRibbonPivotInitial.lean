import StanleyConj.HookRibbonPivotRadical
import StanleyConj.HookRibbonFaceCharacter

/-!
# A single initial ideal for the hook fibre and circular complex

The reduced fibre has already been identified. A squarefree initial
ideal for the scheme fibre therefore proves both the missing scheme
identity and the initial ideal for the reduced circular complex.

The leading monomial conditions can be proved on different ideals.
For a nonface it suffices to construct a relation in the fibre using
the two compositions and the excluded minors. For a face one can
exclude leading terms in the vanishing ideal of the circular complex.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo MvPolynomial Pivot
open scoped MonomialOrder

variable {E : Type*} {m : MonomialOrder E} {I J : Ideal (MvPolynomial E ℂ)}

/-- If two nested ideals have the same leading exponents, they agree.
Subtract a multiple of an element of the smaller ideal to cancel the
leading coefficient and induct in the monomial order. -/
theorem eq_of_leading_exponents (hIJ : I ≤ J)
    (h : ∀ f ∈ J, f ≠ 0 → ∃ g ∈ I, g ≠ 0 ∧ m.degree g = m.degree f) :
    I = J := by
  have aux : ∀ c : m.syn, ∀ f ∈ J, m.toSyn (m.degree f) = c → f ∈ I := by
    intro c
    induction c using WellFoundedLT.induction with | ind c ih
    intro f hf hc
    subst c
    by_cases hf0 : f = 0
    · exact hf0 ▸ I.zero_mem
    obtain ⟨g, hg, hg0, hd⟩ := h f hf hf0
    let t := coeff (m.degree f) f / coeff (m.degree f) g
    have ht : t • g ∈ I := I.smul_of_tower_mem t hg
    have hs : f - t • g ∈ I := by
      by_cases hz : f - t • g = 0
      · rw [hz]
        exact I.zero_mem
      refine ih (m.toSyn (m.degree (f - t • g))) ?_ _ (J.sub_mem hf (hIJ ht)) rfl
      apply lt_of_le_of_ne
      · apply MonomialOrder.degree_sub_le.trans
        refine sup_le le_rfl (MonomialOrder.degree_smul_le.trans ?_)
        rw [hd]
      · intro he
        have hm := m.coeff_degree_ne_zero_iff.mpr hz
        rw [m.toSyn.injective he, coeff_sub, coeff_smul, smul_eq_mul] at hm
        have hcg : coeff (m.degree f) g ≠ 0 := hd ▸ m.coeff_degree_ne_zero_iff.mpr hg0
        exact hm (sub_eq_zero.mpr (div_mul_cancel₀ _ hcg).symm)
    simpa only [sub_add_cancel] using I.add_mem hs ht
  exact le_antisymm hIJ (fun f hf => aux _ f hf rfl)

/-- A squarefree initial ideal implies reducedness. A nonzero power
of a polynomial has the same leading support as the polynomial. -/
theorem SquarefreeInitial.isRadical [DecidableEq E] {Δ : Finset (Finset E)}
    (h : SquarefreeInitial m I Δ) : I.IsRadical := by
  rw [← Ideal.radical_eq_iff, eq_comm]
  apply eq_of_leading_exponents (m := m) Ideal.le_radical
  intro f hf hf0
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hf
  have hpow : f ^ (n+1) ∈ I := by rw [pow_succ']; exact I.mul_mem_left _ hn
  have hs := (h _).mpr ⟨_, hpow, pow_ne_zero _ hf0, rfl⟩
  rw [m.degree_pow, Finsupp.support_smul_eq (Nat.succ_ne_zero _)] at hs
  exact (h _).mp hs

variable {a b : ℕ}

/-- The initial ideal in the hook chamber, now for the scheme fibre
before taking the radical. The target faces are the ordinary circular
faces of rank sum `p-1`. -/
def PivotSquarefreeInitial (a b : ℕ) : Prop :=
  ∃ m : MonomialOrder.{0,0} (NCoord (a+b+1)),
    SquarefreeInitial m (fibreIdeal a b)
      ((circularFaces a b).image (Finset.map siteEquiv.toEmbedding))

/-- The single initial ideal assertion is equivalent to the scheme
fibre identity together with the ordinary circular initial ideal. -/
theorem pivotSquarefreeInitial_iff :
    PivotSquarefreeInitial a b ↔ PivotFibre a b ∧ CircularSquarefreeInitial a b := by
  constructor
  · rintro ⟨m, hm⟩
    have hf := pivotFibre_iff_isRadical.mpr hm.isRadical
    change fibreIdeal a b = Zideal a b at hf
    rw [hf] at hm
    exact ⟨hf, m, hm⟩
  · rintro ⟨hf, m, hm⟩
    change fibreIdeal a b = Zideal a b at hf
    exact ⟨m, hf.symm ▸ hm⟩

/-- It is enough to produce the nonface leading terms in the
contracted ideal and exclude face leading terms on the reduced set.
The latter test uses only the rank-bounded pairs of matrices. -/
theorem pivotSquarefreeInitial_of_bounds (m : MonomialOrder.{0,0} (NCoord (a+b+1)))
    (lower : ∀ d : NCoord (a+b+1) →₀ ℕ,
      d.support ∉ (circularFaces a b).image (Finset.map siteEquiv.toEmbedding) →
        ∃ f ∈ fibreIdeal a b, f ≠ 0 ∧ m.degree f = d)
    (upper : ∀ f ∈ Zideal a b, f ≠ 0 →
      (m.degree f).support ∉ (circularFaces a b).image (Finset.map siteEquiv.toEmbedding)) :
    PivotSquarefreeInitial a b := by
  refine ⟨m, fun d => ⟨lower d, ?_⟩⟩
  rintro ⟨f, hf, hf0, rfl⟩
  exact upper f (pivotFibre_le_Zideal a b hf) hf0

end SymFun.HookRibbon.Circular
