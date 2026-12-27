import StanleyConj.HookRibbonInitialSeparatedCosts

/-!
# Detecting standard monomials by substitution

For the single-rectangle argument of Codex, `bdd_circular_facets.md` §2,
Lemma 3 at 52e4bc7 (unpublished). The variable exponents can all be
translated by the same amount because ordinary degree is the first
comparison.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset MvPolynomial
open scoped MonomialOrder

variable {E K : Type} [Field K] {m : MonomialOrder E} {B : E →₀ ℕ}
  {Y : E → MvPolynomial E K} {f : MvPolynomial E K}

/-- The degree predicted for the image of a monomial. -/
theorem sum_translated_exponents (B d : E →₀ ℕ) :
    ∑ i ∈ d.support, d i • (B + Finsupp.single i 1) = d.degree • B + d := by
  simp only [smul_add,sum_add_distrib,← Finset.sum_smul,
    Finsupp.smul_single,smul_eq_mul,mul_one]
  exact congrArg (_ + ·) (Finsupp.sum_single d)

/-- Upper bound for every term after substitution. -/
theorem translated_monomial_le (hy : ∀ i, m.degree (Y i) ≼[m] B + Finsupp.single i 1)
    (d : E →₀ ℕ) (a : K) :
    m.degree (aeval Y (monomial d a)) ≼[m] d.degree • B + d := by
  rw [aeval_monomial,algebraMap_eq,Finsupp.prod]
  apply m.degree_mul_le.trans
  rw [m.degree_C,zero_add,← sum_translated_exponents]
  apply m.degree_prod_le.trans
  rw [map_sum,map_sum]
  apply sum_le_sum
  intro i _
  apply (m.degree_pow_le _).trans
  rw [map_nsmul,map_nsmul]
  exact nsmul_le_nsmul_right (hy i) _

/-- For the distinguished term exact degree and nonvanishing are
needed only at variables actually occurring in it. -/
theorem translated_monomial_eq {d : E →₀ ℕ} {a : K} (ha : a ≠ 0)
    (hy : ∀ i ∈ d.support, Y i ≠ 0 ∧ m.degree (Y i) = B + Finsupp.single i 1) :
    aeval Y (monomial d a) ≠ 0 ∧ m.degree (aeval Y (monomial d a)) = d.degree • B + d := by
  rw [aeval_monomial,algebraMap_eq,Finsupp.prod]
  have hn (i) (hi : i ∈ d.support) := pow_ne_zero (d i) (hy i hi).1
  have hc : (C a : MvPolynomial E K) ≠ 0 := C_ne_zero.mpr ha
  refine ⟨mul_ne_zero hc (prod_ne_zero_iff.mpr hn),?_⟩
  rw [m.degree_mul hc (prod_ne_zero_iff.mpr hn),m.degree_C,zero_add,m.degree_prod hn,
    ← sum_translated_exponents]
  exact sum_congr rfl fun i hi => by rw [m.degree_pow,(hy i hi).2]

/-- A leading exponent on the distinguished support remains visible
under the translated substitution, so the polynomial cannot vanish. -/
theorem translated_substitution_ne
    (hdeg : ∀ d e, d ≼[m] e → d.degree ≤ e.degree)
    (hy : ∀ i, m.degree (Y i) ≼[m] B + Finsupp.single i 1)
    (hf : f ≠ 0)
    (he : ∀ i ∈ (m.degree f).support, Y i ≠ 0 ∧ m.degree (Y i) = B + Finsupp.single i 1) :
    aeval Y f ≠ 0 := by
  let d := m.degree f
  let g := aeval Y (monomial d (coeff d f))
  obtain ⟨hg,hgd⟩ := translated_monomial_eq (m.coeff_degree_ne_zero_iff.mpr hf) he
  intro hz
  apply m.coeff_degree_ne_zero_iff.mpr hg
  have hh := congrArg (coeff (m.degree g)) hz
  conv at hh => lhs; arg 2; arg 2; rw [← support_sum_monomial_coeff f]
  rw [map_sum,coeff_sum,coeff_zero,sum_eq_single d] at hh
  · exact hh
  · intro e hne hn
    apply m.coeff_eq_zero_of_lt
    apply lt_of_le_of_lt (translated_monomial_le hy _ _)
    unfold g d
    rw [hgd,map_add,map_add,map_nsmul,map_nsmul]
    have hl := m.le_degree hne
    apply add_lt_add_of_le_of_lt _ (lt_of_le_of_ne hl fun h => hn (m.toSyn.injective h))
    exact nsmul_le_nsmul_left (show 0 ≤ m.toSyn B by rw [← m.bot_eq_zero]; exact bot_le) (hdeg _ _ hl)
  · exact fun h => (h (m.degree_mem_support hf)).elim

end SymFun.HookRibbon.Circular
