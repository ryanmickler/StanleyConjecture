import StanleyConj.HookRibbonInitialBounds
import StanleyConj.GeoInitial

/-!
# Leading terms on a coordinate section

For the upper bound in the chain order, we can restrict a polynomial to
any coordinate subspace containing its leading term. When the section
contains a hypersurface this gives a divisibility test on the leading
support. We use this in the endpoint cases of the circular complex of
Codex, `bdd_circular_facets.md` §1, Theorem 2, at 52e4bc7.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo MvPolynomial Finset

variable {E : Type} {p : ℕ}

/-- Restriction to a coordinate subspace preserves the leading
exponent if all variables in that exponent are retained. -/
theorem degree_restrict_coordinates (m : MonomialOrder.{0,0} E) (Q : E → Prop)
    [DecidablePred Q] {f : MvPolynomial E ℂ} (hf : f ≠ 0)
    (hs : ∀ c ∈ (m.degree f).support, Q c) :
    let g := aeval (fun c => if Q c then (X c : MvPolynomial E ℂ) else 0) f
    g ≠ 0 ∧ m.degree g = m.degree f := by
  classical
  intro g
  have hg : m.degree f ∈ g.support := by
    unfold g
    rw [mem_support_iff, coeff_aeval_kill, ite_eq_left hs]
    exact m.coeff_degree_ne_zero_iff.mpr hf
  refine ⟨fun h => ?_, m.toSyn.injective (le_antisymm (m.degree_le_iff.mpr ?_) (m.le_degree hg))⟩
  · simp [h] at hg
  intro d hd
  apply m.le_degree
  rw [mem_support_iff] at hd ⊢
  unfold g at hd
  rw [coeff_aeval_kill] at hd
  exact fun h => hd (by simp [h])

/-- Suppose setting variables outside `Q` to zero takes every zero
of `D` into `Y`. A vanishing polynomial on `Y` leading entirely in
`Q` must use every variable of the leading monomial of `D`. The
Nullstellensatz suffices, with no irreducibility assumption on `D`. -/
theorem hypersurface_support_le [Finite E] (m : MonomialOrder.{0,0} E)
    (Q : E → Prop) [DecidablePred Q] {Y : Set (E → ℂ)} (D : MvPolynomial E ℂ)
    (hY : ∀ z : E → ℂ, aeval z D = 0 → (fun c => if Q c then z c else 0) ∈ Y)
    {f : MvPolynomial E ℂ} (hf : f ∈ vanishingIdeal ℂ Y) (hf0 : f ≠ 0)
    (hs : ∀ c ∈ (m.degree f).support, Q c) :
    (m.degree D).support ⊆ (m.degree f).support := by
  classical
  let g := aeval (fun c => if Q c then (X c : MvPolynomial E ℂ) else 0) f
  obtain ⟨hg0,hd⟩ := degree_restrict_coordinates m Q hf0 hs
  have hg : g ∈ (Ideal.span {D}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    have hz' := mem_zeroLocus_iff.mp hz D (Ideal.subset_span (Set.mem_singleton D))
    unfold g
    rw [comp_aeval_apply]
    simpa only [apply_ite (aeval z), aeval_X, map_zero] using
      mem_vanishingIdeal_iff.mp hf _ (hY z hz')
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hg
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hn
  have hne : D * u ≠ 0 := hu ▸ pow_ne_zero n hg0
  have he := congrArg m.degree hu
  rw [m.degree_pow, hd, m.degree_mul (mul_ne_zero_iff.mp hne).1 (mul_ne_zero_iff.mp hne).2] at he
  refine Subset.trans ?_ (Finsupp.support_smul (b := n) (g := m.degree f))
  rw [he, Finsupp.support_add_eq_union]
  exact subset_union_left

/-- A singular square matrix has rank strictly below its size.
For the maximal minors, the two indexing injections are permutations. -/
theorem rank_lt_size_of_det_zero (A : Matrix (Fin p) (Fin p) ℂ)
    (h : A.det = 0) : A.rank < p := by
  apply Pivot.rank_lt_of_minors
  intro r s hr hs
  let e := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hr)
  let g := Equiv.ofBijective s (Finite.injective_iff_bijective.mp hs)
  change ((A.submatrix e id).submatrix id g).det = 0
  rw [Matrix.det_permute', Matrix.det_permute, h, mul_zero, mul_zero]

end SymFun.HookRibbon.Circular
