import StanleyConj.GenKTTCollisionPath
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Differentials of union equations along the collision

Section 2 of `notes/geometric_ktt/horn_separation.md`. Let `z` be a chart point fixed by horizontal
scaling, and let f be a polynomial of horizontal weight a and vertical weight d. The differential of
f at `z` involves only coordinates of horizontal weight a and vertical weight at most d. On
coordinates of vertical weight d it agrees with the differential of f at the monomial point.

`GenKTTHomogeneousLift` uses this to construct a union equation with a prescribed differential at
`z`. It corrects one vertical weight at a time, starting with the highest.
-/

open Geo MvPolynomial Module
noncomputable section
namespace UnionCorr.KTT
open WGA StanleySmooth StanleySmooth.Horn

variable {T : Triple} {z : T.V → ℂ}

/-- The horizontal weight of the chart coordinate `i`: its weight for scaling x, which is the
component of ε₁ in `T.w`. -/
abbrev Triple.horizontal (T : Triple) (i : T.V) := T.w i .e1

/-- Let `z` be horizontally fixed. A nonconstant monomial with a nonzero value at `z` has horizontal
weight zero and positive vertical weight, because it involves only coordinates that are nonzero at
`z`. -/
theorem nonzero_monomial_weight (hz : XFixedTriple z) (m : T.V →₀ ℕ)
    (hn : (∏ i, z i ^ m i) ≠ 0) (hm : m ≠ 0) :
    Finsupp.weight T.w m .e1 = 0 ∧ 0 < Finsupp.weight T.w m .e2 := by
  have h (i : T.V) (hi : i ∈ m.support) : z i ≠ 0 := by
    have he := Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ _)
    exact fun e => he (by rw [e, zero_pow (Finsupp.mem_support_iff.mp hi)])
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, nsmul_eq_mul]
  constructor
  · apply Finset.sum_eq_zero
    intro i hi
    have hw : T.w i .e1 = 0 := by_contra fun he => h i hi (hz i he)
    rw [hw,mul_zero]
  · apply Finset.sum_pos _ (Finsupp.support_nonempty_iff.mpr hm)
    intro i hi
    exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
      (vertical_pos hz i (h i hi))

/-- Let `f` be homogeneous of weight `d`, and let `z` be horizontally fixed. If the horizontal part
of `d` is nonzero or its vertical part is at most zero, then `f` has the same value at `z` as at the
monomial point. -/
theorem eval_eq_zero_point (hz : XFixedTriple z) {f : MvPolynomial T.V ℂ}
    {d : TBasis →₀ ℤ} (hf : f.IsWeightedHomogeneous T.w d)
    (hd : d .e1 ≠ 0 ∨ d .e2 ≤ 0) : eval z f = eval 0 f := by
  rw [eval_eq', eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  by_cases he : m = 0
  · simp [he]
  have hn : (∏ i, z i ^ m i) = 0 := by
    by_contra h
    have hw := nonzero_monomial_weight hz m h he
    rw [hf (mem_support_iff.mp hm)] at hw
    exact hd.elim (fun h => h hw.1) (fun h => hw.2.not_ge h)
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr he
  rw [hn, Finset.prod_eq_zero (Finset.mem_univ i)
    (show (0 : T.V → ℂ) i ^ m i = 0 from zero_pow (Finsupp.mem_support_iff.mp hi))]

/-- The linear coefficient of the weight-`d` component of `f` at the variable `i` equals that of `f`
if `i` has weight `d`, and is zero otherwise. Here `w` can be any assignment of weights to the chart
coordinates. -/
theorem constant_pderiv_component (w : T.V → TBasis →₀ ℤ)
    (d : TBasis →₀ ℤ) (f : MvPolynomial T.V ℂ) (i : T.V) :
    eval 0 (pderiv i (weightedHomogeneousComponent w d f)) =
      if w i = d then eval 0 (pderiv i f) else 0 := by
  simp [eval_zero, constantCoeff_eq, coeff_pderiv, coeff_weightedHomogeneousComponent,
    Finsupp.weight_apply, Finsupp.sum_single_index]

/-- Let `z` be horizontally fixed, and let `i` be a coordinate whose horizontal weight differs from
that of `d` or whose vertical weight is at least that of `d`. The partial derivative at `z` of the
weight-`d` component of `f` in the direction `i` is the linear coefficient of `f` at `i` if `i` has
weight `d`, and zero otherwise. The remaining coordinates, of the horizontal weight of `d` and
smaller vertical weight, are not covered. -/
theorem pderiv_component_at_fixed (hz : XFixedTriple z)
    (d : TBasis →₀ ℤ) (f : MvPolynomial T.V ℂ) (i : T.V)
    (hi : T.horizontal i ≠ d .e1 ∨ d .e2 ≤ T.vertical i) :
    eval z (pderiv i (weightedHomogeneousComponent T.w d f)) =
      if T.w i = d then eval 0 (pderiv i f) else 0 := by
  have hh : (pderiv i (weightedHomogeneousComponent T.w d f)).IsWeightedHomogeneous
      T.w (d - T.w i) :=
    IsWeightedHomogeneous.pderiv (weightedHomogeneousComponent_mem T.w f d)
      (sub_add_cancel _ _)
  rw [eval_eq_zero_point hz hh, constant_pderiv_component]
  simp only [Finsupp.sub_apply, sub_nonpos, ne_eq, sub_eq_zero]
  exact hi.imp Ne.symm id

end UnionCorr.KTT
