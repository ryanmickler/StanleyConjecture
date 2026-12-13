import StanleyConj.Gr36Cancellation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Lifting an invertible residue pivot block to a polynomial inverse

A square block pairing rows and columns of the same shifts has determinant
of weight zero. If only constants have weight zero, nonsingularity at the
origin implies polynomial invertibility. The inverse preserves the grading
since restriction to a homogeneous piece commutes with the block.
-/

noncomputable section

open MvPolynomial

namespace Gr36
namespace Cancellation

variable {σ I W K : Type} [Field K] [AddCommGroup W] {w : σ → W} {s : I → W}
variable [DecidableEq I] [Fintype I]

/-- For equal row and column shifts, each term in the determinant has
weight zero. Under a positive grading the determinant is constant. -/
theorem det_constant (hw : ∀ d : σ →₀ ℕ, Finsupp.weight w d = 0 → d = 0)
    (M : Matrix I I (MvPolynomial σ K))
    (hm : ∀ i j, IsWeightedHomogeneous w (M i j) (s j - s i)) :
    M.det = C (constantCoeff M.det) := by
  rw [Matrix.det_apply', map_sum, map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hp := IsWeightedHomogeneous.prod Finset.univ (fun i => M (π i) i)
    (fun i => s i - s (π i)) (fun i _ => hm (π i) i)
  rw [Finset.sum_sub_distrib, Equiv.sum_comp π s, sub_self] at hp
  rw [map_mul, map_intCast, map_mul, map_intCast]
  exact congrArg (_ * ·) (hp.eq_monomial_of_unique_weight hw)

omit [Fintype I] in
/-- The columns of a graded endomorphism are homogeneous in the basis shifts. -/
theorem graded_entry
    {f : Module.End (MvPolynomial σ K) (I → MvPolynomial σ K)} (hf : Graded w s s f)
    (i j : I) : IsWeightedHomogeneous w (f (Pi.single j 1) i) (s j - s i) := by
  apply hf (s j) _ _ i
  intro k
  by_cases h : k = j
  · subst k
    rw [Pi.single_eq_same, sub_self]
    exact isWeightedHomogeneous_one ..
  rw [Pi.single_eq_of_ne h]
  exact isWeightedHomogeneous_zero ..

/-- The matrix of the residue map is the reduction of the polynomial matrix. -/
theorem residue_matrix (f : Module.End (MvPolynomial σ K) (I → MvPolynomial σ K)) :
    LinearMap.toMatrixAlgEquiv' (residue f) =
      constantCoeff.mapMatrix (LinearMap.toMatrixAlgEquiv' f) := by
  ext i j
  rw [LinearMap.toMatrixAlgEquiv'_apply]
  have he : (Pi.single j 1 : I → K) =
      origin (Pi.single j 1 : I → MvPolynomial σ K) := by
    ext k
    simp [origin, Pi.single_apply, apply_ite constantCoeff]
  rw [he, residue_origin]
  change constantCoeff (f _ i) = constantCoeff (LinearMap.toMatrixAlgEquiv' f i j)
  rw [LinearMap.toMatrixAlgEquiv'_apply]

/-- A homogeneous square pivot block is invertible over the polynomial ring
if it is invertible at zero and the zero-weight monomials are constant. -/
theorem bijective_of_residue (hw : ∀ d : σ →₀ ℕ, Finsupp.weight w d = 0 → d = 0)
    {f : Module.End (MvPolynomial σ K) (I → MvPolynomial σ K)}
    (hf : Graded w s s f) (h : Function.Bijective (residue f)) : Function.Bijective f := by
  apply (Module.End.isUnit_iff f).mp
  rw [← MulEquiv.isUnit_map LinearMap.toMatrixAlgEquiv', Matrix.isUnit_iff_isUnit_det]
  have he := det_constant hw (LinearMap.toMatrixAlgEquiv' f)
    (s := s) (fun i j => by rw [LinearMap.toMatrixAlgEquiv'_apply]; exact graded_entry hf i j)
  rw [he, RingHom.map_det, ← residue_matrix]
  apply IsUnit.map
  rw [← Matrix.isUnit_iff_isUnit_det, MulEquiv.isUnit_map]
  exact (Module.End.isUnit_iff _).mpr h

/-- Project a shifted vector onto weight m. -/
def component (w : σ → W) (s : I → W) (m : W) (x : I → MvPolynomial σ K)
    (i : I) : MvPolynomial σ K := weightedHomogeneousComponent w (m - s i) (x i)

/-- Multiplication by a homogeneous entry commutes with projection to the
corresponding shifted component. -/
private theorem component_mul {a b m : W} {p : MvPolynomial σ K}
    (hp : IsWeightedHomogeneous w p (a - b)) (x : MvPolynomial σ K) :
    weightedHomogeneousComponent w (m - b) (x * p) =
      weightedHomogeneousComponent w (m - a) x * p := by
  induction x using MvPolynomial.induction_on' with
  | monomial d c =>
    have hx := isWeightedHomogeneous_monomial w d c rfl
    have hmul := hx.mul hp
    by_cases he : m - a = Finsupp.weight w d
    · rw [← he, sub_add_sub_cancel] at hmul
      rw [hmul.weightedHomogeneousComponent_same, he, hx.weightedHomogeneousComponent_same]
    have hne : m - b ≠ Finsupp.weight w d + (a - b) := by
      intro h
      apply he
      exact add_right_cancel ((sub_add_sub_cancel m a b).trans h)
    rw [hmul.weightedHomogeneousComponent_ne _ hne,
      hx.weightedHomogeneousComponent_ne _ he, zero_mul]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]

/-- A homogeneous endomorphism commutes with projection to each shifted
component. This needs no positivity assumption. -/
theorem component_map {f : Module.End (MvPolynomial σ K) (I → MvPolynomial σ K)}
    (hf : Graded w s s f) (m : W) (x : I → MvPolynomial σ K) :
    component w s m (f x) = f (component w s m x) := by
  have he (v : I → MvPolynomial σ K) (i : I) :
      f v i = ∑ j, v j * f (Pi.single j 1) i := by
    have h : v = ∑ j, v j • (Pi.single j 1 : I → MvPolynomial σ K) := by
      ext1 k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h, map_sum, Finset.sum_apply]
    simp [map_smul]
  funext i
  rw [component, he, map_sum, he]
  exact Finset.sum_congr rfl fun j _ => component_mul (graded_entry hf i j) _

/-- The inverse of a homogeneous linear equivalence preserves each grade. -/
theorem graded_symm (f : (I → MvPolynomial σ K) ≃ₗ[MvPolynomial σ K] (I → MvPolynomial σ K))
    (hf : Graded w s s f.toLinearMap) : Graded w s s f.symm.toLinearMap := by
  intro m x hx
  have he : component w s m (f.symm x) = f.symm x := by
    apply f.injective
    rw [← LinearEquiv.coe_coe, ← component_map hf, LinearEquiv.coe_coe, f.apply_symm_apply]
    exact funext fun i => (hx i).weightedHomogeneousComponent_same
  change Piece w s (f.symm x) m
  rw [← he]
  exact fun i => weightedHomogeneousComponent_isWeightedHomogeneous _ _

/-- If the first component is ordinary degree, only the constant monomial
has weight zero. This applies to the degree and six-label grading of Gr(3,6). -/
theorem zero_weight_of_degree (w' : σ → ℤ × W) (hw : ∀ i, (w' i).1 = 1)
    (d : σ →₀ ℕ) (hd : Finsupp.weight w' d = 0) : d = 0 := by
  have he : (Finsupp.weight w' d).1 = (d.degree : ℤ) := by
    clear hd
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single i n => simp [Finsupp.weight_single, hw]
  rw [hd] at he
  exact (Finsupp.degree_eq_zero_iff d).mp (by simpa using he.symm)

/-- Normalize pivot columns j with selected rows q in a differential d.
If the matched shifts agree and the pivot block is bijective at the
origin, there is a homogeneous polynomial inclusion u with q d u = 1.
Its image is exactly that of j, so the coordinate splitting hypotheses
of `Blocks` are preserved. -/
theorem exists_normalized {A B : Type} {a : A → W} {b : B → W}
    (hw : ∀ d : σ →₀ ℕ, Finsupp.weight w d = 0 → d = 0)
    (j : (I → MvPolynomial σ K) →ₗ[MvPolynomial σ K] (A → MvPolynomial σ K))
    (d : (A → MvPolynomial σ K) →ₗ[MvPolynomial σ K] (B → MvPolynomial σ K))
    (q : (B → MvPolynomial σ K) →ₗ[MvPolynomial σ K] (I → MvPolynomial σ K))
    (hj : Graded w s a j) (hd : Graded w a b d) (hq : Graded w b s q)
    (hp : Function.Bijective (residue (q.comp (d.comp j)))) :
    ∃ u : (I → MvPolynomial σ K) →ₗ[MvPolynomial σ K] (A → MvPolynomial σ K),
      Graded w s a u ∧ (∀ x, q (d (u x)) = x) ∧ LinearMap.range u = LinearMap.range j := by
  let f := q.comp (d.comp j)
  have hf : Graded w s s f := fun m x hx => hq m _ (hd m _ (hj m x hx))
  let e := LinearEquiv.ofBijective f (bijective_of_residue hw hf hp)
  have he : Graded w s s e.symm.toLinearMap := graded_symm e hf
  refine ⟨j.comp e.symm.toLinearMap, fun m x hx => hj m _ (he m x hx),
    fun x => e.apply_symm_apply x, ?_⟩
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨e.symm v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨e v, congrArg j (e.symm_apply_apply v)⟩

end Cancellation

end Gr36
