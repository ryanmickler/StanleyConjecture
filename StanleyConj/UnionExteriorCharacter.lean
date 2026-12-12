import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Trace

/-!
# Traces on the alternating terms of the union kernel

The two traces from the coefficient Hom and the determinant from the Koszul
directions enter the fixed-point calculation independently. The identities
here apply to arbitrary finite-dimensional spaces over a field.
-/

namespace UnionCorr.Isospectral
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct
open exteriorPower

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]

/-- An operator on `Hom(V,W)` sending `a` to `B ∘ a ∘ A` has trace
`tr(A) tr(B)`. In the union kernel the two factors come from the source
and target ordered algebras. -/
theorem trace_hom_pre_post (A : Module.End K V) (B : Module.End K W)
    (L : Module.End K (V →ₗ[K] W)) (h : ∀ a x, L a x = B (a (A x))) :
    LinearMap.trace K _ L = LinearMap.trace K _ A * LinearMap.trace K _ B := by
  let e := dualTensorHomEquiv K V W
  let P := TensorProduct.map (Module.Dual.transpose A) B
  have he : L.comp e.toLinearMap = e.toLinearMap.comp P := by
    apply TensorProduct.ext'
    intro ℓ w
    apply LinearMap.ext
    intro x
    change L (dualTensorHom K V W (ℓ ⊗ₜ w)) x = dualTensorHom K V W (P (ℓ ⊗ₜ w)) x
    simp [h, P]
    rfl
  let b := (Module.finBasis K (Module.Dual K V)).tensorProduct (Module.finBasis K W)
  have ht : LinearMap.trace K _ L = LinearMap.trace K _ P := by
    rw [LinearMap.trace_eq_matrix_trace K (b.map e), LinearMap.trace_eq_matrix_trace K b]
    congr 1
    ext i j
    simp only [LinearMap.toMatrix_apply, Module.Basis.map_apply, Module.Basis.map_repr,
      LinearEquiv.trans_apply]
    rw [show L (e (b j)) = e (P (b j)) from LinearMap.congr_fun he (b j),
      e.symm_apply_apply]
  refine ht.trans ?_
  exact (LinearMap.trace_tensorProduct' (Module.Dual.transpose A) B).trans
    (congrArg (· * LinearMap.trace K _ B) (LinearMap.trace_transpose' A))

/-- Acting on the arguments of an alternating map by `A` and on its values
by `B` gives a trace of `tr(∧ⁿ A) tr(B)` when the value space is finite.
Precomposition already uses the desired action on arguments, including any
inverse required by the representation. -/
theorem trace_alternating_pre_post (n : ℕ)
    (A : Module.End K V) (B : Module.End K W) (L : Module.End K (V [⋀^Fin n]→ₗ[K] W))
    (h : ∀ a v, L a v = B (a (A ∘ v))) :
    LinearMap.trace K _ L = LinearMap.trace K _ (exteriorPower.map n A) * LinearMap.trace K _ B := by
  let e := exteriorPower.alternatingMapLinearEquiv (R := K) (M := V) (N := W) (n := n)
  rw [← LinearMap.trace_conj' L e]
  apply trace_hom_pre_post
  intro a
  have he : (e.conj L) a = B.comp (a.comp (exteriorPower.map n A)) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change e (L (e.symm a)) (ιMulti K n v) = B (a (exteriorPower.map n A (ιMulti K n v)))
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, h]
    rfl
  exact fun x => LinearMap.congr_fun he x

omit [FiniteDimensional K V] in
/-- In a basis indexed by a finite linear order, the trace of `∧ⁿ A` is the sum
of the principal minors of size `n`. This includes the empty minor in degree zero. -/
theorem trace_exteriorPower_eq_sum_minors {I : Type*} [Fintype I] [LinearOrder I]
    (b : Module.Basis I K V) (A : Module.End K V) (n : ℕ) :
    LinearMap.trace K _ (exteriorPower.map n A) =
      ∑ s ∈ Finset.univ.powersetCard n,
        ((LinearMap.toMatrix b b A).submatrix (Subtype.val : s → I) Subtype.val).det := by
  classical
  rw [LinearMap.trace_eq_matrix_trace K (b.exteriorPower n), Matrix.trace]
  rw [Finset.sum_subtype _ (fun s => Finset.mem_powersetCard_univ (s := s)) _]
  apply Finset.sum_congr rfl
  intro s _
  let e := (s.val.orderIsoOfFin s.prop).toEquiv
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply,
    exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti]
  rw [← Matrix.det_submatrix_equiv_self e, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.submatrix_apply, LinearMap.toMatrix_apply,
    Module.Basis.coord_apply]
  rfl

/-- The Euler trace of the exterior powers is the Koszul determinant `det(1 - A)`.
The signed minors are the coefficients of the characteristic polynomial evaluated
at one, by `Matrix.charpoly_coeff_eq_sum_minors`. -/
theorem alternating_trace_exteriorPower (A : Module.End K V) :
    ∑ n ∈ Finset.range (Module.finrank K V + 1),
      (-1 : K)^n * LinearMap.trace K _ (exteriorPower.map n A) = LinearMap.det (1 - A) := by
  classical
  let d := Module.finrank K V
  let b := Module.finBasis K V
  let M := LinearMap.toMatrix b b A
  have hc : Fintype.card (Fin d) = d := Fintype.card_fin _
  calc
    _ = ∑ n ∈ Finset.range (d+1), M.charpoly.coeff (d-n) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [trace_exteriorPower_eq_sum_minors b]
      simpa only [Fintype.card_fin, d] using (M.charpoly_coeff_eq_sum_minors n
        (hc.symm ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hn))).symm
    _ = ∑ n ∈ Finset.range (d+1), M.charpoly.coeff n := by
      simpa using Finset.sum_range_reflect M.charpoly.coeff (d+1)
    _ = M.charpoly.eval 1 := by simp [Polynomial.eval_eq_sum_range, M.charpoly_natDegree_eq_dim, d]
    _ = _ := by
      rw [Matrix.eval_charpoly, map_one, ← LinearMap.det_toMatrix b (1-A), map_sub, LinearMap.toMatrix_one]

end
end UnionCorr.Isospectral
