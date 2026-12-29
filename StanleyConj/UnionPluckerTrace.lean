import StanleyConj.UnionPluckerSection
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# If the determinants lie in Γ, the kernels are ideals

This is the first part of step 2 of the proof in `notes/grojnowski_union/grassmannian_section.md`.
Every function in `Γ` satisfies the trace identity (1) of the note: multiply one column by an
element `r` of the output algebra, and sum over all columns. The sum is the trace of multiplication
by `r` times the original value (`gammaSpan_trace`). The identity is proved with the adjugate
matrix, so it holds for singular matrices and over every complex algebra.

Suppose that `segrePlucker P Q` lies in `Γ`. Take right inverses of `P` and `Q`, and replace one
column by a vector in the kernel. The identity then shows that multiplication by `r` keeps this
vector in the kernel (`mul_mem_ker_of_mem_gammaSpan`). No result of this module uses an admitted
theorem.
-/

open scoped Matrix

namespace UnionCorr.Plucker
noncomputable section

variable {S : Type*} [CommRing S]

section Columns

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

/-- Act by the matrix `T` on column `j` and leave all other columns unchanged. -/
def actOnColumn (T : Matrix ι ι S) (U : Matrix ι κ S) (j : κ) : Matrix ι κ S :=
  U.updateCol j (T *ᵥ (fun i => U i j))

/-- Summing the determinants with one column acted on by `T` gives the
trace of `T` times the original determinant. Cramer's rule identifies the
sum with the trace of the adjugate times `T * U`, even for singular `U`. -/
theorem sum_det_actOnColumn (T U : Matrix ι ι S) :
    ∑ i, (actOnColumn T U i).det = T.trace * U.det := by
  calc
    _ = (U.adjugate * (T * U)).trace := by
      rw [Matrix.trace]
      apply Finset.sum_congr rfl
      intro i _
      rw [actOnColumn, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec,
        Matrix.diag_apply]
      rfl
    _ = _ := by
      rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc, Matrix.mul_adjugate,
        Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, mul_comm]

omit [DecidableEq ι] in
/-- A commuting matrix may be applied before or after acting on a single column. -/
theorem mul_actOnColumn (M T : Matrix ι ι S) (h : M * T = T * M)
    (U : Matrix ι κ S) (j : κ) :
    M * actOnColumn T U j = actOnColumn T (M * U) j := by
  rw [actOnColumn, Matrix.mul_updateCol, Matrix.mulVec_mulVec, h,
    ← Matrix.mulVec_mulVec]
  rfl

end Columns

variable {lam : YoungDiagram} {a b : ℕ}
local notation "C" => Cell lam

/-- Apply the matrix `T` to one column of one of the two blocks. -/
def actOnBlockColumn (T : Matrix C C S) (uv : ColumnBlocks lam a b S) :
    Fin a ⊕ Fin b → ColumnBlocks lam a b S
  | .inl i => (actOnColumn T uv.1 i, uv.2)
  | .inr j => (uv.1, actOnColumn T uv.2 j)

/-- Multiply the first block by `M` and put the two blocks side by side. If `M` and `T` commute, `T`
can be applied to a column before or after this step. -/
private theorem actOnBlockColumn_matrix (M T : Matrix C C S) (h : M * T = T * M)
    (e : C ≃ Fin a ⊕ Fin b) (uv : ColumnBlocks lam a b S) (k : C) :
    let W := fun z : ColumnBlocks lam a b S =>
      (Matrix.fromCols (M * z.1) z.2).submatrix id e
    W (actOnBlockColumn T uv (e k)) = actOnColumn T (W uv) k := by
  dsimp only
  ext i j
  by_cases hj : j = k
  · subst j
    rw [actOnColumn, Matrix.updateCol_self]
    cases hslot : e k with
    | inl l =>
      simp only [actOnBlockColumn, mul_actOnColumn M T h, Matrix.submatrix_apply,
        hslot, Matrix.fromCols_apply_inl, id_eq]
      exact Matrix.updateCol_self
    | inr l =>
      simp only [actOnBlockColumn, Matrix.submatrix_apply, hslot, Matrix.fromCols_apply_inr, id_eq]
      exact Matrix.updateCol_self
  · rw [actOnColumn, Matrix.updateCol_ne hj]
    have hne := e.injective.ne hj
    cases hk : e k <;> cases hl : e j <;>
      simp only [hk, hl, ne_eq, Sum.inl.injEq, Sum.inr.injEq] at hne <;>
      simp only [actOnBlockColumn, mul_actOnColumn M T h, Matrix.submatrix_apply,
        hl, id_eq, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr] <;>
      exact Matrix.updateCol_ne hne

variable [Algebra ℂ S] (p : ChartRing lam →ₐ[ℂ] S)
local notation "m" => Algebra.leftMulMatrix (monomialBasis p)

/-- The trace identity (1) of the note for one function `multiplicationDet p e f`. It holds because
the matrices of multiplication by `f` and by `r` commute. -/
theorem multiplicationDet_trace (e : Cell lam ≃ Fin a ⊕ Fin b)
    (f r : ChartAlgebra p) (uv : ColumnBlocks lam a b S) :
    ∑ k, multiplicationDet p e f (actOnBlockColumn (m r) uv k) =
      (m r).trace * multiplicationDet p e f uv := by
  have hc : m f * m r = m r * m f := by rw [← map_mul, ← map_mul, mul_comm]
  rw [← Equiv.sum_comp e]
  unfold multiplicationDet
  rw [← sum_det_actOnColumn]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg Matrix.det (actOnBlockColumn_matrix (m f) (m r) hc e uv k)

/-- The trace identity (1) of the note for every function `F` in `Γ`. The sum of the values of `F`
with one column multiplied by `r` is the trace of multiplication by `r` times the value of `F`. -/
theorem gammaSpan_trace (e : Cell lam ≃ Fin a ⊕ Fin b)
    {F : ColumnBlocks lam a b S → S} (hF : F ∈ gammaSpan p e)
    (r : ChartAlgebra p) (uv : ColumnBlocks lam a b S) :
    ∑ k, F (actOnBlockColumn (m r) uv k) = (m r).trace * F uv := by
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨f, rfl⟩ := h
    exact multiplicationDet_trace p e f r uv
  | zero => simp
  | add F G _ _ hF hG =>
    simp only [Pi.add_apply, Finset.sum_add_distrib, hF, hG, mul_add]
  | smul c F _ hF =>
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hF]
    rw [mul_left_comm]

section Quotients

/-- The sum over the columns of `U` of the determinants `det (P U)` in which that column is
multiplied by `T`. -/
def quotientVariation (T : Matrix C C S) (P : Matrix (Fin a) C S)
    (U : Matrix C (Fin a) S) : S :=
  ∑ j, (P * actOnColumn T U j).det

omit [Algebra ℂ S] in
/-- If one column of `U` lies in the kernel of `P`, then `det (P U) = 0`. -/
theorem det_insert_ker {P : Matrix (Fin a) C S} (U : Matrix C (Fin a) S)
    (j : Fin a) {x : C → S} (hx : P *ᵥ x = 0) :
    (P * U.updateCol j x).det = 0 := by
  rw [Matrix.mul_updateCol, hx]
  exact Matrix.det_eq_zero_of_column_eq_zero j (fun _ => Matrix.updateCol_self)

omit [Algebra ℂ S] in
/-- Let `U` be a right inverse of `P`, and replace its column `j` by a vector `x` in the kernel of
`P`. Only the summand of `quotientVariation` that acts on `x` can be nonzero, and its value is
coordinate `j` of `P (T x)`. -/
theorem quotientVariation_insert_ker (T : Matrix C C S)
    {P : Matrix (Fin a) C S} {U : Matrix C (Fin a) S} (hU : P * U = 1)
    (j : Fin a) {x : C → S} (hx : P *ᵥ x = 0) :
    quotientVariation T P (U.updateCol j x) = (P *ᵥ T *ᵥ x) j := by
  unfold quotientVariation
  rw [Finset.sum_eq_single j]
  · simp only [actOnColumn, Matrix.updateCol_self, Matrix.updateCol_idem,
      Matrix.mul_updateCol, hU, ← Matrix.cramer_apply, Matrix.cramer_one]
    rfl
  · intro i _ hi
    rw [actOnColumn, Matrix.mul_updateCol, Matrix.mul_updateCol, hx]
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro k
    rw [Matrix.updateCol_ne hi.symm, Matrix.updateCol_self]
    rfl
  · simp

omit [Algebra ℂ S] in
/-- For the function `segrePlucker P Q`, the sum over all columns is the sum over the columns of the
first block plus the sum over the columns of the second. -/
theorem segrePlucker_variation (T : Matrix C C S)
    (P : Matrix (Fin a) C S) (Q : Matrix (Fin b) C S)
    (U : Matrix C (Fin a) S) (W : Matrix C (Fin b) S) :
    ∑ k, segrePlucker P Q (actOnBlockColumn T (U, W) k) =
      quotientVariation T P U * (Q * W).det + (P * U).det * quotientVariation T Q W := by
  rw [Fintype.sum_sum_type, quotientVariation, quotientVariation, Finset.sum_mul, Finset.mul_sum]
  rfl

/-- Suppose that `P` and `Q` have right inverses and that `segrePlucker P Q` lies in `Γ`. Then
multiplication by every element of the output algebra preserves the kernels of `P` and of `Q`. -/
theorem mulVec_mem_ker_of_mem_gammaSpan (e : Cell lam ≃ Fin a ⊕ Fin b)
    {P : Matrix (Fin a) C S} {Q : Matrix (Fin b) C S}
    (hP : IsSplitQuotient P) (hQ : IsSplitQuotient Q)
    (h : segrePlucker P Q ∈ gammaSpan p e) (r : ChartAlgebra p) :
    (∀ x, P *ᵥ x = 0 → P *ᵥ m r *ᵥ x = 0) ∧
    (∀ x, Q *ᵥ x = 0 → Q *ᵥ m r *ᵥ x = 0) := by
  obtain ⟨U, hU⟩ := hP
  obtain ⟨W, hW⟩ := hQ
  constructor
  · intro x hx
    funext j
    have ht := gammaSpan_trace p e h r (U.updateCol j x, W)
    rw [segrePlucker_variation, quotientVariation_insert_ker _ hU j hx, segrePlucker] at ht
    simpa only [Pi.zero_apply, det_insert_ker U j hx, hW, Matrix.det_one, mul_one, zero_mul, add_zero,
      mul_zero] using ht
  · intro x hx
    funext j
    have ht := gammaSpan_trace p e h r (U, W.updateCol j x)
    rw [segrePlucker_variation, quotientVariation_insert_ker _ hW j hx, segrePlucker] at ht
    simpa only [Pi.zero_apply, det_insert_ker W j hx, hU, Matrix.det_one, one_mul, mul_zero, zero_add] using ht

/-- If `P` and `Q` have right inverses and `segrePlucker P Q` lies in `Γ`, then the kernels of the
two quotients are ideals of the output algebra. The proof uses no admitted result. -/
theorem mul_mem_ker_of_mem_gammaSpan (e : Cell lam ≃ Fin a ⊕ Fin b)
    {P : Matrix (Fin a) C S} {Q : Matrix (Fin b) C S}
    (hP : IsSplitQuotient P) (hQ : IsSplitQuotient Q)
    (h : segrePlucker P Q ∈ gammaSpan p e) :
    (∀ r x : ChartAlgebra p, x ∈ LinearMap.ker (quotientMap p P) →
      r * x ∈ LinearMap.ker (quotientMap p P)) ∧
    (∀ r x : ChartAlgebra p, x ∈ LinearMap.ker (quotientMap p Q) →
      r * x ∈ LinearMap.ker (quotientMap p Q)) := by
  constructor
  · intro r x hx
    change P *ᵥ (monomialBasis p).repr (r * x) = 0
    rw [← Algebra.leftMulMatrix_mulVec_repr]
    exact (mulVec_mem_ker_of_mem_gammaSpan p e hP hQ h r).1 _ hx
  · intro r x hx
    change Q *ᵥ (monomialBasis p).repr (r * x) = 0
    rw [← Algebra.leftMulMatrix_mulVec_repr]
    exact (mulVec_mem_ker_of_mem_gammaSpan p e hP hQ h r).2 _ hx

end Quotients

end
end UnionCorr.Plucker
