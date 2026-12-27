import StanleyConj.HookRibbonFaceBinet
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank bounds from vanishing minors

The two applications of the determinant expansion through injections
are the row and column changes of basis in the rank normal form.
Consequently the vanishing of all minors of order `r+1` implies the
rank bound `r`. We use this on the scheme fibre of the hook germ.
-/

noncomputable section

namespace SymFun.HookRibbon.Pivot

open Matrix

variable {p k : ℕ} {K : Type*} [Field K]

/-- A rectangular matrix whose maximal column minors vanish gives
zero determinant after multiplication by any matrix of matching size. -/
theorem det_mul_of_minors (A : Matrix (Fin k) (Fin p) K)
    (B : Matrix (Fin p) (Fin k) K)
    (h : ∀ s : Fin k → Fin p, Function.Injective s → (A.submatrix id s).det = 0) :
    (A * B).det = 0 := by
  rw [Circular.det_mul_injections]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [h s (Finset.mem_filter.mp hs).2, zero_mul]

/-- When all size-`k` minors vanish, every size-`k` determinant
obtained by arbitrary row and column combinations vanishes too. -/
theorem det_product_of_minors (A : Matrix (Fin p) (Fin p) K)
    (L : Matrix (Fin k) (Fin p) K) (R : Matrix (Fin p) (Fin k) K)
    (h : ∀ r s : Fin k → Fin p, Function.Injective r → Function.Injective s →
      (A.submatrix r s).det = 0) : (L * A * R).det = 0 := by
  apply det_mul_of_minors
  intro s hs
  have he : (L * A).submatrix id s = L * A.submatrix id s := by
    ext i j
    rfl
  rw [he, ← det_transpose, transpose_mul]
  apply det_mul_of_minors
  intro r hr
  change (A.submatrix r s).transpose.det = 0
  rw [det_transpose, h r s hr hs]

/-- Vanishing of every size-`k` minor implies rank strictly below `k`.
In rank at least `k` the normal form exhibits row and column combinations
whose determinant is one. -/
theorem rank_lt_of_minors (A : Matrix (Fin p) (Fin p) K)
    (h : ∀ r s : Fin k → Fin p, Function.Injective r → Function.Injective s →
      (A.submatrix r s).det = 0) : A.rank < k := by
  by_contra! hk
  obtain ⟨V, U, e, _, _, he⟩ := A.exists_rank_normal_form
  let r : Fin k → Fin p := fun i => e.symm (Sum.inl (Fin.castLE hk i))
  have hid : V.submatrix r id * A * U.submatrix id r = (1 : Matrix (Fin k) (Fin k) K) := by
    change (V * A * U).submatrix r r = _
    rw [he]
    ext i j
    simp [r, Matrix.submatrix_apply, Matrix.one_apply, Fin.ext_iff]
  have h0 := det_product_of_minors A (V.submatrix r id) (U.submatrix id r) h
  rw [hid, det_one] at h0
  exact one_ne_zero h0

end SymFun.HookRibbon.Pivot
