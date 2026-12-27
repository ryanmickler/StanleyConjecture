import StanleyConj.HookRibbonInitialEndpointWeight
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Endpoint deformation of a triangular kernel basis

Codex, `bdd_circular_facets.md` §4, equations (5)–(6), at 52e4bc7
(unpublished). Extend the kernel columns by standard columns at selected
positions. We tilt the entire basis, including the latter columns, which
does not affect its value at zero. In (6) the free coefficient absorbs
division by the last nonzero entry. No division by a polynomial is
needed to extend the prescribed column values.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset Matrix Polynomial

variable {p : ℕ}

/-- One colour's triangular basis K with a specified last position
per column, and the independent lower unitriangular matrix g in (5).
The construction works with upper bounds for the last positions.
A zero at an indicated last position gives zero in that column at
the limit of (6). -/
structure KernelTilt (p : ℕ) where
  /-- The columns of the completed basis. -/
  K : Matrix (Fin p) (Fin p) ℂ
  /-- The lower triangular change in the target space. -/
  g : Matrix (Fin p) (Fin p) ℂ
  /-- The row bound for each column of K. -/
  last : Fin p → Fin p
  /-- Each column starts at its own index. -/
  K_lower : K.IsLowerTriangular
  /-- The first entries are normalized to one. -/
  K_diag : ∀ i, K i i = 1
  /-- Entries beyond the indicated end vanish. -/
  K_end : ∀ i j, last i < j → K j i = 0
  /-- The independent matrix is lower triangular. -/
  g_lower : g.IsLowerTriangular
  /-- Its diagonal is one. -/
  g_diag : ∀ i, g i i = 1

namespace KernelTilt

variable (H : KernelTilt p) {w : Fin p → ℕ}

/-- Row r of the tilted basis T² g T⁻² K. Terms above the diagonal
of g vanish, so truncated subtraction gives the actual powers. -/
def basis (w : Fin p → ℕ) : Matrix (Fin p) (Fin p) (Polynomial ℂ) :=
  Matrix.of fun r i => ∑ j, C (H.g r j * H.K j i) * X ^ (2*w r - 2*w j)

/-- The regular factors for the incoming column values in (6).
In column i this is g T⁻² kᵢ times the square of the last weight power. -/
def incoming (w : Fin p → ℕ) : Matrix (Fin p) (Fin p) (Polynomial ℂ) :=
  Matrix.of fun r i => ∑ j, C (H.g r j * H.K j i) * X ^ (2*w (H.last i) - 2*w j)

/-- The deformed basis remains lower triangular over the polynomial ring. -/
theorem basis_lower (w : Fin p → ℕ) : (H.basis w).IsLowerTriangular := by
  intro r i h
  change r < i at h
  rw [basis,Matrix.of_apply]
  apply sum_eq_zero
  intro j _
  rcases lt_or_ge r j with hj|hj
  · simp [H.g_lower (show r < j from hj)]
  · simp [H.K_lower (show j < i from hj.trans_lt h)]

/-- Each first coefficient stays equal to one. -/
theorem basis_diag (w : Fin p → ℕ) (i : Fin p) : H.basis w i i = 1 := by
  rw [basis,Matrix.of_apply,sum_eq_single i]
  · simp [H.K_diag,H.g_diag]
  · intro j _ h
    rcases h.lt_or_gt with hj|hj
    · simp [H.K_lower (show j < i from hj)]
    · simp [H.g_lower (show i < j from hj)]
  · simp

/-- The basis is invertible over the polynomial ring. -/
theorem basis_det (w : Fin p → ℕ) : (H.basis w).det = 1 := by
  rw [det_of_isLowerTriangular _ (H.basis_lower w)]
  simp [H.basis_diag]

/-- At zero the basis recovers the specified K, independently of g. -/
theorem basis_zero (hw : StrictMono w) (r i : Fin p) :
    (H.basis w r i).eval 0 = H.K r i := by
  rw [basis,Matrix.of_apply,eval_finsetSum,sum_eq_single r]
  · simp [H.g_diag]
  · intro j _ h
    rcases h.lt_or_gt with hj|hj
    · have hn : 2*w r - 2*w j ≠ 0 := by have := hw hj; omega
      simp [zero_pow hn]
    · simp [H.g_lower (show r < j from hj)]
  · simp

/-- The incoming value at zero is the last basis coefficient times
the corresponding column of g, as required in (5). -/
theorem incoming_zero (hw : StrictMono w) (r i : Fin p) :
    (H.incoming w r i).eval 0 = H.g r (H.last i) * H.K (H.last i) i := by
  rw [incoming,Matrix.of_apply,eval_finsetSum,sum_eq_single (H.last i)]
  · simp
  · intro j _ h
    rcases h.lt_or_gt with hj|hj
    · have hn : 2*w (H.last i) - 2*w j ≠ 0 := by have := hw hj; omega
      simp [zero_pow hn]
    · simp [H.K_end i j hj]
  · simp

/-- Clearing the two row powers in (6) identifies the incoming column
with the tilted kernel column. This polynomial identity also holds at zero. -/
theorem incoming_scale (hw : Monotone w) (z : ℂ) (r i : Fin p) :
    (H.incoming w r i).eval z * z ^ (2*w r) =
      (H.basis w r i).eval z * z ^ (2*w (H.last i)) := by
  rw [incoming,basis,Matrix.of_apply,Matrix.of_apply,eval_finsetSum,eval_finsetSum,sum_mul,sum_mul]
  apply sum_congr rfl
  intro j _
  rcases lt_or_ge r j with hj|hj
  · simp [H.g_lower (show r < j from hj)]
  rcases lt_or_ge (H.last i) j with hk|hk
  · simp [H.K_end i j hk]
  simp only [eval_mul,eval_C,eval_pow,eval_X,mul_assoc,← pow_add]
  rw [show 2*w (H.last i) - 2*w j + 2*w r = 2*w r - 2*w j + 2*w (H.last i)
    by have := hw hj; have := hw hk; omega]

/-- Normalize the basis T⁻¹ B T to have diagonal one on the nonzero fibres. -/
def normalized (w : Fin p → ℕ) (z : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun r i => (H.basis w r i).eval z * z ^ w i / z ^ w r

/-- The conjugating matrix is lower triangular. -/
theorem normalized_lower (w : Fin p → ℕ) (z : ℂ) : (H.normalized w z).IsLowerTriangular := by
  intro r i h
  simp [normalized,H.basis_lower w h]

/-- Normalization gives a unipotent conjugating matrix away from zero. -/
theorem normalized_diag (w : Fin p → ℕ) {z : ℂ} (hz : z ≠ 0) (i : Fin p) :
    H.normalized w z i i = 1 := by
  simp [normalized,H.basis_diag,div_self (pow_ne_zero _ hz)]

end KernelTilt

end SymFun.HookRibbon.Circular
