import StanleyConj.UnionHorizontalCycles
import StanleyConj.UnionHorizontalPaths

/-!
# Coordinate flags in the union endpoint formula

Section 4 of `notes/skew_flag_lr/flag_pushforward.md` (29 December 2026).
Use the fixed-flag calculation in `UnionHorizontalPaths` at the normalized cone.
-/

noncomputable section
namespace UnionCorr.Horizontal
variable {μ lam : YoungDiagram} {l : ℕ}

/-- In the localized endpoint model the normalized union cone is
a signed sum of coordinate flags, for any padded determinant size. -/
theorem coefficient_eq_flag_sum_of_endpoint (H : Endpoint cone)
    (ν : YoungDiagram) (hs : lam.size = μ.size + ν.size) (h : μ ≤ lam) (hl : ν.length ≤ l) :
    coefficient μ ν lam = ∑ σ : Equiv.Perm (Fin l), ((Equiv.Perm.sign σ : ℤ) : ℚ) *
      flagCount μ lam (fun j => (ν.rowLen (σ j) : ℤ) - ((σ j : ℕ) : ℤ) + j) := by
  rw [coefficient_eq_lrCoeff_of_endpoint H μ ν lam hs, flag_sum_eq_lrCoeff ν h hl]

end UnionCorr.Horizontal
