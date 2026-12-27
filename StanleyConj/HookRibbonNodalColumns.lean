import StanleyConj.HookRibbonNodalChanges
import StanleyConj.WGATangent

/-!
# Coefficient recovery in the monomial hook

The first column of each shift is the vector of its monomial. This gives
the three independence statements in the tangent calculation of Codex,
`bdd_hook_germ.md` at `52e4bc7`, §2 after (7). A zeroth power on the
opposite axis contributes at the corner, disjoint from every positive
power on the first axis.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open UnionCorr UnionCorr.WGA UnionCorr.WGA.Tangent

variable {μ : YoungDiagram} {a b n : ℕ}

/-- Horizontal powers shift by the exponent along the row. -/
theorem horizontal_power (k : ℕ) : mat0 μ .x ^ k = sh μ (0,k) := by
  induction k with
  | zero => exact (pow_zero _).trans (sh_zero (μ := μ)).symm
  | succ k ih => rw [pow_succ, ih, mat0_x, sh_mul]; rfl

/-- Vertical powers shift by the exponent along the column. -/
theorem vertical_power (k : ℕ) : mat0 μ .y ^ k = sh μ (k,0) := by
  induction k with
  | zero => exact (pow_zero _).trans (sh_zero (μ := μ)).symm
  | succ k ih => rw [pow_succ, ih, mat0_y, sh_mul]; rfl

/-- Positive powers in the horizontal direction are shifts on the arm. -/
theorem arm_terms (p : Fin n → ℂ) :
    mat0 μ .x * terms p (mat0 μ .x) = ∑ i, p i • sh μ (0,i.val+1) := by
  simp only [terms, Finset.mul_sum, Matrix.mul_smul, ← pow_succ']
  simp only [horizontal_power]

/-- Positive powers in the vertical direction are shifts on the leg. -/
theorem leg_terms (q : Fin n → ℂ) :
    mat0 μ .y * terms q (mat0 μ .y) = ∑ j, q j • sh μ (j.val+1,0) := by
  simp only [terms, Finset.mul_sum, Matrix.mul_smul, ← pow_succ']
  simp only [vertical_power]

local notation "X₀" => mat0 (hookShape a b) Dir.x
local notation "Y₀" => mat0 (hookShape a b) Dir.y

/-- The positive powers on the two axes jointly detect all changes of
coordinates, including for a row, column or singleton. -/
theorem changes_zero (c : Fin b → ℂ) (d : Fin a → ℂ)
    (h : terms c Y₀ * Y₀ + X₀ * terms d X₀ = 0) : c = 0 ∧ d = 0 := by
  rw [arm_terms] at h
  simp only [terms, Finset.sum_mul, Matrix.smul_mul, ← pow_succ] at h
  simp only [vertical_power] at h
  constructor
  · funext j
    have hj := congrArg (fun M => M (cy a j.isLt) (cx b (Nat.zero_le a))) h
    simpa [Matrix.sum_apply, sh, cx, cy, Prod.ext_iff, ← Fin.ext_iff] using hj
  · funext i
    have hi := congrArg (fun M => M (cx b i.isLt) (cx b (Nat.zero_le a))) h
    simpa [Matrix.sum_apply, sh, cx, Prod.ext_iff, ← Fin.ext_iff] using hi

/-- The positive horizontal powers together with the last vertical power
detect the coefficients of the second relation in (6). -/
theorem arm_zero (p : Fin a → ℂ) (u : ℂ)
    (h : X₀ * terms p X₀ + u • Y₀ ^ b = 0) : p = 0 ∧ u = 0 := by
  rw [arm_terms, vertical_power] at h
  constructor
  · funext i
    have hi := congrArg (fun M => M (cx b i.isLt) (cx b (Nat.zero_le a))) h
    simpa [Matrix.sum_apply, sh, cx, Prod.ext_iff, ← Fin.ext_iff] using hi
  · have hu := congrArg (fun M => M (cy a (le_refl b)) (cx b (Nat.zero_le a))) h
    simpa [Matrix.sum_apply, sh, cx, cy, Prod.ext_iff] using hu

/-- The positive vertical powers together with the last horizontal power
detect the coefficients of the third relation in (6). -/
theorem leg_zero (q : Fin b → ℂ) (v : ℂ)
    (h : Y₀ * terms q Y₀ + v • X₀ ^ a = 0) : q = 0 ∧ v = 0 := by
  rw [leg_terms, horizontal_power] at h
  constructor
  · funext j
    have hj := congrArg (fun M => M (cy a j.isLt) (cx b (Nat.zero_le a))) h
    simpa [Matrix.sum_apply, sh, cx, cy, Prod.ext_iff, ← Fin.ext_iff] using hj
  · have hv := congrArg (fun M => M (cx b (le_refl a)) (cx b (Nat.zero_le a))) h
    simpa [Matrix.sum_apply, sh, cx, Prod.ext_iff] using hv

end SymFun.HookRibbon.Nodal
