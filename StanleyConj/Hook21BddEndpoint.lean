import StanleyConj.Hook21BddPath
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Endpoint and pivot cancellation for the hook path

We prove the coefficient calculation in `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), §3, (8)–(9) and the subsequent pivot correction.
For a fixed path and fixed `β` we index the coefficients by `τ^(-δ)`.
Multiplying by `1-τ` is then a finite difference. No assertion about
convergence or the constant term of the residue sum is needed here.
-/

namespace UnionCorr.Zeta.HookFan.Path

noncomputable section

open Classical

variable {K : Type*} [Field K]

/-- Coefficient of `τ^(-δ)` in the mixed endpoint difference (8). -/
def endpoint (p : Path) (β : K) (δ : ℤ) : K :=
  (β ^ p.data.M δ 0 0 - β ^ (1 + p.data.M δ 1 0) - β ^ (1 + p.data.M δ 0 1) +
    β ^ (2 + p.data.M δ 1 1)) / (1 - β) ^ 2

/-- The mixed difference is constant up to `T-e`. The next `g` terms
come from exact covers, and all later terms vanish. -/
theorem endpoint_eq (p : Path) {β : K} (hβ : β ≠ 0) (h1 : β ≠ 1) (δ : ℤ) :
    endpoint p β δ =
      (if δ ≤ p.data.T - p.data.e then β ^ p.data.T else 0) +
      (if p.data.T < δ ∧ δ ≤ p.data.T + p.data.g then β ^ δ / (1 - β) else 0) := by
  have hn : 1 - β ≠ 0 := sub_ne_zero.mpr h1.symm
  have he : 0 ≤ p.data.e := by
    have h := identities p
    unfold Data.identities at h
    unfold Data.e Data.a Data.c
    omega
  unfold endpoint
  by_cases hl : δ ≤ p.data.T - p.data.e
  · rw [if_pos hl, if_neg (by omega), add_zero,
      endpoint_initial p δ hl (i := 0) (j := 0) le_rfl le_rfl,
      endpoint_initial p δ hl (i := 1) (j := 0) (by decide) le_rfl,
      endpoint_initial p δ hl (i := 0) (j := 1) le_rfl (by decide),
      endpoint_initial p δ hl (i := 1) (j := 1) (by decide) (by decide),
      zpow_add₀ hβ, zpow_add₀ hβ (2 : ℤ), zpow_one, zpow_ofNat, div_eq_iff (pow_ne_zero _ hn)]
    ring
  rw [if_neg hl, zero_add]
  by_cases hh : δ ≤ p.data.T - p.data.e + p.data.g
  · obtain ⟨heq, h₀, h₁, h₂, h₃⟩ := endpoint_middle p δ (by omega) hh
    rw [if_pos (by omega), h₀, h₁, h₂, h₃, show (2 : ℤ) + (δ - 1) = 1 + δ by omega,
      zpow_add₀ hβ, zpow_one]
    field_simp
    ring
  · have hm : ¬ (p.data.T < δ ∧ δ ≤ p.data.T + p.data.g) := by
      rintro ⟨h, h'⟩
      have := excess_eq_zero_of_gap p (by omega)
      omega
    rw [if_neg hm]
    rcases endpoint_final p δ (by omega) with ⟨hx, hy⟩ | ⟨hx, hy⟩
    all_goals
      rw [hx, hy, show (1 : ℤ) + (1 + p.data.M δ 1 1) = 2 + p.data.M δ 1 1 by omega]
      ring

/-- The term from `D/((1-β)W)` has one contribution when an exact cover
remains after using one copy of every even edge. -/
def evenTerm (p : Path) (β : K) (δ : ℤ) : K :=
  if ∃ z w, Cover (shift 1 p) z w (δ - (p.pairs + 1 : ℤ)) then β ^ δ / (1 - β) else 0

/-- The pivot contribution at total `δ` uses `δ-T` copies of the pivot
and the least possible starting edge of the residual exact cover. -/
def pivotTerm (p : Path) (β : K) (δ : ℤ) : K :=
  if 0 < δ - p.data.T ∧ ∃ w, Cover (shift (δ - p.data.T) p) p.data.lo w
    (p.data.T - p.pairs * (δ - p.data.T)) then β ^ p.data.T else 0

/-- The exact-cover subtraction in (9) and the pivot addition result
in a constant sequence cut off at the integer `T-e+g`. -/
theorem corrected_endpoint (p : Path) {β : K} (hβ : β ≠ 0) (h1 : β ≠ 1) (δ : ℤ) :
    endpoint p β δ - evenTerm p β δ + pivotTerm p β δ =
      if δ ≤ p.data.T - p.data.e + p.data.g then β ^ p.data.T else 0 := by
  have he : evenTerm p β δ = if p.data.T < δ ∧ δ ≤ p.data.T + p.data.g then
      β ^ δ / (1 - β) else 0 := by
    simp only [evenTerm, even_edges_iff]
  rw [endpoint_eq p hβ h1, he, add_sub_cancel_right, pivotTerm]
  have hg : 0 ≤ p.data.g := le_max_right _ _
  by_cases hj : 0 < δ - p.data.T
  · simp only [hj, true_and, pivot_cover_iff p _ hj]
    change _ + (if δ - p.data.T ≤ p.data.g then β ^ p.data.T else 0) = _
    by_cases hp : 0 < p.data.g
    · have := excess_eq_zero_of_gap p hp
      rw [if_neg (by omega), zero_add]
      split_ifs <;> first | omega | rfl
    · rw [if_neg (show ¬ δ - p.data.T ≤ p.data.g by omega), add_zero,
        show p.data.g = 0 by omega, add_zero]
  · simp only [hj, false_and, if_false, add_zero]
    by_cases hp : 0 < p.data.g
    · have := excess_eq_zero_of_gap p hp
      rw [if_pos (by omega), if_pos (by omega)]
    · rw [show p.data.g = 0 by omega, add_zero]

/-- Coefficient of `τ^(-δ)` before multiplication by `1-τ`. -/
def beforeDifference (p : Path) (β : K) (δ : ℤ) : K :=
  endpoint p β δ - evenTerm p β δ + pivotTerm p β δ

/-- The final difference is supported at exactly one exponent.
Its monomial is `β^T τ^(-(T-e+g)) = b^T τ^(e-g)` with `b = β/τ`.
This is the pointwise cancellation in (4) starting from (8). -/
theorem single_coefficient (p : Path) {β : K} (hβ : β ≠ 0) (h1 : β ≠ 1) (δ : ℤ) :
    beforeDifference p β δ - beforeDifference p β (δ + 1) =
      if δ = p.data.T - p.data.e + p.data.g then β ^ p.data.T else 0 := by
  simp only [beforeDifference, corrected_endpoint p hβ h1]
  split_ifs <;> first | omega | ring

end

end UnionCorr.Zeta.HookFan.Path
