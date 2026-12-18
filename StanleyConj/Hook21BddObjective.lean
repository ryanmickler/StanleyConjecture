import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Choosing a unique minimizing representation

For the subdivision in §5 of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), we compare rational coefficients by two linear forms and
then by the coefficients themselves in a fixed order. The first form
will be twice the first cost plus the second cost. Its minimum detects
both minima because the same representation attains them. The second
form will measure the negative weights.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Subdivision

open Finset

variable {I : Type*} [Fintype I]

/-- Two linear forms, compared in order. Strict positivity of the
primary form on the nonnegative orthant bounds all the coefficients. -/
structure Objective (I : Type*) where
  /-- The combined cost. -/
  primary : (I → ℚ) →ₗ[ℚ] ℚ
  /-- The cost breaking ties between representations of minimum cost. -/
  secondary : (I → ℚ) →ₗ[ℚ] ℚ
  /-- Nonzero nonnegative combinations have positive cost. -/
  pos : ∀ x, 0 ≤ x → x ≠ 0 → 0 < primary x

namespace Objective

variable (c : Objective I)

/-- Both costs followed by the coefficients. The order of the final
coordinates has no effect on the sign bounds. -/
def entries : (I → ℚ) →ₗ[ℚ] (Fin (Fintype.card I + 2) → ℚ) where
  toFun x := Fin.cons (c.primary x) (Fin.cons (c.secondary x) (x ∘ (Fintype.equivFin I).symm))
  map_add' x y := by
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> simp
  map_smul' a x := by
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> simp

/-- Lexicographic score. Smaller scores are preferred. -/
def score (x : I → ℚ) : Lex (Fin (Fintype.card I + 2) → ℚ) := toLex (c.entries x)

/-- Final tie breaking distinguishes any two different representations. -/
theorem injective : Function.Injective c.score := by
  intro x y h
  have he := toLex.injective h
  ext i
  have hi := congrFun he ((Fintype.equivFin I i).succ.succ)
  simpa [score, entries, -Fin.succ_zero_eq_one] using hi

/-- Adding a fixed representation preserves a strict improvement. -/
theorem add_lt {x y : I → ℚ} (h : c.score x < c.score y) (z : I → ℚ) :
    c.score (x + z) < c.score (y + z) := by
  unfold score
  rw [map_add c.entries, map_add c.entries]
  exact add_lt_add_left h _

/-- A positive rescaling preserves a strict improvement. -/
theorem smul_lt {x y : I → ℚ} (h : c.score x < c.score y) {a : ℚ} (ha : 0 < a) :
    c.score (a • x) < c.score (a • y) := by
  obtain ⟨i, hi, hl⟩ := h
  unfold score
  rw [map_smul c.entries, map_smul c.entries]
  exact ⟨i, fun j hj => congrArg (a * ·) (hi j hj), mul_lt_mul_of_pos_left hl ha⟩

/-- Improving the primary cost suffices. -/
theorem primary_lt {x y : I → ℚ} (h : c.primary x < c.primary y) :
    c.score x < c.score y := by
  refine ⟨0, fun i hi => (Fin.not_lt_zero i hi).elim, ?_⟩
  simpa [score, entries, -Fin.succ_zero_eq_one] using h

/-- With primary cost fixed, improving the secondary cost suffices. -/
theorem secondary_lt {x y : I → ℚ} (h : c.primary x = c.primary y)
    (k : c.secondary x < c.secondary y) : c.score x < c.score y := by
  refine ⟨(0 : Fin (Fintype.card I + 1)).succ, fun i hi => ?_, ?_⟩
  · have : i = 0 := by
      apply Fin.ext
      change i.val < 0 + 1 at hi
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    simp [score, entries, h]
  · simpa [score, entries, -Fin.succ_zero_eq_one] using k

/-- A strictly improving direction must subtract a positive amount in
at least one coordinate. -/
theorem exists_pos {x : I → ℚ} (h : c.score 0 < c.score x) : ∃ i, 0 < x i := by
  by_contra! hh
  have hn : -x ≠ 0 := neg_ne_zero.mpr (fun he => h.ne (congrArg _ he.symm))
  have hp := c.pos (-x) (fun i => neg_nonneg.mpr (hh i)) hn
  rw [map_neg, neg_pos] at hp
  exact h.not_gt (c.primary_lt (by rwa [map_zero]))

end Objective

end UnionCorr.Zeta.HookFan.Subdivision
