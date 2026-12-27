import StanleyConj.HookRibbonWords
import Mathlib.Tactic.Ring

/-!
# Hecke operators counting positive omissions

The comparison in GPT Astra 6.3, *Integral mixed differences for every
hook by a shelling of the circular complex*, unpublished
`mixed_hook_tours.md` at `6a9e64d`, Theorem 7, §6, "Word operations
when the two sites are on one side", fixes an output and the visit
priority of each input. A crossing is always allowed. Omitting it
is allowed exactly when the earlier position has earlier priority.

We give an operator proof for every number of omissions. With a factor
`z` for each omission this is the quadratic relation `T² = 1 + zT`
and the braid relation. The priority is fixed while comparing the
words. It may be chosen separately for each output.
-/

namespace SymFun.HookRibbon.Words.TourHecke

open Equiv Equiv.Perm

variable {α K : Type*} [DecidableEq α] [CommSemiring K]

/-- At positions `i,j` exchange the two names, or omit the crossing
with weight `z` when the visit priority `π` increases. The function
`f` gives the contribution of the remaining word from each state. -/
def op (π : α ↪ ℕ) (z : K) (i j : α) (f : Perm α → K) (σ : Perm α) : K :=
  f (σ * swap i j) + if π (σ i) < π (σ j) then z * f σ else 0

variable (π : α ↪ ℕ) (z : K) (f : Perm α → K) (σ : Perm α) {i j k l : α}

/-- **Double swap.** For two consecutive comparisons of the same
positions, exactly one of the two ways of omitting one comparison
is positive. The term with two omissions is included in `z * op`. -/
theorem quadratic (h : i ≠ j) :
    op π z i j (op π z i j f) σ = f σ + z * op π z i j f σ := by
  have ne := π.injective.ne (σ.injective.ne h)
  rcases lt_or_gt_of_ne ne with a | b
  · simp [op,a,not_lt.mpr a.le]
  · simp [op,b,not_lt.mpr b.le]

/-- Comparisons at disjoint pairs of positions commute, including
the weights of the allowed omissions. -/
theorem commute (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    op π z i j (op π z k l f) σ = op π z k l (op π z i j f) σ := by
  have e : swap i j * swap k l = swap k l * swap i j := by
    rw [mul_swap_eq_swap_mul,swap_apply_of_ne_of_ne hik.symm hjk.symm,
      swap_apply_of_ne_of_ne hil.symm hjl.symm]
  simp only [op,mul_apply,swap_apply_of_ne_of_ne hik hil,swap_apply_of_ne_of_ne hjk hjl,
    swap_apply_of_ne_of_ne hik.symm hjk.symm,swap_apply_of_ne_of_ne hil.symm hjl.symm,
    mul_assoc,e]
  split_ifs <;> ring

/-- **Braid relation with omission weights.** Reversing a triple of
adjacent crossings leaves the entire weighted sum unchanged. -/
theorem braid (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    op π z i j (op π z j k (op π z i j f)) σ =
      op π z j k (op π z i j (op π z j k f)) σ := by
  have e : swap i j * (swap j k * swap i j) = swap j k * (swap i j * swap j k) := by
    rw [← mul_assoc,← mul_assoc,mul_swap_eq_swap_mul (swap i j) j k,
      mul_swap_eq_swap_mul (swap j k) i j,swap_apply_right,swap_apply_left,
      swap_apply_of_ne_of_ne hik.symm hjk.symm,swap_apply_of_ne_of_ne hij hik,
      mul_swap_mul_self,mul_swap_mul_self]
  have ij := π.injective.ne (σ.injective.ne hij)
  have ik := π.injective.ne (σ.injective.ne hik)
  have jk := π.injective.ne (σ.injective.ne hjk)
  simp only [op,mul_apply,swap_apply_left,swap_apply_right,
    swap_apply_of_ne_of_ne hik.symm hjk.symm,swap_apply_of_ne_of_ne hij hik,
    mul_assoc,swap_mul_self,mul_one,e]
  split_ifs <;> first | omega | ring

end SymFun.HookRibbon.Words.TourHecke
