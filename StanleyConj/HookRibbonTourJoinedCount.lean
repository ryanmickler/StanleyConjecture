import StanleyConj.HookRibbonTourHeckeJoin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# A double swap in either part of the joined word

This is the positive count used for the nonshortest word in
`mixed_hook_tours.md` at `6a9e64d`, §6, with the two halves prescribed.
Equality of the two counts uses only a minimum number of crossings
for this output with these halves. Exposing a double swap and
identifying the visit priorities of the grid are separate steps.
-/

noncomputable section

namespace SymFun.HookRibbon.Words.TourHecke

open Equiv Finset Polynomial

variable {m : ℕ} (π : Fin (m+1) ↪ ℕ) (k : ℕ) (D : Set (Fin (m+1)))
  (σ τ : Perm (Fin (m+1))) (u v w : List (Fin m)) (i : Fin m)

open scoped Classical in
/-- All pairs of flaggings with the specified blocks, final permutation,
positive omissions and total number `n` of omissions. -/
def joinedChoices (π : Fin (m+1) ↪ ℕ) (k : ℕ) (D : Set (Fin (m+1)))
    (σ τ : Perm (Fin (m+1))) (u v : List (Fin m)) (n : ℕ) :=
  ((positive π u σ).sigma fun L => positive π v (σ * out L)).filter fun LR =>
    HasBlocks k D (σ * out LR.1) ∧ σ * out LR.1 * out LR.2 = τ ∧
      (u.length - flags LR.1) + (v.length - flags LR.2) = n

/-- The joined enumerator counts pairs of flagged words, with the
block condition checked after reading only the first word. -/
theorem coeff_joinedEnumerator (n : ℕ) :
    (joinedEnumerator π k D σ τ u v).coeff n =
      (joinedChoices π k D σ τ u v n).card := by
  unfold joinedEnumerator joined joinedChoices
  rw [word_sum,finsetSum_coeff,Finset.card_filter,Finset.sum_sigma]
  refine sum_congr rfl fun L _ => ?_
  unfold select
  split
  next hb =>
    rw [word_sum,mul_sum,finsetSum_coeff]
    refine sum_congr rfl fun R _ => ?_
    by_cases he : σ * out L * out R = τ
    · simp [he,hb,← pow_add,coeff_X_pow,eq_comm]
    · simp [he]
  next hb => simp [hb]

/-- The minimum number of crossings for a specified output and
prescribed halves is at least `d`. This hypothesis does not require
a crossing bound for the same output with different halves. -/
def requiresCrossings (k : ℕ) (D : Set (Fin (m+1)))
    (σ τ : Perm (Fin (m+1))) (d : ℕ) : Prop :=
  ∀ L R : List (Fin m × Bool), HasBlocks k D (σ * out L) →
    σ * out L * out R = τ → d ≤ flags L + flags R

/-- At the minimum length there are no terms of degree two. -/
theorem joined_coeff_zero_of_bound
    (bound : requiresCrossings k D σ τ (u.length + v.length)) :
    (joinedEnumerator π k D σ τ u v).coeff 2 = 0 := by
  classical
  rw [coeff_joinedEnumerator]
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  rintro ⟨L,R⟩ h
  obtain ⟨ha,hb,he,hs⟩ := mem_filter.mp h
  obtain ⟨hL,hR⟩ := mem_sigma.mp ha
  have le₁ : flags L ≤ u.length := by
    rw [← show L.length = u.length by simpa using congrArg List.length (positive_word π u σ hL)]
    exact List.countP_le_length
  have le₂ : flags R ≤ v.length := by
    rw [← show R.length = v.length by
      simpa using congrArg List.length (positive_word π v (σ * out L) hR)]
    exact List.countP_le_length
  have := bound L R hb he
  change u.length - flags L + (v.length - flags R) = 2 at hs
  omega

/-- **Double swap in the first grid.** When the target with its
prescribed halves requires all but two crossings, deleting one of
the repeated letters and counting single positive omissions gives
exactly the number of positive pairs in the original words. -/
theorem double_positive_left
    (bound : requiresCrossings k D σ τ ((u ++ v).length + w.length)) :
    (joinedChoices π k D σ τ (u ++ i :: i :: v) w 2).card =
      (joinedChoices π k D σ τ (u ++ i :: v) w 1).card := by
  have zero := joined_coeff_zero_of_bound π k D σ τ (u ++ v) w bound
  rw [← coeff_joinedEnumerator,← coeff_joinedEnumerator]
  unfold joinedEnumerator at *
  rw [joined_double_left,coeff_add,zero,zero_add,coeff_X_mul _ 1]

/-- **Double swap in the second grid.** The same reduction holds
with the first word fixed, under the minimum-length hypothesis
for the two words together. -/
theorem double_positive_right
    (bound : requiresCrossings k D σ τ (w.length + (u ++ v).length)) :
    (joinedChoices π k D σ τ w (u ++ i :: i :: v) 2).card =
      (joinedChoices π k D σ τ w (u ++ i :: v) 1).card := by
  have zero := joined_coeff_zero_of_bound π k D σ τ w (u ++ v) bound
  rw [← coeff_joinedEnumerator,← coeff_joinedEnumerator]
  unfold joinedEnumerator at *
  rw [joined_double_right,coeff_add,zero,zero_add,coeff_X_mul _ 1]

end SymFun.HookRibbon.Words.TourHecke
