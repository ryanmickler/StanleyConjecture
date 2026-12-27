import Mathlib.Algebra.Order.BigOperators.Group.Finset
import StanleyConj.HookRibbonPrefixMomentDifference
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi

/-!
# Reciprocity for weighted gaps

In a fixed linear extension the mandatory gaps have already been subtracted.
Each remaining gap is a free natural number of positive integral cost.
This proves the gap calculation of `prefix_count.md` §6 at `6ea539c`
by finite differences and disjoint unions.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PrefixMoment

open Finset

variable {ι : Type} {s : Finset ι} {w : ι → ℤ} {i : ι} {n : ℤ}

/-- Weighted gaps supported on s, with total cost at most n. -/
abbrev Ball (s : Finset ι) (w : ι → ℤ) (n : ℤ) :=
  {g : ι → ℕ // (∀ j, j ∉ s → g j = 0) ∧ ∑ j ∈ s, w j * g j ≤ n}

/-- Each free coordinate is bounded by the nonnegative part of the budget. -/
theorem ball_finite [Fintype ι] (hw : ∀ j, 0 < w j) (s : Finset ι) (n : ℤ) :
    Finite (Ball s w n) := by
  have b (g : Ball s w n) (j : ι) : g.val j < n.toNat+1 := by
    by_cases hj : j ∈ s
    · have he : w j * g.val j ≤ n :=
        (single_le_sum (f := fun k => w k * (g.val k : ℤ))
          (fun k _ => Int.mul_nonneg (hw k).le (Int.natCast_nonneg _)) hj).trans g.property.2
      have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ w j from hw j) (Int.natCast_nonneg (g.val j))
      omega
    rw [g.property.1 _ hj]
    omega
  apply Finite.of_injective (fun g : Ball s w n => fun j : ι =>
    (⟨g.val j, b g j⟩ : Fin (n.toNat+1)))
  intro g h e
  exact Subtype.ext (funext fun j => congrArg Fin.val (congrFun e j))

/-- Integral cumulative count, defined on all integers including negative budgets. -/
def gaps (s : Finset ι) (w : ι → ℤ) (n : ℤ) : ℤ := Nat.card (Ball s w n)

/-- With no free gaps the budget must be nonnegative. -/
theorem gaps_empty (w : ι → ℤ) (n : ℤ) :
    gaps ∅ w n = if 0 ≤ n then 1 else 0 := by
  unfold gaps
  have hz (x : Ball ∅ w n) : x.val = 0 := funext fun j => x.property.1 _ (notMem_empty _)
  split
  next h =>
    have : Nonempty (Ball ∅ w n) := ⟨⟨0,by simp [h]⟩⟩
    have : Subsingleton (Ball ∅ w n) := ⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩
    simp [Nat.card_unique]
  next h =>
    have : IsEmpty (Ball ∅ w n) := ⟨fun x => h (by simpa using x.property.2)⟩
    simp

variable [DecidableEq ι]

/-- Increasing a gap inside the allowed set changes the cost by its weight. -/
theorem gap_update (hi : i ∈ s) (w : ι → ℤ) (g : ι → ℕ) (k : ℕ) :
    ∑ j ∈ s, w j * (Function.update g i k j : ℤ) =
    ∑ j ∈ s, w j * (g j : ℤ) + w i * ((k : ℤ) - g i) := by
  rw [← add_sum_erase _ _ hi,← add_sum_erase _ (fun j => w j * (g j : ℤ)) hi,
    Function.update_self, sum_congr (rfl : s.erase i = s.erase i)
      (fun j hj => congrArg (fun x : ℕ => w j * (x : ℤ))
        (Function.update_of_ne (mem_erase.mp hj).1 k g))]
  ring

/-- In a positive gap remove one unit, leaving precisely the smaller budget. -/
def positiveEquiv (hi : i ∈ s) (w : ι → ℤ) (n : ℤ) :
    {g : Ball s w n // g.val i ≠ 0} ≃ Ball s w (n-w i) where
  toFun g := ⟨Function.update g.val.val i (g.val.val i - 1),by
    refine ⟨fun j hj => ?_,?_⟩
    · rw [Function.update_of_ne (show j ≠ i from fun h => hj (h ▸ hi))]
      exact g.val.property.1 _ hj
    rw [gap_update hi, show (↑(g.val.val i - 1 : ℕ) : ℤ) - g.val.val i = -1 by
      have := g.property; omega,mul_neg_one]
    have := g.val.property.2
    omega⟩
  invFun g := ⟨⟨Function.update g.val i (g.val i + 1),by
    refine ⟨fun j hj => ?_,?_⟩
    · rw [Function.update_of_ne (show j ≠ i from fun h => hj (h ▸ hi))]
      exact g.property.1 _ hj
    rw [gap_update hi, show (↑(g.val i + 1 : ℕ) : ℤ) - g.val i = 1 by omega,mul_one]
    have := g.property.2
    omega⟩,by simp⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr g.property)]
  right_inv g := by
    apply Subtype.ext
    simp

/-- Freezing one gap at zero deletes its index. -/
def zeroEquiv (hi : i ∈ s) (w : ι → ℤ) (n : ℤ) :
    {g : Ball s w n // g.val i = 0} ≃ Ball (s.erase i) w n where
  toFun g := ⟨g.val.val,by
    constructor
    · intro j hj
      by_cases e : j = i
      · exact e ▸ g.property
      exact g.val.property.1 _ (fun h => hj (mem_erase.mpr ⟨e,h⟩))
    have h := g.val.property.2
    rw [← add_sum_erase _ _ hi, g.property] at h
    simpa using h⟩
  invFun g := ⟨⟨g.val,fun j hj => g.property.1 _ (fun h => hj (mem_erase.mp h).2),by
    rw [← add_sum_erase _ _ hi, g.property.1 i (notMem_erase _ _)]
    simpa using g.property.2⟩,g.property.1 i (notMem_erase _ _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Difference with step wᵢ removes gap i. -/
theorem gaps_diff [Fintype ι] (hw : ∀ j, 0 < w j) (hi : i ∈ s) (n : ℤ) :
    gaps s w n - gaps s w (n-w i) = gaps (s.erase i) w n := by
  have := ball_finite hw s n
  have eq := Nat.card_congr (Equiv.sumCompl (fun g : Ball s w n => g.val i = 0))
  rw [Nat.card_sum,Nat.card_congr (zeroEquiv hi w n),Nat.card_congr (positiveEquiv hi w n)] at eq
  unfold gaps
  omega

/-- Two prescribed base costs summing to the total cost of one unit
in every gap give reciprocal cumulative counts. -/
theorem gaps_reciprocal [Fintype ι] (hw : ∀ j, 0 < w j)
    (s : Finset ι) (r t : ℤ) (h : r + t = ∑ i ∈ s, w i) :
    Reciprocal s.card (fun n => gaps s w (n-r)) (fun n => gaps s w (n-t)) := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    simp only [sum_empty] at h
    rw [card_empty,show t = -r by omega]
    simpa only [gaps_empty,sub_nonneg] using reciprocal_zero r
  | @insert i s hi ih =>
    rw [sum_insert hi] at h
    rw [card_insert_of_notMem hi]
    apply Reciprocal.step (w i) (hw i) (ih (t-w i) (by omega))
    · intro n
      rw [show n-w i-r = n-r-w i by omega,gaps_diff hw (mem_insert_self i s),erase_insert hi]
    intro n
    rw [show n+w i-t = n-(t-w i) by omega]
    simpa only [show n-(t-w i)-w i = n-t by omega,erase_insert hi] using
      gaps_diff hw (mem_insert_self i s) (n-(t-w i))

end SymFun.HookRibbon.Circular.PrefixMoment
