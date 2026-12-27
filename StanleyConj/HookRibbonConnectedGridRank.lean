import StanleyConj.HookRibbonConnectedGridDouble

/-!
# Rank and the block of zero

Proposition 7 of GPT Astra 6.3, *Interval bounds and changes of matching
in the hook degeneration*, unpublished `bdd_circular_intervals.md` at
`52e4bc7`, §6, and Lemma 1 of `residual_tour.md` at `2253b1a`, §1. The
number of blocks in each prefix increases at a marked X. We count these
by differences of suffix chain lengths.
-/

namespace SymFun.HookRibbon.Circle

open Finset Circular Circular.Tours

variable {p a b i : ℕ} {S : Finset (LSite p)}

/-- A physical X starts an extended arc exactly when its suffix
chain length drops. -/
theorem mate_start (hs : S ∈ supports p a b) (hi : i < p) :
    i+1 ≤ mate a S (i+1) ↔ chainLenFrom S false (i+1) < chainLenFrom S false i := by
  rw [← marked_iff_drop _ _ hi,marked_iff_right _ _ hi,
    block_iff hs (show onLine p a (p+i) from ⟨by omega,by omega⟩),mate_succ]
  unfold Xcoord Ycoord
  omega

/-- **Block count in both rank conventions.** The prefix starting at
0 contributes one block in addition to the attained first rank. -/
theorem grid_count (hs : S ∈ supports p a b) :
    count (gridBlocks a S) (range (p+1)) = a+1 := by
  let x := gridBlocks a S
  have pref (n : ℕ) (hn : n ≤ p) :
      count x (range (n+1)) + chainLenFrom S false n = a+1 := by
    induction n with
    | zero => simp [count,range_one,(support_equality_general hs).1,add_comm]
    | succ n ih =>
      have ih' := ih (by omega)
      have pred := grid_pred hs (mem_range.mpr (show n+1 < p+1 by omega))
      have drop := mate_start hs (i := n) hn
      obtain ⟨lo,up⟩ := chainLen_step S false n
      unfold count at ih' ⊢
      rw [range_add_one,image_insert]
      by_cases h : n+1 ≤ mate a S (n+1)
      · have fresh : x (n+1) ∉ (range (n+1)).image x := by
          intro he
          obtain ⟨j,hj,eq⟩ := mem_image.mp he
          have lt := mem_range.mp hj
          exact lt.not_ge ((pred.2.2 j (mem_range.mpr (by omega)) eq.symm).2 h).1
        rw [card_insert_of_notMem fresh]
        omega
      · have old : x (n+1) ∈ (range (n+1)).image x :=
          mem_image.mpr ⟨_,mem_range.mpr (lt_of_not_ge h),pred.2.1.symm⟩
        rw [insert_eq_of_mem old]
        omega
  have := pref p le_rfl
  have bd := chainLen_width S false p
  change count x _ = _
  omega

/-- The ordinary extra blank cannot meet the other extra blank.
Both would have to occupy the right half of their square. -/
theorem ordinary_extra (hp : p = a+b+1) (hs : S ∈ supports p a b) : exitPos S a < p := by
  by_contra! bad
  have e := output_onLine hs (show onLine p a a from ⟨by omega,fun _ => rfl⟩) bad
  have pair := (join_iff S (e := a) (by omega) b).mp (by
    change exitPos S a + b + 1 = _
    omega)
  obtain ⟨_,hb,eq,_⟩ := support_equality hp hs
  rw [eq,eq] at pair
  have := extra_right hs (by omega)
  have iff := Connected.blank_top_iff S true (show b < p by omega)
  omega

/-- The zero block has a second member in ordinary ranks. -/
theorem ordinary_zero (hp : p = a+b+1) (hs : S ∈ supports p a b) :
    ∃ i ∈ range (p+1), i ≠ 0 ∧ gridBlocks a S 0 = gridBlocks a S i := by
  have ha : a < p := by omega
  have h := ordinary_extra hp hs
  refine ⟨mate a S 0,mate_mem _ _ _,?_,blockName_pair (mem_range.mpr (by omega))⟩
  simp [mate,gridInput,ha.not_ge]
  omega

end SymFun.HookRibbon.Circle
