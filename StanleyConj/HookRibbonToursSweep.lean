import StanleyConj.HookRibbonToursBalance
import StanleyConj.HookRibbonToursCharge

/-!
# Accounting for one physical source

The prefix comparison in `bdd_circular_ridges.md`, §2, equation (2)
(Codex's unpublished notes at `52e4bc7`) holds at every physical cut.
Here we process one more source from the right. We compute the change in
the sum of the two balances and the nonnegative excess left at the exit
of this source. This is a direct counting version of the comparison step
of Lemma 3 there.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a b i j z : ℕ} {S : Finset (LSite p)} {c : Bool}

/-- Top counts have unit increments, since only one input exits at
each target. -/
theorem top_steps (S : Finset (LSite p)) (c : Bool) (i : ℕ) :
    UnitSteps p (topGE S c i) := by
  intro t _
  unfold topGE
  rw [countGE_succ]
  split <;> omega

/-- A new source increases the top counts exactly above its exit. -/
theorem top_step (S : Finset (LSite p)) (c : Bool) (i t : ℕ) :
    topGE S c i t = topGE S c (i+1) t + if exits S c (p+i) < t then 1 else 0 := by
  unfold topGE
  rw [← Nat.add_assoc,countGE_drop]

/-- The complementary update on the right side of the grid. -/
theorem right_step (S : Finset (LSite p)) (c : Bool) (hi : i < p) {t : ℕ} (ht : t ≤ p) :
    rightGE S c i t = rightGE S c (i+1) t + if 2*p-t ≤ exits S c (p+i) then 1 else 0 := by
  have h := right_compl S c i ht
  have h' := right_compl S c (i+1) ht
  rw [countGE_drop] at h
  rw [← Nat.add_assoc] at h'
  split_ifs at * <;> omega

/-- If the new source exits at the top, the previous top count did
not use that target. -/
theorem free_top (he : exits S c (p+i) = z) :
    topGE S c (i+1) (z+1) = topGE S c (i+1) z := by
  unfold topGE
  rw [countGE_succ,← he,symm_apply_apply,ite_eq_right (by omega : ¬ p+(i+1) ≤ p+i),
    Nat.add_zero]

/-- If the new source exits on the right, the previous right count
did not use that target. -/
theorem free_right (hz : z < p) (he : exits S c (p+i) = 2*p-1-z) :
    rightGE S c (i+1) (z+1) = rightGE S c (i+1) z := by
  have e := right_compl S c (i+1) (show z+1 ≤ p from hz)
  have f := right_compl S c (i+1) hz.le
  rw [show 2*p-z = 2*p-1-z+1 by omega,countGE_succ,← he,symm_apply_apply,
    ite_eq_right (by omega : ¬ p+(i+1) ≤ p+i),Nat.add_zero,he] at f
  rw [show 2*p-(z+1) = 2*p-1-z by omega] at e
  omega

/-- Counts in the full top interval are complementary to the attained
rank of the suffix. -/
theorem top_full (S : Finset (LSite p)) (c : Bool) (i : ℕ) :
    topGE S c i p + chainLenFrom S c i = p-i := by
  have h := top_count S c i le_rfl
  rw [height_full] at h
  exact h

/-- The two balances at the cut whose first unread indices in the
two colours are `i` and `j`, counted from the left. -/
def pairBal (S : Finset (LSite p)) (c : Bool) (i j : ℕ) :=
  balance p (topGE S c i) (rightGE S (!c) j) +
    balance p (topGE S (!c) j) (rightGE S c i)

/-- The order of the two colours does not affect their total balance. -/
theorem pairBal_symm (S : Finset (LSite p)) (c : Bool) (i j : ℕ) :
    pairBal S c i j = pairBal S (!c) j i := by
  simp [pairBal,add_comm]

/-- At a top exit the local loss is the excess of preceding top exits
at the target of the new source. -/
theorem sweep_top (h : LineFace a b S) (hi : i < p) (hj : j = i+c.toNat)
    (hz : z < p) (he : exits S c (p+i) = z) :
    chainLenFrom S c i = chainLenFrom S c (i+1) ∧
    rightGE S (!c) j z ≤ topGE S c (i+1) z ∧
    pairBal S c i j + p + (topGE S c (i+1) z - rightGE S (!c) j z) =
      pairBal S c (i+1) j + charge (exits S c) (p+i) + chainLenFrom S c (i+1) := by
  have dom (t : ℕ) (ht : t ≤ p) : rightGE S (!c) j t ≤ topGE S c (i+1) t := by
    have e : i+1 = j+(!c).toNat := by cases c <;> simp at hj ⊢ <;> omega
    rw [e]
    exact mixed_counts h _ _ ht
  have step (t : ℕ) (_ : t ≤ p) :
      topGE S c i t = topGE S c (i+1) t + if z < t then 1 else 0 := by
    rw [top_step,he]
  have same (t : ℕ) (ht : t ≤ p) : rightGE S c i t = rightGE S c (i+1) t := by
    rw [right_step S c hi ht,he,ite_eq_right (by omega : ¬ 2*p-t ≤ z),Nat.add_zero]
  have unchanged : balance p (topGE S (!c) j) (rightGE S c i) =
      balance p (topGE S (!c) j) (rightGE S c (i+1)) := by
    apply sum_congr rfl
    intro t ht
    rw [same t (mem_range.mp ht).le]
  have bal := balance_top hz (top_steps S c (i+1)) dom (free_top he) step
  have rank := same p le_rfl
  rw [rightGE_full,rightGE_full] at rank
  refine ⟨rank,dom z hz.le,?_⟩
  unfold pairBal
  rw [unchanged]
  have := top_full S c (i+1)
  have := charge_top he
  omega

/-- At a right exit the local loss is the excess at the next threshold
after the incoming list has acquired its new target. -/
theorem sweep_right (h : LineFace a b S) (hi : i < p) (hj : j = i+c.toNat)
    (hz : z < p) (he : exits S c (p+i) = 2*p-1-z) :
    chainLenFrom S c i = chainLenFrom S c (i+1) + 1 ∧
    rightGE S c i (z+1) ≤ topGE S (!c) j (z+1) ∧
    pairBal S c i j + p + (topGE S (!c) j (z+1) - rightGE S c i (z+1)) =
      pairBal S c (i+1) j + charge (exits S c) (p+i) + topGE S (!c) j p := by
  have dom (t : ℕ) (ht : t ≤ p) : rightGE S c i t ≤ topGE S (!c) j t := by
    simpa only [hj,Bool.not_not] using mixed_counts h (!c) i ht
  have step (t : ℕ) (ht : t ≤ p) :
      rightGE S c i t = rightGE S c (i+1) t + if z < t then 1 else 0 := by
    rw [right_step S c hi ht,he]
    split_ifs <;> omega
  have same (t : ℕ) (ht : t ≤ p) : topGE S c i t = topGE S c (i+1) t := by
    rw [top_step,he,ite_eq_right (by omega : ¬ 2*p-1-z < t),Nat.add_zero]
  have unchanged : balance p (topGE S c i) (rightGE S (!c) j) =
      balance p (topGE S c (i+1)) (rightGE S (!c) j) := by
    apply sum_congr rfl
    intro t ht
    unfold freeAt
    rw [same t (mem_range.mp ht).le,same _ (mem_range.mp ht)]
  have bal := balance_right hz (top_steps S (!c) j) dom step
  have rank := step p le_rfl
  rw [rightGE_full,rightGE_full,ite_eq_left hz] at rank
  refine ⟨rank,dom _ hz,?_⟩
  unfold pairBal
  rw [unchanged]
  have post := step (z+1) hz
  rw [ite_eq_left (by omega : z < z+1),free_right hz he] at post
  have post_le := dom (z+1) hz
  have := charge_right hi hz he
  omega

/-- The local loss on processing this source. At a top exit we take the
excess before its target and at a right exit we take it just after. -/
def loss (S : Finset (LSite p)) (c : Bool) (i : ℕ) :=
  let y := exits S c (p+i)
  let j := i+c.toNat
  if y < p then topGE S c (i+1) y - rightGE S (!c) j y
  else topGE S (!c) j (2*p-y) - rightGE S c i (2*p-y)

/-- The increase of balance plus local loss has a formula involving
only the charge and suffix ranks. -/
theorem sweep (h : LineFace a b S) (c : Bool) (hi : i < p) (hj : j = i+c.toNat) :
    (chainLenFrom S c i = chainLenFrom S c (i+1) ∧
      pairBal S c i j + p + loss S c i =
        pairBal S c (i+1) j + charge (exits S c) (p+i) + chainLenFrom S c (i+1)) ∨
    (chainLenFrom S c i = chainLenFrom S c (i+1)+1 ∧
      pairBal S c i j + p + loss S c i =
        pairBal S c (i+1) j + charge (exits S c) (p+i) + topGE S (!c) j p) := by
  by_cases ht : exits S c (p+i) < p
  · obtain ⟨r,_,e⟩ := sweep_top h hi hj ht rfl
    exact .inl ⟨r,by simpa only [loss,ite_eq_left ht,hj] using e⟩
  · have bound := exits_lt S c (show p+i < 2*p by omega)
    let z := 2*p-1-exits S c (p+i)
    have hz : z < p := by unfold z; omega
    have he : exits S c (p+i) = 2*p-1-z := by unfold z; omega
    obtain ⟨r,_,e⟩ := sweep_right h hi hj hz he
    have eq : 2*p-exits S c (p+i) = z+1 := by omega
    exact .inr ⟨r,by simpa only [loss,ite_eq_right ht,hj,eq] using e⟩

end SymFun.HookRibbon.Circular.Tours
