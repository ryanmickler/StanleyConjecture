import StanleyConj.HookRibbonToursJoin

/-!
# Prefix counts in the decreasing sorting grid

This implements the comparison step in Codex's unpublished
`bdd_circular_chains.md`, §3, Lemma 4 at `52e4bc7`. A permutation sends
inputs to positions. Blanks keep their distinct input numbers and
compare as equals. Each prefix counts the inputs meeting a given
threshold. We also compare the sorting grid with the forward grid of
actual swaps used by the tour.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p t q k n : ℕ} {S : Finset (LSite p)} {c : Bool}

/-- The number of entries at least `q` in the first `n` positions. -/
def countGE (σ : Perm ℕ) (q n : ℕ) : ℕ :=
  ∑ i ∈ range n, if q ≤ σ.symm i then 1 else 0

/-- Adding a position counts exactly its input when it reaches the threshold. -/
theorem countGE_succ (σ : Perm ℕ) (q n : ℕ) :
    countGE σ q (n+1) = countGE σ q n + if q ≤ σ.symm n then 1 else 0 :=
  sum_range_succ _ _

/-- Initial prefix counts. -/
theorem countGE_refl (q n : ℕ) : countGE (Equiv.refl ℕ) q n = n-q := by
  induction n with
  | zero => simp [countGE]
  | succ n ih => rw [countGE_succ,ih,show (Equiv.refl ℕ).symm n = n from rfl]; split <;> omega

/-- Only a prefix splitting the adjacent positions can change in one swap. -/
theorem countGE_swap (σ : Perm ℕ) (q k : ℕ) {n : ℕ} (hne : n ≠ k+1) :
    countGE (σ.trans (swap k (k+1))) q n = countGE σ q n := by
  have small (m : ℕ) (hm : m ≤ k) :
      countGE (σ.trans (swap k (k+1))) q m = countGE σ q m := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    simp [swap_apply_of_ne_of_ne (show i ≠ k by omega) (show i ≠ k+1 by omega)]
  by_cases h : n ≤ k
  · exact small n h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show k+2 ≤ n by omega)
  clear h hne
  induction d with
  | zero =>
    simp only [Nat.add_zero,countGE_succ,small k le_rfl,symm_trans_apply,
      symm_swap,swap_apply_left,swap_apply_right]
    omega
  | succ d ih =>
    rw [← Nat.add_assoc (k+2) d 1,countGE_succ,countGE_succ,ih]
    simp [swap_apply_of_ne_of_ne (show k+2+d ≠ k by omega) (show k+2+d ≠ k+1 by omega)]

/-- The new split prefix is bounded by the previous two adjacent prefixes. -/
theorem countGE_bound (σ : Perm ℕ) (q k : ℕ) :
    countGE σ q (k+1) ≤ min (countGE σ q k + 1) (countGE σ q (k+2)) := by
  simp only [countGE_succ]
  split_ifs <;> omega

/-- A decreasing comparison at positions `k,k+1` puts the larger label
first unless both are blanks. -/
def compareAt (p k : ℕ) (σ : Perm ℕ) : Perm ℕ :=
  if p ≤ σ.symm (k+1) ∧ σ.symm k < σ.symm (k+1) then σ.trans (swap k (k+1)) else σ

/-- A decreasing comparison attains the largest possible split prefix
simultaneously at every threshold above the blanks. -/
theorem countGE_compare (σ : Perm ℕ) (k : ℕ) (hq : p ≤ q) :
    countGE (compareAt p k σ) q (k+1) =
      min (countGE σ q k + 1) (countGE σ q (k+2)) := by
  unfold compareAt
  split
  · rw [countGE_succ,countGE_swap _ _ _ (by omega)]
    simp only [symm_trans_apply,symm_swap,swap_apply_left,countGE_succ]
    split_ifs <;> omega
  · simp only [countGE_succ]
    split_ifs <;> omega

/-- Sorting retains the order at contacts and makes a decreasing
comparison at every empty cell. -/
def sorted (S : Finset (LSite p)) (c : Bool) : ℕ → Perm ℕ
  | 0 => Equiv.refl _
  | t+1 => if contactAt S c t then sorted S c t
    else compareAt p (lower p t) (sorted S c t)

/-- The other prefix counts are unchanged throughout this step. -/
theorem sorted_stable (S : Finset (LSite p)) (c : Bool) (t q : ℕ)
    (hne : n ≠ lower p t + 1) :
    countGE (sorted S c (t+1)) q n = countGE (sorted S c t) q n := by
  rw [sorted]
  unfold compareAt
  split_ifs
  all_goals first | rfl | exact countGE_swap _ _ _ hne

/-- At an empty site the new middle prefix is determined by its two neighbours. -/
theorem sorted_empty (hn : contactAt S c t = false) (hq : p ≤ q) :
    countGE (sorted S c (t+1)) q (lower p t+1) =
      min (countGE (sorted S c t) q (lower p t) + 1)
        (countGE (sorted S c t) q (lower p t+2)) := by
  rw [sorted,hn,ite_eq_right (by decide : ¬ false = true)]
  exact countGE_compare _ _ hq

/-- For arbitrary supports, actual swaps never give more large entries
in a prefix than decreasing sort does. -/
theorem forward_le_sorted (S : Finset (LSite p)) (c : Bool) (hq : p ≤ q) (t n : ℕ) :
    countGE (forward S c t) q n ≤ countGE (sorted S c t) q n := by
  induction t generalizing n with
  | zero => exact le_rfl
  | succ t ih =>
    cases h : contactAt S c t
    · have st : forward S c (t+1) =
          (forward S c t).trans (swap (lower p t) (lower p t+1)) := by
        rw [forward,forwardMove,h]; rfl
      by_cases hn : n = lower p t+1
      · subst n
        rw [sorted_empty h hq]
        apply (countGE_bound _ _ _).trans
        rw [st,countGE_swap _ _ _ (by omega),countGE_swap _ _ _ (by omega)]
        exact min_le_min (Nat.add_le_add_right (ih _) _) (ih _)
      · rw [sorted_stable S c t q hn,st,countGE_swap _ _ _ hn]
        exact ih _
    · rw [forward,forwardMove,sorted,h]
      exact ih _

end SymFun.HookRibbon.Circular.Tours
