import StanleyConj.HookRibbonTruncateRank

/-!
# Rank losses and cyclic bounds at infinity

The combinatorial replacement for the third rank drop in
*A common complement from two rank tests*, unpublished
`common_complement.md` at `91c3699`,
§5, after (5). In the 26 December 2026 rank argument the contraction
is by a generic point of the line ij. The rank decreases on a set
exactly when it omits i and spans the pair. The interval comparison
uses only independence or the indicated rank equality at j.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A B I : Finset ℕ} {i j k : ℕ} {R : Finset ℕ → ℕ}

/-- The new i is a coloop. Removing it from any set containing it
reduces the new rank by exactly one. -/
theorem truncateRank_coloop (R : Finset ℕ → ℕ) (j : ℕ) (hi : i ∈ B) :
    truncateRank i j R (B.erase i) + 1 = truncateRank i j R B := by
  simp [truncateRank,hi]

/-- Sets omitting i lose at most one unit and never gain rank. -/
theorem truncateRank_of_notMem (R : Finset ℕ → ℕ) (j : ℕ) (hi : i ∉ B) :
    truncateRank i j R B = R B - (if R (insert i (insert j B)) = R B then 1 else 0) := by
  simp [truncateRank,hi]

/-- If i is present, the new rank is bounded both by the cost of
restoring i after deletion and by the old rank after adjoining j.
One of the two bounds is attained. -/
theorem Rank.truncate_of_mem (h : Rank R) (pair : R {i,j} = 2) (hi : i ∈ B) :
    truncateRank i j R B = min (R (B.erase i) + 1) (R (insert j B)) := by
  have e : ({i,j} : Finset ℕ) ∪ B.erase i = insert j B := by
    ext z
    simp only [mem_union,mem_insert,mem_singleton,mem_erase]
    by_cases eq : z = i
    · subst z; simp [hi]
    · tauto
  have pos := h.mono (show ({i,j} : Finset ℕ) ⊆ insert j B from
    insert_subset (mem_insert_of_mem hi) (singleton_subset_iff.mpr (mem_insert_self _ _)))
  rw [h.truncate_eq,principalTruncation,e,ite_eq_left hi]
  omega

/-- A set containing i cannot lose rank. The old unit bound controls
the deletion term and monotonicity controls the term adjoining j. -/
theorem Positroid.le_truncate_of_mem (h : Positroid A k R)
    (pair : R {i,j} = 2) (hi : i ∈ B) : R B ≤ truncateRank i j R B := by
  rw [h.toRank.truncate_of_mem pair hi]
  have le := h.unit.insert_le (B.erase i) i
  rw [insert_erase hi] at le
  exact le_min le (h.mono (subset_insert _ _))

/-- **Loss at infinity.** A strict drop forces omission of i and
the old rank equality for adjoining both points. The loss is exactly
one, on arbitrary finite sets, with no interval hypothesis. -/
theorem Positroid.truncate_loss (h : Positroid A k R) (pair : R {i,j} = 2)
    (loss : truncateRank i j R B < R B) :
    i ∉ B ∧ R (insert i (insert j B)) = R B ∧ truncateRank i j R B + 1 = R B := by
  have hi : i ∉ B := fun m => loss.not_ge (h.le_truncate_of_mem pair m)
  refine ⟨hi,?_⟩
  rw [truncateRank_of_notMem R j hi] at loss ⊢
  split_ifs at loss ⊢ <;> omega

/-- Conversely every set omitting i that spans the pair loses one
unit, since the pair has positive rank. -/
theorem Positroid.truncate_loss_iff (h : Positroid A k R) (pair : R {i,j} = 2) :
    truncateRank i j R B < R B ↔ i ∉ B ∧ R (insert i (insert j B)) = R B := by
  constructor
  · intro loss
    obtain ⟨hi,e,_⟩ := h.truncate_loss pair loss
    exact ⟨hi,e⟩
  rintro ⟨hi,eq⟩
  have le := h.mono (show ({i,j} : Finset ℕ) ⊆ insert i (insert j B) from
    insert_subset (mem_insert_self _ _)
      (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self _ _))))
  rw [truncateRank_of_notMem R j hi,ite_eq_left eq]
  omega

/-- The full rank is unchanged if deleting i had full rank and
both endpoints of the line belong to the ground set. -/
theorem Positroid.truncate_full (h : Positroid A k R) (hi : i ∈ A) (hj : j ∈ A)
    (pair : R {i,j} = 2) (del : R (A.erase i) = k) : truncateRank i j R A = k := by
  rw [h.toRank.truncate_of_mem pair hi,insert_eq_of_mem hj,h.full,del]
  omega

/-- The new rank of the deletion is exactly one less than k. -/
theorem Positroid.truncate_erase (h : Positroid A k R) (hi : i ∈ A) (hj : j ∈ A)
    (pair : R {i,j} = 2) (del : R (A.erase i) = k) :
    truncateRank i j R (A.erase i) + 1 = k :=
  (truncateRank_coloop R j hi).trans (h.truncate_full hi hj pair del)

/-- **The strict drop at infinity.** On the whole ground set
except i the new rank is strictly less than the old rank. -/
theorem Positroid.truncate_drop (h : Positroid A k R) (hi : i ∈ A) (hj : j ∈ A)
    (pair : R {i,j} = 2) (del : R (A.erase i) = k) :
    truncateRank i j R (A.erase i) < R (A.erase i) := by
  have := h.truncate_erase hi hj pair del
  omega

/-- A set can gain rank only if it contains i, omits j, is
dependent, and increases in old rank on adjoining j. -/
theorem Positroid.truncate_gain (h : Positroid A k R) (pair : R {i,j} = 2)
    (gain : R B < truncateRank i j R B) :
    i ∈ B ∧ j ∉ B ∧ R B < B.card ∧ R B < R (insert j B) := by
  by_cases hi : i ∈ B
  · have card := gain.trans_le (h.truncate_le_card i j B)
    rw [h.toRank.truncate_of_mem pair hi] at gain
    have more := gain.trans_le (min_le_right _ _)
    exact ⟨hi,fun m => more.ne (congrArg R (insert_eq_of_mem m)).symm,card,more⟩
  rw [truncateRank_of_notMem R j hi] at gain
  exact (gain.not_ge (Nat.sub_le _ _)).elim

/-- **Cyclic interval bound at infinity.** Only intervals containing
i and missing j require an assumption. It suffices that each is
independent or already spans j. -/
theorem Positroid.truncate_cyclic_le (h : Positroid A k R) (pair : R {i,j} = 2)
    (cond : ∀ I, Cyclic A I → i ∈ I → j ∉ I → R I = I.card ∨ R (insert j I) = R I)
    (cyc : Cyclic A I) : truncateRank i j R I ≤ R I := by
  by_contra! gain
  obtain ⟨hi,hj,dep,more⟩ := h.truncate_gain pair gain
  exact (cond I cyc hi hj).elim dep.ne more.ne'

end SymFun.HookRibbon.Circle
