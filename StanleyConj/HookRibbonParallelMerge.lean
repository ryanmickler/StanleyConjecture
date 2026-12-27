import StanleyConj.HookRibbonCommonTight

/-!
# Deleting a parallel point in the common-complement rank test

We prove a direct combinatorial reduction for §1 of *A common complement
from two rank tests*, unpublished `common_complement.md` at `91c3699`.
For the parallel-column compression of §6, merge the two blocks of each
input partition before deleting one point. The rank test descends on
arbitrary subsets. This part does not require cyclic adjacency.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A B : Finset ℕ} {i j k : ℕ} {t : ℕ → ℕ} {R : Finset ℕ → ℕ}

/-- A point spanned by j adds no rank to any set containing j. -/
theorem Rank.insert_parallel (h : Rank R) (pair : R {j,i} = R {j}) (hj : j ∈ B) :
    R (insert i B) = R B := by
  refine le_antisymm (le_of_not_gt fun lt => ?_) (h.mono (subset_insert ..))
  have e := h.insert_strict_of_subset (singleton_subset_iff.mpr hj) lt
  rw [pair_comm, pair] at e
  exact lt_irrefl _ e

/-- Deleting i retains a rank-k positroid when another point j spans i.
The rank function on the smaller circle is still R. -/
theorem Positroid.erase_parallel (h : Positroid A k R) (hi : i ∈ A)
    (hj : j ∈ A) (ne : j ≠ i) (pair : R {j,i} = R {j}) :
    Positroid (A.erase i) k R := by
  apply h.restrict (erase_subset ..)
  have e := h.toRank.insert_parallel pair (mem_erase.mpr ⟨ne,hj⟩)
  rwa [insert_erase hi,h.full,eq_comm] at e

/-- The strict test on a singleton excludes loops. The unit bound then
gives rank exactly one. -/
theorem RankTest.singleton_rank (test : RankTest A R t) (h : Positroid A k R)
    (hi : i ∈ A) : R {i} = 1 := by
  have lo := test _ (singleton_subset_iff.mpr hi) (singleton_nonempty i)
  simp [count] at lo
  have up := h.unit.insert_le ∅ i
  simp [h.empty] at up
  omega

/-- Two distinct parallel points must lie in distinct blocks of every
partition passing the rank test. -/
theorem RankTest.parallel_ne (test : RankTest A R t) (hi : i ∈ A) (hj : j ∈ A)
    (ne : j ≠ i) (pair : R {j,i} = 1) : t j ≠ t i := by
  intro same
  have e := test {j,i} (insert_subset hj (singleton_subset_iff.mpr hi))
    (insert_nonempty ..)
  simp [pair,count,same,ne] at e

/-- Merge the blocks of i and j under the name of j. On deleting i,
the former block of i may have no other points. -/
def parallelMerge (j i : ℕ) (t : ℕ → ℕ) (u : ℕ) : ℕ :=
  if t u = t i then t j else t u

/-- With j present, adding i to the original partition gives precisely
the names of the merged partition together with the old name of i. -/
theorem image_parallelMerge (hj : j ∈ B) :
    (insert i B).image t = insert (t i) (B.image (parallelMerge j i t)) := by
  rw [image_insert]
  apply Subset.antisymm
  · intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact mem_insert_self ..
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    by_cases e : t u = t i
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_image.mpr ⟨u,hu,by simp [parallelMerge,e]⟩)
  intro v hv
  rcases mem_insert.mp hv with rfl | h
  · exact mem_insert_self ..
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  apply mem_insert_of_mem
  unfold parallelMerge
  split
  · exact mem_image_of_mem t hj
  · exact mem_image_of_mem t hu

/-- Merging distinct blocks and deleting i decreases the total number
of blocks by exactly one. -/
theorem count_parallelMerge (hi : i ∈ A) (hj : j ∈ A) (ne : j ≠ i)
    (sep : t j ≠ t i) :
    count (parallelMerge j i t) (A.erase i) + 1 = count t A := by
  have old := image_parallelMerge (t := t) (i := i) (mem_erase.mpr ⟨ne,hj⟩)
  rw [insert_erase hi] at old
  have out : t i ∉ (A.erase i).image (parallelMerge j i t) := by
    intro e
    obtain ⟨u,_,eq⟩ := mem_image.mp e
    unfold parallelMerge at eq
    split at eq
    · exact sep eq
    · contradiction
  unfold count
  rw [old,card_insert_of_notMem out]

/-- The size constraint descends because the ground set and block set
each lose one element. -/
theorem RankTest.parallel_size (test : RankTest A R t) (hi : i ∈ A) (hj : j ∈ A)
    (ne : j ≠ i) (pair : R {j,i} = 1) (size : k + count t A = A.card + 1) :
    k + count (parallelMerge j i t) (A.erase i) = (A.erase i).card + 1 := by
  have := count_parallelMerge hi hj ne (test.parallel_ne hi hj ne pair)
  have := card_erase_add_one hi
  omega

/-- The merged partition on the deletion passes every rank test. A set
meeting the merged block is tested after adding both points. Adjoining j
costs at most one rank if new, and i then costs none. -/
theorem RankTest.erase_parallel (test : RankTest A R t) (r : Rank R) (u : UnitRank R)
    (hi : i ∈ A) (hj : j ∈ A) (ne : j ≠ i) (pair : R {j,i} = R {j}) :
    RankTest (A.erase i) R (parallelMerge j i t) := by
  intro B sub nonempty
  have old := sub.trans (erase_subset ..)
  by_cases meets : t j ∈ B.image (parallelMerge j i t)
  · have e := test _ (insert_subset hi (insert_subset hj old)) (insert_nonempty ..)
    have out : i ∉ insert j B := by
      intro m
      exact (notMem_erase i A) (sub ((mem_insert.mp m).resolve_left ne.symm))
    rw [card_insert_of_notMem out,r.insert_parallel pair (mem_insert_self ..)] at e
    have bound : count t (insert i (insert j B)) ≤
        count (parallelMerge j i t) B + 1 := by
      have keep : parallelMerge j i t j = t j := by
        unfold parallelMerge
        split <;> rfl
      unfold count
      rw [image_parallelMerge (mem_insert_self j B),image_insert,keep,insert_eq_of_mem meets]
      exact card_insert_le ..
    by_cases mem : j ∈ B
    · rw [insert_eq_of_mem mem] at e bound
      omega
    rw [card_insert_of_notMem mem] at e
    have := u.insert_le B j
    omega
  have same : B.image (parallelMerge j i t) = B.image t := by
    apply image_congr
    intro v hv
    by_cases eq : t v = t i
    · exact (meets (mem_image.mpr ⟨v,hv,by simp [parallelMerge,eq]⟩)).elim
    simp [parallelMerge,eq]
  rw [count,same]
  exact test B old nonempty

end SymFun.HookRibbon.Circle
