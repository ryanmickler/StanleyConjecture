import StanleyConj.HookRibbonParallelMerge
import StanleyConj.HookRibbonExchangeConsecutive

/-!
# The adjacent parallel reduction for a common complement

For the common-complement theorem of §1 of *A common complement from two
rank tests*, unpublished `common_complement.md` at `91c3699`, we
implement the adjacent parallel compression of §6 directly on the
partitions. The two input partitions may cross. Duplicating the block of
j at its successor i preserves noncrossing of their common partner. The
proof uses ranks on arbitrary subsets and no realization.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A B : Finset ℕ} {i j k a b : ℕ} {t x : ℕ → ℕ} {R : Finset ℕ → ℕ}

/-- Identify i with j and leave every other point fixed. A partition x
on the deletion extends to the original circle by composing with this map. -/
def parallelPoint (j i u : ℕ) : ℕ := if u = i then j else u

/-- Identifying consecutive points gives a map into the deletion. -/
theorem Consecutive.parallelPoint_mem (c : Consecutive A j i) (ha : a ∈ A) :
    parallelPoint j i a ∈ A.erase i := by
  by_cases e : a = i
  · simpa [parallelPoint,e] using mem_erase.mpr ⟨c.ne,c.left⟩
  simpa [parallelPoint,e] using mem_erase.mpr ⟨e,ha⟩

/-- On any set omitting i, the identification is the identity. -/
theorem image_parallelPoint_of_notMem (out : i ∉ B) :
    B.image (parallelPoint j i) = B := by
  have e : Set.EqOn (parallelPoint j i) id ↑B := by
    intro u hu
    have ne : u ≠ i := fun eq => out (eq ▸ hu : i ∈ B)
    simp [parallelPoint,ne]
  rw [image_congr e,image_id]

/-- When i belongs to B, the image replaces i by j, keeping just one
copy of j if both already belonged to B. -/
theorem image_parallelPoint_of_mem (mem : i ∈ B) :
    B.image (parallelPoint j i) = insert j (B.erase i) := by
  have e := image_insert (f := parallelPoint j i) (a := i) (s := B.erase i)
  rwa [insert_erase mem,image_parallelPoint_of_notMem (notMem_erase i B),
    show parallelPoint j i i = j by simp [parallelPoint]] at e

/-- Identifying parallel nonloops preserves the rank of every subset,
including sets that contain only one of the two points. -/
theorem Rank.image_parallelPoint (h : Rank R) (pair : R {j,i} = R {j})
    (same : R {j,i} = R {i}) (B : Finset ℕ) :
    R (B.image (parallelPoint j i)) = R B := by
  by_cases mem : i ∈ B
  · rw [image_parallelPoint_of_mem mem,
      ← h.insert_parallel pair (mem_insert_self j (B.erase i)),
      insert_comm,insert_erase mem]
    rw [pair_comm] at same
    exact h.insert_parallel same mem
  rw [image_parallelPoint_of_notMem mem]

/-- The identification is order preserving except when the first point
of the linear order moves to the last. -/
theorem Consecutive.parallelPoint_le (c : Consecutive A j i) (ha : a ∈ A) (hb : b ∈ A)
    (lt : a < b) (away : i ≤ j → a ≠ i) :
    parallelPoint j i a ≤ parallelPoint j i b := by
  have := c.cut ha
  have := c.cut hb
  unfold parallelPoint
  split_ifs <;> omega

/-- Duplicating the predecessor's block at the deleted point preserves
noncrossing. Across the cut the four images may be cyclically rotated. -/
theorem NC.duplicate_parallel (hx : NC (A.erase i) x) (c : Consecutive A j i) :
    NC A (x ∘ parallelPoint j i) := by
  intro a b d e ha hb hd he l m r p q
  simp only [Function.comp_apply] at p q ⊢
  by_contra ne
  have diff : parallelPoint j i b ≠ parallelPoint j i d :=
    fun eq => ne (p.trans (congrArg x eq.symm))
  have diff' : parallelPoint j i d ≠ parallelPoint j i e :=
    fun eq => ne (p.trans ((congrArg x eq).trans q.symm))
  have lo := c.cut ha
  have bd := lt_of_le_of_ne (c.parallelPoint_le hb hd m (by omega)) diff
  have de := lt_of_le_of_ne (c.parallelPoint_le hd he r (by omega)) diff'
  have va := c.parallelPoint_mem ha
  have vb := c.parallelPoint_mem hb
  have vd := c.parallelPoint_mem hd
  have ve := c.parallelPoint_mem he
  by_cases wrap : i ≤ j ∧ a = i
  · have le : parallelPoint j i e ≤ parallelPoint j i a := by
      have := c.cut he
      unfold parallelPoint
      split_ifs <;> omega
    have ea := lt_of_le_of_ne le (fun eq => ne ((congrArg x eq.symm).trans q.symm))
    exact ne (p.trans (hx vb vd ve va bd de ea q p.symm).symm)
  have ab := lt_of_le_of_ne (c.parallelPoint_le ha hb l (by omega))
    (fun eq => ne (congrArg x eq))
  exact ne (hx va vb vd ve ab bd de p q)

/-- A noncrossing family member on the deletion extends by duplicating
the block at j. The image of the whole circle is the deletion, and the
image of each subset has the original rank. -/
theorem Family.duplicate_parallel (hx : Family (A.erase i) k R x) (c : Consecutive A j i)
    (r : Rank R) (pair : R {j,i} = R {j}) (same : R {j,i} = R {i}) :
    Family A k R (x ∘ parallelPoint j i) := by
  refine ⟨hx.1.duplicate_parallel c,?_,?_⟩
  · rw [count,← image_image,image_parallelPoint_of_mem c.right,
      insert_eq_of_mem (mem_erase.mpr ⟨c.ne,c.left⟩)]
    exact hx.2.1
  intro B sub
  have small : B.image (parallelPoint j i) ⊆ A.erase i := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact c.parallelPoint_mem (sub hu)
  rw [count,← image_image,← r.image_parallelPoint pair same B]
  exact hx.2.2 _ small

/-- If i and j agree on a predicate constant on the original blocks,
that predicate is also constant on the merged blocks. -/
theorem Invariant.merge_parallel {P : ℕ → Prop} (h : Invariant A t P)
    (hi : i ∈ A) (hj : j ∈ A) (same : P i ↔ P j) :
    Invariant (A.erase i) (parallelMerge j i t) P := by
  intro a b ha hb eq
  have va := (mem_erase.mp ha).2
  have vb := (mem_erase.mp hb).2
  unfold parallelMerge at eq
  split at eq <;> rename_i ea <;> split at eq <;> rename_i eb
  · exact h va vb (ea.trans eb.symm)
  · exact (h va hi ea).trans (same.trans (h hj vb eq))
  · exact (h va hj eq).trans (same.symm.trans (h hi vb eb.symm))
  · exact h va vb eq

/-- The duplicate identifies i and j, so every common invariant on the
full circle descends to one for the merged input and the smaller partner. -/
theorem Joined.duplicate_parallel (h : Joined (A.erase i) (parallelMerge j i t) x)
    (c : Consecutive A j i) : Joined A t (x ∘ parallelPoint j i) := by
  intro P ht hx a ha b hb
  have same : P i ↔ P j := hx c.right c.left (by simp [parallelPoint,c.ne])
  have small : Invariant (A.erase i) x P := by
    intro u v hu hv eq
    obtain ⟨nu,au⟩ := mem_erase.mp hu
    obtain ⟨nv,av⟩ := mem_erase.mp hv
    exact hx au av (by simpa [parallelPoint,nu,nv] using eq)
  have back (u : ℕ) : P u ↔ P (parallelPoint j i u) := by
    by_cases e : u = i
    · simpa [parallelPoint,e] using same
    simp [parallelPoint,e]
  exact (back a).trans ((h P (ht.merge_parallel c.right c.left same) small
    _ (c.parallelPoint_mem ha) _ (c.parallelPoint_mem hb)).trans (back b).symm)

/-- A complement on the deletion for the merged partition lifts to a
complement for the original partition by duplicating j at i. -/
theorem Vertex.duplicate_parallel (v : Vertex (A.erase i) k R (parallelMerge j i t) x)
    (c : Consecutive A j i) (r : Rank R) (pair : R {j,i} = R {j})
    (same : R {j,i} = R {i}) (size : k + count t A = A.card + 1) :
    Vertex A k R t (x ∘ parallelPoint j i) :=
  ⟨v.1.duplicate_parallel c r pair same,size,v.2.2.duplicate_parallel c⟩

/-- Adjacent parallel reduction of the common-complement theorem.
Assume the criterion on the circle with i deleted. Merge the two
distinguished blocks in each input, find one common complement there,
and duplicate j in that same complement for both original inputs.
The test for the first partition excludes a loop at i. -/
theorem CommonRankSuffices.of_parallel (h : Positroid A k R) (c : Consecutive A j i)
    (pair : R {j,i} = 1) (single : R {j} = 1)
    (smaller : CommonRankSuffices (A.erase i) k R) : CommonRankSuffices A k R := by
  intro t u sizeT sizeU testT testU
  have spanJ := pair.trans single.symm
  have spanI := pair.trans (testT.singleton_rank h c.right).symm
  obtain ⟨x,v,w⟩ := smaller (parallelMerge j i t) (parallelMerge j i u)
    (testT.parallel_size c.right c.left c.ne pair sizeT)
    (testU.parallel_size c.right c.left c.ne pair sizeU)
    (testT.erase_parallel h.toRank h.unit c.right c.left c.ne spanJ)
    (testU.erase_parallel h.toRank h.unit c.right c.left c.ne spanJ)
  exact ⟨x ∘ parallelPoint j i,v.duplicate_parallel c h.toRank spanJ spanI sizeT,
    w.duplicate_parallel c h.toRank spanJ spanI sizeU⟩

end SymFun.HookRibbon.Circle
