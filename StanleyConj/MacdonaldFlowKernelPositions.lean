import StanleyConj.MacdonaldFlowKernelState

/-!
# Block boundaries and active counts

The positions of a word form consecutive blocks, one per row of κ.
All outgoing edges in a row of the graph share the same source.
Consequently adding that row increases the active count of precisely
its own block by one if the total assigned to it is positive.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open Classical YoungDiagram

variable {n R s : ℕ} {κ : YoungDiagram} {i j r k : ℕ}

/-- First position of row i of the word. -/
def start (κ : YoungDiagram) (i : ℕ) := ∑ j ∈ range i, κ.rowLen j

/-- The word of completed blocks. -/
def word (κ : YoungDiagram) (i : ℕ) := (List.range i).map κ.rowLen

/-- The end of a block is the start of the next one. -/
theorem start_succ (κ : YoungDiagram) (i : ℕ) :
    start κ (i+1) = start κ i + κ.rowLen i := sum_range_succ _ _

/-- The endpoints of successive blocks are weakly increasing. -/
theorem start_mono (κ : YoungDiagram) : Monotone (start κ) :=
  monotone_nat_of_le_succ fun i => by rw [start_succ]; omega

/-- The last endpoint is the number of vertices used by the word. -/
theorem start_length (κ : YoungDiagram) : start κ κ.length = κ.size :=
  (size_eq_sum_rowLen κ).symm

/-- The last completed word is the full list of row lengths. -/
theorem word_length (κ : YoungDiagram) : word κ κ.length = κ.rowLens := rfl

/-- The next row appends one letter. -/
theorem word_succ (κ : YoungDiagram) (i : ℕ) :
    word κ (i+1) = word κ i ++ [κ.rowLen i] := by
  simp [word,List.range_succ]

/-- Membership in a block amounts to lying between consecutive starts. -/
theorem mem_block : j ∈ block κ i ↔ start κ i ≤ j ∧ j < start κ (i+1) := by
  rw [start_succ]
  exact mem_Ico

/-- Each used position lies in just one block. -/
theorem unique_block (ha : j ∈ block κ i) (hb : j ∈ block κ r) : i = r := by
  rw [mem_block] at ha hb
  rcases lt_trichotomy i r with h|h|h
  · have := start_mono κ (show i+1 ≤ r from h)
    omega
  · exact h
  · have := start_mono κ (show r+1 ≤ i from h)
    omega

/-- The type B factor is absent exactly up to the end of the
current block. -/
theorem sameBlock_iff (hi : i < κ.length) (ha : j ∈ block κ i) (hk : j < k) :
    sameBlock κ j k ↔ k < start κ (i+1) := by
  constructor
  · rintro ⟨r, _, hr, hb⟩
    obtain rfl := unique_block hr ha
    exact (mem_block.mp hb).2
  · exact fun h => ⟨i,mem_range.mpr hi,ha,mem_block.mpr ⟨(mem_block.mp ha).1.trans hk.le,h⟩⟩

/-- Active positions of a block for natural assignments. -/
def used (κ : YoungDiagram) (i : ℕ) (a : Forward n R s → ℕ) :=
  univ.filter fun j : Fin R => j.val ∈ block κ i ∧ 0 < outgoing origin a (.inl j)

/-- Product of weights of all completed blocks. -/
def completed (κ : YoungDiagram) (i : ℕ) (a : Forward n R s → ℕ) :=
  ∏ r ∈ range i, blockWeight n (κ.rowLen r) (used κ r a).card

/-- Multiply the completed product by a variable weight on the
number of positions already used in the current block. -/
def partialWeight (κ : YoungDiagram) (i : ℕ) (w : ℕ → QQt) (a : Forward n R s → ℕ) :=
  completed κ i a * w (used κ i a).card

variable {a b : Forward n R s → ℕ} {m : ℕ} {l : Fin R}

/-- A position at or after the current cut has zero outflow. -/
theorem outgoing_initial (ha : a ∈ box (initial k) m) (hl : k ≤ l.val) :
    outgoing origin a (.inl l) = 0 :=
  outgoing_zero ha fun _ he hh => (not_lt.mpr hl) ((mem_filter.mp he).2 l hh)

/-- No position has yet been used when the current block starts. -/
theorem used_start (ha : a ∈ box (initial (start κ i)) m) :
    used κ i a = ∅ := by
  ext l
  simp only [used,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
  rintro ⟨hl,ht⟩
  exact ht.ne' (outgoing_initial ha (mem_block.mp hl).1)

/-- A new row changes only the outflow at its own position. -/
theorem outgoing_add_row (hb : b ∈ box (row l) m) (a : Forward n R s → ℕ) (j : Fin R) :
    outgoing origin (a+b) (.inl j) =
      outgoing origin a (.inl j) + if j = l then ∑ e, b e else 0 := by
  rw [outgoing_add, outgoing_row hb (fun e he => (mem_filter.mp he).2)]
  simp [Pi.single_apply]

/-- All earlier block factors are unchanged by adding a row in block i. -/
theorem completed_add (hl : l.val ∈ block κ i) (hb : b ∈ box (row l) m)
    (a : Forward n R s → ℕ) : completed κ i (a+b) = completed κ i a := by
  unfold completed
  refine prod_congr rfl fun r hr => ?_
  have he : used κ r (a+b) = used κ r a := by
    ext j
    by_cases hj : j.val ∈ block κ r
    · have hn : j ≠ l := fun h => (mem_range.mp hr).ne (unique_block hj (by rwa [h]))
      simp [used,outgoing_add_row hb,hn]
    · simp [used,hj]
  rw [he]

/-- A new assignment of positive throughput counts exactly once. -/
theorem used_add (hl : l.val ∈ block κ i) (ha : a ∈ box (initial l.val) m)
    (hb : b ∈ box (row l) m) :
    (used κ i (a+b)).card =
      (used κ i a).card + if (∑ e, b e) = 0 then 0 else 1 := by
  have hz := outgoing_initial ha (l := l) le_rfl
  have hn : l ∉ used κ i a := by simp [used,hz]
  by_cases hh : (∑ e, b e) = 0
  · have he : used κ i (a+b) = used κ i a := by ext; simp [used,outgoing_add_row hb,hh]
    rw [he,ite_eq_left hh,add_zero]
  · have he : used κ i (a+b) = insert l (used κ i a) := by
      ext j
      by_cases hj : j = l
      · subst j
        refine iff_of_true (mem_filter.mpr ⟨mem_univ _,hl,?_⟩) (mem_insert_self _ _)
        rw [outgoing_add_row hb,hz,ite_eq_left rfl,zero_add]
        exact Nat.pos_of_ne_zero hh
      · simp [used,outgoing_add_row hb,hj]
    rw [he,ite_eq_right hh,card_insert_of_notMem hn]
end MacdonaldFlow.Kernel
