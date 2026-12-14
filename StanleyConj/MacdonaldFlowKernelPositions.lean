import StanleyConj.MacdonaldFlowKernelState

/-!
# Blocks of a word and their active positions

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. Step 2 eliminates the intermediate positions of
the forward graph one at a time, block by block. This module records
the block boundaries of a word and the number of active positions in
each block. Adding an assignment on the outgoing edges of a position
increases the active count of its own block by one exactly when its
total is positive, and leaves the other blocks unchanged.

## Notation

A word is a partition κ with rows of lengths κ₀ ≥ κ₁ ≥ ⋯ ≥ κ_{ℓ−1},
counted from zero at the bottom row in French notation. Write
κ_{<i} := (κ₀, …, κ_{i−1}) for the list of the first i row lengths
(`word`) and |κ_{<i}| := κ₀ + ⋯ + κ_{i−1} for their sum (`start`).
Block i of κ consists of the positions j with |κ_{<i}| ≤ j < |κ_{<i+1}|
(`MacdonaldFlow.block`). A position is active under an edge assignment
a if its outgoing total is positive. Write h_r(a) for the number of
active positions of block r (`used` is the set of these positions) and
L_{n,d,h} for the block weight (`MacdonaldFlow.blockWeight`). The
weight of the first i blocks is

    L_{κ_{<i}}(a) := ∏_{r<i} L_{n, κ_r, h_r(a)}   (`completed`),

and the partial weight

    Λ_{κ,i,w}(a) := L_{κ_{<i}}(a) · w(h_i(a))   (`partialWeight`)

adds a weight function w of the active count of the current block.

## Main results

* `MacdonaldFlow.Kernel.sameBlock_iff`: for a position j of block i and
  a later position k, the two lie in the same block exactly when
  k < |κ_{<i+1}|. So the type B edge from j is forbidden exactly up
  to the end of the block of j.
* `MacdonaldFlow.Kernel.completed_add` and
  `MacdonaldFlow.Kernel.used_add`: adding the outgoing edges of a
  position of block i leaves the weights of the earlier blocks unchanged
  and increases h_i by one exactly when their total is positive.

## Sources

The blocks of a word and the block weight are in the note
`bdd_kernel_flows.md`, §1, on the unpushed branch
`codex/bdd-circular-lattice` (commit `fd31fdf`). The Lean outline is
step 2 of `notes/inprogress/macdonald_flow_polytope/lean_formalization.md`,
section “From edges to shifts”.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open Classical YoungDiagram

variable {n R s : ℕ} {κ : YoungDiagram} {i j r k : ℕ}

/-- The first position |κ_{<i}| := κ₀ + ⋯ + κ_{i−1} of block i, where
κ_r is the length of row r of κ, counted from zero at the bottom row. -/
def start (κ : YoungDiagram) (i : ℕ) := ∑ j ∈ range i, κ.rowLen j

/-- The list κ_{<i} := (κ₀, …, κ_{i−1}) of the lengths of the first i rows of κ, that
is, the degrees of the first i blocks. -/
def word (κ : YoungDiagram) (i : ℕ) := (List.range i).map κ.rowLen

/-- |κ_{<i+1}| = |κ_{<i}| + κ_i. The end of a block is the start of
the next one. -/
theorem start_succ (κ : YoungDiagram) (i : ℕ) :
    start κ (i+1) = start κ i + κ.rowLen i := sum_range_succ _ _

/-- The first positions |κ_{<i}| of the blocks are weakly increasing in i. -/
theorem start_mono (κ : YoungDiagram) : Monotone (start κ) :=
  monotone_nat_of_le_succ fun i => by rw [start_succ]; omega

/-- |κ_{<ℓ(κ)}| = |κ|. The blocks of κ use exactly the first |κ|
positions. -/
theorem start_length (κ : YoungDiagram) : start κ κ.length = κ.size :=
  (size_eq_sum_rowLen κ).symm

/-- κ_{<ℓ(κ)} is the full list of row lengths of κ (`κ.rowLens`). -/
theorem word_length (κ : YoungDiagram) : word κ κ.length = κ.rowLens := rfl

/-- κ_{<i+1} is κ_{<i} followed by κ_i. -/
theorem word_succ (κ : YoungDiagram) (i : ℕ) :
    word κ (i+1) = word κ i ++ [κ.rowLen i] := by
  simp [word,List.range_succ]

/-- Position j lies in block i exactly when |κ_{<i}| ≤ j < |κ_{<i+1}|. -/
theorem mem_block : j ∈ block κ i ↔ start κ i ≤ j ∧ j < start κ (i+1) := by
  rw [start_succ]
  exact mem_Ico

/-- A position lies in at most one block. -/
theorem unique_block (ha : j ∈ block κ i) (hb : j ∈ block κ r) : i = r := by
  rw [mem_block] at ha hb
  rcases lt_trichotomy i r with h|h|h
  · have := start_mono κ (show i+1 ≤ r from h)
    omega
  · exact h
  · have := start_mono κ (show r+1 ≤ i from h)
    omega

/-- Let i < ℓ(κ), let j be a position of block i and let k > j. Then j and k
lie in the same block exactly when k < |κ_{<i+1}|. Thus the type B
edge from j is forbidden exactly up to the end of the block of j. -/
theorem sameBlock_iff (hi : i < κ.length) (ha : j ∈ block κ i) (hk : j < k) :
    sameBlock κ j k ↔ k < start κ (i+1) := by
  constructor
  · rintro ⟨r, _, hr, hb⟩
    obtain rfl := unique_block hr ha
    exact (mem_block.mp hb).2
  · exact fun h => ⟨i,mem_range.mpr hi,ha,mem_block.mpr ⟨(mem_block.mp ha).1.trans hk.le,h⟩⟩

/-- The set of positions of block i that are active under the assignment a,
that is, that have positive outgoing total. -/
def used (κ : YoungDiagram) (i : ℕ) (a : Forward n R s → ℕ) :=
  univ.filter fun j : Fin R => j.val ∈ block κ i ∧ 0 < outgoing origin a (.inl j)

/-- The product L_{κ_{<i}}(a) := ∏_{r<i} L_{n, κ_r, h_r(a)} of the block
weights of the first i blocks. Here h_r(a) is the number of active
positions of block r under a and L_{n,d,h} is the block weight. -/
def completed (κ : YoungDiagram) (i : ℕ) (a : Forward n R s → ℕ) :=
  ∏ r ∈ range i, blockWeight n (κ.rowLen r) (used κ r a).card

/-- The partial weight Λ_{κ,i,w}(a) := L_{κ_{<i}}(a) · w(h_i(a)), the
product of the block weights of the first i blocks and w(h_i(a)), where
h_i(a) is the number of active positions of block i under a. -/
def partialWeight (κ : YoungDiagram) (i : ℕ) (w : ℕ → QQt) (a : Forward n R s → ℕ) :=
  completed κ i a * w (used κ i a).card

variable {a b : Forward n R s → ℕ} {m : ℕ} {l : Fin R}

/-- If a is supported on the edges processed after the first k positions,
then every position l ≥ k has outgoing total 0. -/
theorem outgoing_initial (ha : a ∈ box (initial k) m) (hl : k ≤ l.val) :
    outgoing origin a (.inl l) = 0 :=
  outgoing_zero ha fun _ he hh => (not_lt.mpr hl) ((mem_filter.mp he).2 l hh)

/-- No position of block i is active when the block starts. If a is
supported on the edges processed after the first |κ_{<i}| positions,
the set of active positions of block i is empty. -/
theorem used_start (ha : a ∈ box (initial (start κ i)) m) :
    used κ i a = ∅ := by
  ext l
  simp only [used,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
  rintro ⟨hl,ht⟩
  exact ht.ne' (outgoing_initial ha (mem_block.mp hl).1)

/-- Adding an assignment b on the outgoing edges of position l changes only
the outgoing total at l, which increases by ∑_e b(e). -/
theorem outgoing_add_row (hb : b ∈ box (row l) m) (a : Forward n R s → ℕ) (j : Fin R) :
    outgoing origin (a+b) (.inl j) =
      outgoing origin a (.inl j) + if j = l then ∑ e, b e else 0 := by
  rw [outgoing_add, outgoing_row hb (fun e he => (mem_filter.mp he).2)]
  simp [Pi.single_apply]

/-- If position l lies in block i, adding an assignment on the outgoing
edges of l leaves the weights of the first i blocks unchanged. -/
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

/-- Let position l lie in block i, let a be supported on the edges processed
after the first l positions and let b be an assignment on the outgoing
edges of l. Then h_i(a + b) = h_i(a) + 1 if ∑_e b(e) > 0, and
h_i(a + b) = h_i(a) otherwise. -/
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
