import StanleyConj.HookRibbonToursJoin
import StanleyConj.HookRibbonToursMarks

/-!
# Rectangular chain maxima in a sorting grid

We prove the recurrence in the proof of Lemma 4 of Codex's unpublished
`bdd_circular_chains.md`, §3 at `52e4bc7`. We use zero-based indices and
half-open source and target intervals, so that a corner step appends
column `i` and row `j`. No face or rank assumptions enter the recurrence.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset

variable {p s i j : ℕ} {S C : Finset (LSite p)} {c : Bool}

/-- Chain length in columns from `s` up to but excluding `i`, and rows below `j`. -/
def height (S : Finset (LSite p)) (c : Bool) (s i j : ℕ) : ℕ :=
  chainLenFrom (S.filter fun x => x.src.val < i ∧ x.tgt.val < j) c s

/-- A chain in a rectangle, including the colour and support conditions. -/
structure Rect (S : Finset (LSite p)) (c : Bool) (s i j : ℕ) (C : Finset (LSite p)) : Prop where
  sub : C ⊆ S
  chain : IsChain c C
  lo : ∀ x ∈ C, s ≤ x.src.val
  col : ∀ x ∈ C, x.src.val < i
  row : ∀ x ∈ C, x.tgt.val < j

/-- The longest chain in a rectangle is attained. -/
theorem attain (S : Finset (LSite p)) (c : Bool) (s i j : ℕ) :
    ∃ C, Rect S c s i j C ∧ C.card = height S c s i j := by
  obtain ⟨C,h,hc,hl,he⟩ :=
    longest (S.filter fun x => x.src.val < i ∧ x.tgt.val < j) c s
  exact ⟨C,⟨h.trans (filter_subset _ _),hc,hl,fun x hx => (mem_filter.mp (h hx)).2.1,
    fun x hx => (mem_filter.mp (h hx)).2.2⟩,he⟩

/-- The length of a chain in a rectangle is bounded by its maximum. -/
theorem Rect.le (h : Rect S c s i j C) : C.card ≤ height S c s i j :=
  le_longest (fun x hx => mem_filter.mpr ⟨h.sub hx,h.col x hx,h.row x hx⟩) h.chain h.lo

/-- The number of allowed source columns bounds the length. -/
theorem height_width (S : Finset (LSite p)) (c : Bool) (s i j : ℕ) :
    height S c s i j ≤ i-s := by
  obtain ⟨C,h,e⟩ := attain S c s i j
  rw [← e, ← Nat.card_Ico]
  exact card_le_card_of_injOn (fun x => x.src.val)
    (fun x hx => mem_Ico.mpr ⟨h.lo x hx,h.col x hx⟩)
    (fun x hx y hy he => h.chain.2.1 x hx y hy (Fin.ext he))

/-- The bottom edge of the grid has no target rows. -/
theorem height_bottom (S : Finset (LSite p)) (c : Bool) (s i : ℕ) :
    height S c s i 0 = 0 := by
  obtain ⟨C,h,e⟩ := attain S c s i 0
  rw [← e, card_eq_zero]
  exact eq_empty_iff_forall_notMem.mpr (fun x hx => Nat.not_lt_zero _ (h.row x hx))

/-- At the upper right corner this maximum is the original suffix length. -/
theorem height_full (S : Finset (LSite p)) (c : Bool) (s : ℕ) :
    height S c s p p = chainLenFrom S c s := by
  unfold height
  rw [filter_true_of_mem (fun x _ => ⟨x.src.isLt,x.tgt.isLt⟩)]

/-- Enlarging the rectangle cannot decrease the maximum. -/
theorem height_mono {u v : ℕ} (hi : i ≤ u) (hj : j ≤ v) :
    height S c s i j ≤ height S c s u v := by
  obtain ⟨C,h,e⟩ := attain S c s i j
  rw [← e]
  exact Rect.le ⟨h.sub,h.chain,h.lo,fun x hx => lt_of_lt_of_le (h.col x hx) hi,
    fun x hx => lt_of_lt_of_le (h.row x hx) hj⟩

/-- Two sites of a chain are equal or strictly ordered in both indices. -/
theorem chain_order (h : IsChain c C) {x y : LSite p} (hx : x ∈ C) (hy : y ∈ C) :
    x = y ∨ (x.src.val < y.src.val ∧ x.tgt.val < y.tgt.val) ∨
      (y.src.val < x.src.val ∧ y.tgt.val < x.tgt.val) := by
  rcases lt_trichotomy x.src y.src with l | e | l
  · exact .inr (.inl ⟨l,h.2.2 x hx y hy l⟩)
  · exact .inl (h.2.1 x hx y hy e)
  · exact .inr (.inr ⟨l,h.2.2 y hy x hx l⟩)

/-- A simultaneous extension by one row and one column adds at most one
site to any chain. Removing a site on either new edge suffices. -/
theorem height_step (S : Finset (LSite p)) (c : Bool) (s i j : ℕ) :
    height S c s (i+1) (j+1) ≤ height S c s i j + 1 := by
  obtain ⟨C,h,e⟩ := attain S c s (i+1) (j+1)
  rw [← e]
  by_cases edge : ∃ x ∈ C, x.src.val = i ∨ x.tgt.val = j
  · obtain ⟨x,hx,he⟩ := edge
    have sub := erase_subset x C
    have small (y : LSite p) (hy : y ∈ C.erase x) : y.src.val < i ∧ y.tgt.val < j := by
      obtain ⟨ne,hy⟩ := mem_erase.mp hy
      have := h.col y hy
      have := h.row y hy
      have := h.col x hx
      have := h.row x hx
      rcases chain_order h.chain hy hx with e | e | e
      · exact (ne e).elim
      · omega
      · omega
    have h' : Rect S c s i j (C.erase x) :=
      ⟨sub.trans h.sub,subchain h.chain sub,fun y hy => h.lo y (sub hy),
        fun y hy => (small y hy).1,fun y hy => (small y hy).2⟩
    exact (card_erase_add_one hx).symm.trans_le (Nat.succ_le_succ h'.le)
  · have h' : Rect S c s i j C := by
      refine ⟨h.sub,h.chain,h.lo,?_,?_⟩
      · intro x hx
        have ne : x.src.val ≠ i := fun e => edge ⟨x,hx,.inl e⟩
        have := h.col x hx
        omega
      · intro x hx
        have ne : x.tgt.val ≠ j := fun e => edge ⟨x,hx,.inr e⟩
        have := h.row x hx
        omega
    exact Nat.le_succ_of_le h'.le

/-- At a site of the chosen colour inside the rectangle, the diagonal
maximum increases by exactly one. -/
theorem height_contact {x : LSite p} (hx : x ∈ S) (hc : x.col = c)
    (hi : x.src.val = i) (hj : x.tgt.val = j) (hs : s ≤ i) :
    height S c s (i+1) (j+1) = height S c s i j + 1 := by
  refine le_antisymm (height_step _ _ _ _ _) ?_
  obtain ⟨C,h,e⟩ := attain S c s i j
  have ne : x ∉ C := fun hh => (h.col x hh).ne hi
  have rec' : Rect S c s (i+1) (j+1) (insert x C) := by
    refine ⟨insert_subset hx h.sub,⟨?_,?_,?_⟩,?_,?_,?_⟩
    · rw [forall_mem_insert]
      exact ⟨hc,h.chain.1⟩
    · intro y hy0 z hz0 eq
      have ee : y.src.val = z.src.val := congrArg Fin.val eq
      rcases mem_insert.mp hy0 with rfl | hy <;> rcases mem_insert.mp hz0 with rfl | hz
      · rfl
      · have := h.col z hz
        omega
      · have := h.col y hy
        omega
      · exact h.chain.2.1 y hy z hz eq
    · intro y hy0 z hz0 lt
      have ll : y.src.val < z.src.val := lt
      rcases mem_insert.mp hy0 with rfl | hy <;> rcases mem_insert.mp hz0 with rfl | hz
      · omega
      · have := h.col z hz
        omega
      · exact Fin.lt_def.mpr (by have := h.row y hy; omega)
      · exact h.chain.2.2 y hy z hz lt
    · rw [forall_mem_insert]
      exact ⟨by omega,h.lo⟩
    · rw [forall_mem_insert]
      exact ⟨by omega,fun y hy => Nat.lt_succ_of_lt (h.col y hy)⟩
    · rw [forall_mem_insert]
      exact ⟨by omega,fun y hy => Nat.lt_succ_of_lt (h.row y hy)⟩
  rw [← e,← card_insert_of_notMem ne]
  exact rec'.le

/-- In the absence of the corner every chain misses the last row or
the last column. -/
theorem height_empty (hn : ¬ ∃ x ∈ S, x.col = c ∧ x.src.val = i ∧ x.tgt.val = j) :
    height S c s (i+1) (j+1) =
      max (height S c s i (j+1)) (height S c s (i+1) j) := by
  refine le_antisymm ?_ (max_le (height_mono (by omega) le_rfl) (height_mono le_rfl (by omega)))
  obtain ⟨C,h,e⟩ := attain S c s (i+1) (j+1)
  rw [← e]
  by_cases last : ∃ x ∈ C, x.src.val = i
  · obtain ⟨x,hx,hi⟩ := last
    have no : x.tgt.val ≠ j := fun hj => hn ⟨x,h.sub hx,h.chain.1 x hx,hi,hj⟩
    apply le_max_of_le_right
    refine Rect.le ⟨h.sub,h.chain,h.lo,h.col,?_⟩
    intro y hy
    have := h.row x hx
    have := h.col y hy
    rcases chain_order h.chain hy hx with rfl | l | l <;> omega
  · apply le_max_of_le_left
    refine Rect.le ⟨h.sub,h.chain,h.lo,?_,h.row⟩
    intro x hx
    have ne : x.src.val ≠ i := fun e => last ⟨x,hx,e⟩
    have := h.col x hx
    omega

end SymFun.HookRibbon.Circular.Tours
