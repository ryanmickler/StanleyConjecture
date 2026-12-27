import StanleyConj.HookRibbonLargeLinkGap

/-!
# The alternating order of the active positions

In §6, "Restricting to the interacting arcs", of GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the
circular complex*, `mixed_hook_tours.md` at `6a9e64d` (unpublished),
the positions on a connected component alternate. Count the open
interval between any active X and any active Y. The full line gives
equal counts, and every deleted chord contributes equally to them.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Classical

variable {p a i j : ℕ} {s : Bool} {T : Finset (Site p)}

/-- An open interval from an active X to an active Y contains
either both endpoints of an inactive chord or neither. -/
theorem inactive_pair (ord : OrderedEnds p a (pos T s))
    (conn : OneComponent (chordGraph T s a) (active T s a))
    (hi : i ∈ active T s a) (hj : j ∈ active T s a)
    {l : ℕ} (hl : l ∈ extendedInputs p a \ active T s a) :
    uncrossed (Xcoord p i) (yEnd T s j) (Xcoord p l) (yEnd T s l) := by
  have e := mem_sdiff.mp hl
  have line := mem_extendedInputs.mp e.1
  have ni : l ≠ i := fun h => e.2 (h.symm ▸ hi)
  have nj : l ≠ j := fun h => e.2 (h.symm ▸ hj)
  exact (uncrossed_symm xy_ne.symm (distinct_y ord line (active_line hj) nj)
    (x_ne line (active_line hi) ni) xy_ne
    (uncrossed_of_diff (active_gap ord conn hl hj hi).symm)).symm

/-- There are equally many positions of each colour strictly
between any X and any Y of a connected active set. -/
theorem active_interval (ord : OrderedEnds p a (pos T s))
    (conn : OneComponent (chordGraph T s a) (active T s a))
    (hi : i ∈ active T s a) (hj : j ∈ active T s a) :
    let inside := insideArc (Xcoord p i) (yEnd T s j)
    ((active T s a).filter fun k => inside (Xcoord p k)).card =
      ((active T s a).filter fun k => inside (yEnd T s k)).card := by
  let V := active T s a
  let W := extendedInputs p a
  let inside := insideArc (Xcoord p i) (yEnd T s j)
  have sub : V ⊆ W := fun _ m => mem_extendedInputs.mpr (active_line m)
  have full : (W.filter fun k => inside (Xcoord p k)).card =
      (W.filter fun k => inside (yEnd T s k)).card := by
    have hx := x_index p a
    have hy := y_index ord
    exact (card_filter_bij hx (fun z => inside (2*z))).trans
      ((interval_balance (hx.1 (sub hi)) (hy.1 (sub hj))).trans
        (card_filter_bij hy (fun z => inside (2*z+1))).symm)
  have rem : (W \ V).filter (fun k => inside (Xcoord p k)) =
      (W \ V).filter (fun k => inside (yEnd T s k)) := by
    ext l
    simp only [mem_filter]
    exact and_congr_right fun m => inactive_pair ord conn hi hj m
  have split (f : ℕ → ℕ) : (W.filter fun k => inside (f k)).card =
      (V.filter fun k => inside (f k)).card + ((W \ V).filter fun k => inside (f k)).card := by
    have dis : Disjoint V (W \ V) := disjoint_left.mpr fun _ m n => (mem_sdiff.mp n).2 m
    rw [← card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _)),
      ← filter_union,union_sdiff_of_subset sub]
  rw [split,split (yEnd T s),rem] at full
  exact Nat.add_right_cancel full

variable {V : Finset ℕ} {X Y : ℕ → ℕ} {x y : ℕ}

/-- The number of endpoints of one colour strictly below a position. -/
def below (V : Finset ℕ) (X : ℕ → ℕ) (x : ℕ) := (V.filter fun i => X i < x).card

/-- Name of an input or output in the compressed linear ordering of
its own colour. -/
def number (V : Finset ℕ) (X : ℕ → ℕ) (i : ℕ) := below V X (X i)

/-- A rank on a set of distinct positions increases strictly with the
position. Only the source must belong to the set. -/
theorem below_lt (hi : i ∈ V) (lt : X i < x) : number V X i < below V X x := by
  apply card_lt_card
  refine ⟨fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans lt⟩,?_⟩
  exact fun sub => lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨hi,lt⟩))).2

/-- Comparison with a position of either colour is detected by the
rank and the count strictly below that position. -/
theorem number_lt (hi : i ∈ V) : number V X i < below V X x ↔ X i < x := by
  refine ⟨fun h => ?_,below_lt hi⟩
  by_contra! le
  exact h.not_ge (card_le_card fun _ m => mem_filter.mpr
    ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.trans_le le⟩)

/-- The ranks of either colour enumerate the consecutive indices. -/
theorem number_bij (inj : Set.InjOn X ↑V) : Set.BijOn (number V X) ↑V ↑(range V.card) := by
  have maps : Set.MapsTo (number V X) ↑V ↑(range V.card) := by
    intro i hi
    apply mem_range.mpr
    exact card_lt_card ⟨filter_subset _ _,fun sub => lt_irrefl _ (mem_filter.mp (sub hi)).2⟩
  have one : Set.InjOn (number V X) ↑V := by
    intro i hi j hj eq
    rcases lt_trichotomy (X i) (X j) with h|h|h
    · exact ((below_lt hi h).ne eq).elim
    · exact inj hi hj h
    · exact ((below_lt hj h).ne eq.symm).elim
  exact ⟨maps,one,surjOn_of_injOn_of_card_le _ maps one (by simp)⟩

/-- Counting from an endpoint of the same colour includes that
endpoint exactly once. -/
theorem below_from (inj : Set.InjOn X ↑V) (hi : i ∈ V) (lt : X i < y) :
    below V X y = number V X i + (V.filter fun k => insideArc (X i) y (X k)).card + 1 := by
  let L := V.filter fun k => X k < X i
  let R := V.filter fun k => insideArc (X i) y (X k)
  have dis : Disjoint L R := by
    simp only [L,R,disjoint_left,mem_filter]
    simp only [insideArc]
    intros
    omega
  have ni : i ∉ L ∪ R := by simp only [L,R,mem_union,mem_filter]; simp [insideArc]
  have e : (V.filter fun k => X k < y) = insert i (L ∪ R) := by
    ext k
    simp only [mem_filter,mem_insert,mem_union,L,R]
    simp only [insideArc]
    by_cases eq : k = i
    · subst k; simp [hi,lt]
    have ne (m : k ∈ V) : X k ≠ X i := fun h => eq (inj m hi h)
    by_cases m : k ∈ V
    · have := ne m
      simp only [m,eq,false_or,true_and]
      omega
    · simp [m,eq]
  rw [below,e,card_insert_of_notMem ni,card_union_of_disjoint dis]
  rfl

/-- Counting from a position of the opposite colour requires only
the endpoints in the open interval. -/
theorem below_other (ne : ∀ k ∈ V, X k ≠ x) (lt : x < y) :
    below V X y = below V X x + (V.filter fun k => insideArc x y (X k)).card := by
  unfold below
  rw [← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_union,mem_filter]
    simp only [insideArc]
    by_cases m : i ∈ V
    · have := ne i m
      simp only [m,true_and]
      omega
    · simp [m]
  · simp only [disjoint_left,mem_filter]
    simp only [insideArc]
    intros
    omega

end SymFun.HookRibbon.Circular.Tours.LargeLink
