import StanleyConj.HookRibbonLargeLinkReduction

/-!
# Two omissions on two triangles

In §6 of GPT Astra 6.3, *Integral mixed differences for every hook by
a shelling of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`
(unpublished), a completion has to repair both components. We need
this also for patterns that are only known to pass necessary tests.
Four names must move, and the one-omission bound rules out a switch
between triangles.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv Boundary

variable {p a : ℕ} {s : Bool} {T : Finset (Site p)}
  {C D : Finset ℕ} {u : Letter} {q : Pattern} {i : ℕ}

/-- A letter leaves every other name fixed. -/
theorem Letter.away (n : i ∉ u.pair) : u.flip i = i := by
  simp only [pair,mem_insert,mem_singleton,not_or] at n
  exact swap_apply_of_ne_of_ne n.1 n.2

/-- At the join, every other name is still fixed. -/
theorem Letter.away_cut (n : i ∉ u.pair) : u.cut i = i := by
  unfold cut
  split
  · exact Letter.away n
  · rfl

/-- A legal pattern must use at least two names of each triangle.
Otherwise two of the unchanged chords still interleave. -/
theorem ComponentTriangle.covered (L : ComponentTriangle (chordGraph T s a) (active T s a) C)
    (h : q.Legal (active T s a) (Xcoord p) (yEnd T s)) :
    2 ≤ (C ∩ (q.first.pair ∪ q.second.pair)).card := by
  by_contra! small
  let P := q.first.pair ∪ q.second.pair
  have two : 1 < (C \ P).card := by
    have eq := card_sdiff_add_card_inter C P
    have := L.size
    unfold P at *
    omega
  have fixed {x : ℕ} (hx : x ∈ C \ P) : q.act x = x := by
    have n := (mem_sdiff.mp hx).2
    rw [Pattern.act,Letter.away (fun m => n (mem_union_left _ m)),
      Letter.away (fun m => n (mem_union_right _ m))]
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp two
  have mi := (mem_sdiff.mp hi).1
  have mj := (mem_sdiff.mp hj).1
  have e := (L.edge _ mi _ (L.sub mj)).mpr ⟨mj,ne⟩
  have pl := h.planar i (L.sub mi) j (L.sub mj) ne
  rw [fixed hi,fixed hj] at pl
  exact e.2.2.2.1 pl

/-- Each letter of a legal pair compares two distinct inputs. -/
theorem Letter.Allowed.two {V : Finset ℕ} {X Y : ℕ → ℕ} (h : u.Allowed V X Y) :
    u.pair.card = 2 := by simp [pair,h.ne]

/-- On two triangles all four names in a completing pattern
are different. -/
theorem Pattern.Legal.separated
    (h : q.Legal (active T s a) (Xcoord p) (yEnd T s))
    (L : ComponentTriangle (chordGraph T s a) (active T s a) C)
    (R : ComponentTriangle (chordGraph T s a) (active T s a) D)
    (dis : Disjoint C D) : Disjoint q.first.pair q.second.pair := by
  let P := q.first.pair ∪ q.second.pair
  have e := card_union_of_disjoint (dis.mono (inter_subset_left (s₂ := P))
    (inter_subset_left (s₂ := P)))
  have le : (C ∩ P ∪ D ∩ P).card ≤ P.card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  rw [e] at le
  have l := L.covered h
  have r := R.covered h
  have upper := card_union_le q.first.pair q.second.pair
  have := h.left.two
  have := h.right.two
  apply card_union_eq_card_add_card.mp
  unfold P at le
  omega

/-- If a letter does not lie in a given triangle, at least two of
that triangle's chords are unchanged. Every such chord remains
nonisolated, so belongs to any cover of the new active set. -/
theorem ComponentTriangle.untouched
    (L : ComponentTriangle (chordGraph T s a) (active T s a) C)
    (hu : u.Allowed (active T s a) (Xcoord p) (yEnd T s))
    (out : ¬ u.pair ⊆ C)
    {S : Finset ℕ} (cover : ∀ i ∈ active T s a, ∀ j ∈ active T s a, i ≠ j →
      ¬ uncrossed (Xcoord p i) (yEnd T s (u.flip i)) (Xcoord p j) (yEnd T s (u.flip j)) → i ∈ S) :
    2 ≤ (C ∩ S).card := by
  have lt : (C ∩ u.pair).card < 2 := by
    rw [← hu.two]
    exact card_lt_card ⟨inter_subset_right,fun h => out (h.trans inter_subset_left)⟩
  have two : 1 < (C \ u.pair).card := by
    have := card_sdiff_add_card_inter C u.pair
    have := L.size
    omega
  refine two.trans_le (card_le_card ?_)
  intro i hi
  obtain ⟨j,hj,ne⟩ := exists_mem_ne two i
  obtain ⟨mi,ni⟩ := mem_sdiff.mp hi
  obtain ⟨mj,nj⟩ := mem_sdiff.mp hj
  refine mem_inter.mpr ⟨mi,cover _ (L.sub mi) _ (L.sub mj) ne.symm ?_⟩
  rw [Letter.away ni,Letter.away nj]
  exact ((L.edge _ mi _ (L.sub mj)).mpr ⟨mj,ne.symm⟩).2.2.2.1

/-- A letter satisfying the one-omission bound must be internal to
one of the two triangles. -/
theorem Letter.Few.internal (h : u.Few (active T s a) (Xcoord p) (yEnd T s))
    (hu : u.Allowed (active T s a) (Xcoord p) (yEnd T s))
    (L : ComponentTriangle (chordGraph T s a) (active T s a) C)
    (R : ComponentTriangle (chordGraph T s a) (active T s a) D)
    (dis : Disjoint C D) : u.pair ⊆ C ∨ u.pair ⊆ D := by
  obtain ⟨S,hs,cover⟩ := h
  by_contra! hh
  have l := L.untouched hu hh.1 cover
  have r := R.untouched hu hh.2 cover
  have le : (C ∩ S ∪ D ∩ S).card ≤ S.card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left)] at le
  omega

/-- **One internal switch on each triangle.** This conclusion uses
only the necessary endpoint tests, independent of the exterior. -/
theorem Pattern.Legal.triangles (h : q.Legal (active T s a) (Xcoord p) (yEnd T s))
    (L : ComponentTriangle (chordGraph T s a) (active T s a) C)
    (R : ComponentTriangle (chordGraph T s a) (active T s a) D)
    (dis : Disjoint C D) :
    q.first.pair ⊆ C ∧ q.second.pair ⊆ D ∨ q.first.pair ⊆ D ∧ q.second.pair ⊆ C := by
  have sep := h.separated L R dis
  obtain ⟨f,g⟩ := h.disjoint sep
  have size : (q.first.pair ∪ q.second.pair).card = 4 := by
    rw [card_union_of_disjoint sep,h.left.two,h.right.two]
  rcases f.internal h.left L R dis with l|l <;> rcases g.internal h.right L R dis with r|r
  · have := card_le_card (union_subset l r)
    rw [L.size,size] at this
    omega
  · exact .inl ⟨l,r⟩
  · exact .inr ⟨l,r⟩
  · have := card_le_card (union_subset l r)
    rw [R.size,size] at this
    omega

end SymFun.HookRibbon.Circular.Tours.LargeLink
