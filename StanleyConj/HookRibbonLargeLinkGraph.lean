import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card

/-!
# The size of the active crossing graph

GPT Astra 6.3, *Integral mixed differences for every hook by a shelling of the
circular complex*, `mixed_hook_tours.md` at `6a9e64d`, §6, Theorem 7,
"The crossing graph when the label varies", and *A Boolean interval partition
of the residual circular complex*, `residual_tour.md` at `8709e14`, §5
(unpublished). The vertices here are nonisolated **arcs**, not link sites.

Two different change edges bound the number of arcs. Positive even degree
enters only through the existence of two distinct neighbours at each vertex.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {V s t C D : Finset α}

/-- Each active arc meets at least two others in the active set. -/
def TwoNeighbours (G : SimpleGraph α) (V : Finset α) : Prop :=
  ∀ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, y ≠ z ∧ G.Adj x y ∧ G.Adj x z

/-- The change edge `s` leaves a single edge or triangle `C` and possibly
isolated vertices after its endpoints are deleted from `V`. -/
structure Change (G : SimpleGraph α) (V s C : Finset α) : Prop where
  edge : s ⊆ V
  two : s.card = 2
  adjacent : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y
  rest : C ⊆ V \ s
  lower : 2 ≤ C.card
  upper : C.card ≤ 3
  clique : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y
  covers : ∀ x ∈ V \ s, ∀ y ∈ V \ s, G.Adj x y → x ∈ C

/-- A vertex isolated by the deletion has exactly the two deleted neighbours. -/
theorem Change.neighbours (hs : Change G V s C) (h : TwoNeighbours G V)
    {p : α} (hp : p ∈ V \ (s ∪ C)) : ∀ x ∈ V, G.Adj p x ↔ x ∈ s := by
  simp only [mem_sdiff, mem_union, not_or] at hp
  have onlyS (x) (hx : x ∈ V) (ha : G.Adj p x) : x ∈ s := by
    by_contra hn
    exact hp.2.2 (hs.covers p (mem_sdiff.mpr ⟨hp.1, hp.2.1⟩) x
      (mem_sdiff.mpr ⟨hx, hn⟩) ha)
  obtain ⟨y, hy, z, hz, hn, a, b⟩ := h p hp.1
  have e : ({y,z} : Finset α) = s :=
    eq_of_subset_of_card_le (by
      intro x hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact onlyS x hy a
      · exact onlyS x hz b)
      (by simp [hs.two, hn])
  intro x hx
  refine ⟨onlyS x hx, ?_⟩
  rw [← e, mem_insert, mem_singleton]
  rintro (rfl | rfl) <;> assumption

/-- A second change edge cannot contain a newly isolated vertex `p` if there
is another such vertex `q`. It would leave the first clique intact together
with a neighbour of `q`, but `q` has no neighbour in that clique. -/
private theorem Change.avoids (hs : Change G V s C) (ht : Change G V t D)
    (h : TwoNeighbours G V) {p q : α} (hp : p ∈ V \ (s ∪ C))
    (hq : q ∈ V \ (s ∪ C)) (hn : p ≠ q) (hx : (s \ t).Nonempty) : p ∉ t := by
  intro hpt
  have other (y) (hy : y ∈ t) (ne : p ≠ y) : y ∈ s :=
    (hs.neighbours h hp y (ht.edge hy)).mp (ht.adjacent p hpt y hy ne)
  have sub : C ⊆ V \ t := by
    intro y hy
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp (hs.rest hy)).1, fun hyt => ?_⟩
    exact (mem_sdiff.mp (hs.rest hy)).2 (other y hyt (by
      rintro rfl
      exact (mem_sdiff.mp hp).2 (mem_union_right _ hy)))
  obtain ⟨x, hxt⟩ := hx
  obtain ⟨hxs, hxt⟩ := mem_sdiff.mp hxt
  have qns := fun hqs : q ∈ s => (mem_sdiff.mp hq).2 (mem_union_left _ hqs)
  have qd := ht.covers q (mem_sdiff.mpr ⟨(mem_sdiff.mp hq).1,
    fun hqt => qns (other q hqt hn)⟩) x (mem_sdiff.mpr ⟨hs.edge hxs, hxt⟩)
    ((hs.neighbours h hq x (hs.edge hxs)).mpr hxs)
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hs.lower
  have ud := ht.covers u (sub hu) v (sub hv) (hs.clique u hu v hv huv)
  have ne : q ≠ u := by
    rintro rfl
    exact (mem_sdiff.mp hq).2 (mem_union_right _ hu)
  obtain ⟨huv', hus⟩ := mem_sdiff.mp (hs.rest hu)
  exact hus ((hs.neighbours h hq u huv').mp (ht.clique q qd u ud ne))

/-- At most one active vertex becomes isolated on deleting a change edge
when another change edge exists. Two such vertices would have to be
adjacent in the second clique. -/
theorem Change.isolates_le_one (hs : Change G V s C) (ht : Change G V t D)
    (h : TwoNeighbours G V) (ne : s ≠ t) : (V \ (s ∪ C)).card ≤ 1 := by
  by_contra! gt
  obtain ⟨p, hp, q, hq, hn⟩ := one_lt_card.mp gt
  have diff : (s \ t).Nonempty := sdiff_nonempty.mpr fun sub =>
    ne (eq_of_subset_of_card_le sub (by rw [ht.two, hs.two]))
  obtain ⟨x, hx⟩ := id diff
  obtain ⟨hxs, hxt⟩ := mem_sdiff.mp hx
  have memD (r) (hr : r ∈ V \ (s ∪ C)) (hrt : r ∉ t) : r ∈ D :=
    ht.covers r (mem_sdiff.mpr ⟨(mem_sdiff.mp hr).1, hrt⟩) x
      (mem_sdiff.mpr ⟨hs.edge hxs, hxt⟩) ((hs.neighbours h hr x (hs.edge hxs)).mpr hxs)
  have pd := memD p hp (hs.avoids ht h hp hq hn diff)
  have qd := memD q hq (hs.avoids ht h hq hp hn.symm diff)
  exact (mem_sdiff.mp hq).2 (mem_union_left _
    ((hs.neighbours h hp q (mem_sdiff.mp hq).1).mp (ht.clique p pd q qd hn)))

/-- Two distinct changes in the varying-label case leave four to six active
arcs, independently of the sizes of the two grids. -/
theorem active_card (h : TwoNeighbours G V) (hs : Change G V s C)
    (ht : Change G V t D) (ne : s ≠ t) : 4 ≤ V.card ∧ V.card ≤ 6 := by
  have sub : s ∪ C ⊆ V := union_subset hs.edge (hs.rest.trans sdiff_subset)
  have dis : Disjoint s C := disjoint_left.mpr fun _ hs' hc =>
    (mem_sdiff.mp (hs.rest hc)).2 hs'
  have le := hs.isolates_le_one ht h ne
  have ge := card_le_card sub
  rw [card_sdiff_of_subset sub, card_union_of_disjoint dis, hs.two] at le
  rw [card_union_of_disjoint dis, hs.two] at ge
  have := hs.lower
  have := hs.upper
  omega

end SymFun.HookRibbon.Circular.Tours.LargeLink
