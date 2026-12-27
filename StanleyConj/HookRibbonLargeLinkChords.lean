import StanleyConj.HookRibbonLargeLinkGraph
import StanleyConj.HookRibbonLargeLinkShortest

/-!
# The crossing graph on the actual grid inputs

We use the extended line from GPT Astra 6.3, *Integral mixed differences
for every hook by a shelling of the circular complex*, unpublished
`mixed_hook_tours.md` at `6a9e64d`, §6, "The crossing graph when the
label varies". Input numbers in the joined grid index the arcs, so
restoring a crossing preserves all arcs outside two specified inputs.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

variable {p a i j : ℕ} {s : Bool} {R : Finset (Site p)} {x y : Site p}

/-- The two original names compared at a site. -/
def pairAt (R : Finset (Site p)) (x : Site p) : Finset ℕ :=
  {entry R x false, entry R x true}

/-- Both names occur and they are distinct. -/
theorem card_pairAt (R : Finset (Site p)) (x : Site p) : (pairAt R x).card = 2 := by
  simp [pairAt,entries_ne]

/-- Equality of the unordered pairs implies equality of the two
transpositions on original names. -/
theorem changeAt_eq (e : pairAt R x = pairAt R y) : changeAt R x = changeAt R y := by
  have h : entry R x false ∈ pairAt R y ∧ entry R x true ∈ pairAt R y := by
    rw [← e]; simp [pairAt]
  simp only [pairAt, mem_insert, mem_singleton] at h
  unfold changeAt
  rcases h with ⟨h|h,k|k⟩ <;> rw [h,k]
  · exact (entries_ne R x (h.trans k.symm)).elim
  · exact swap_comm _ _
  · exact (entries_ne R x (h.trans k.symm)).elim

/-- The interleaving graph has one vertex for each extended input.
All other natural numbers are isolated. We record both directions
so the definition does not depend on any proof of endpoint order. -/
def chordGraph (R : Finset (Site p)) (s : Bool) (a : ℕ) : SimpleGraph ℕ where
  Adj i j := onLine p a i ∧ onLine p a j ∧ i ≠ j ∧ Interleaves R s i j ∧ Interleaves R s j i
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.2,h.2.2.2.1⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

open scoped Classical in
/-- The finite set of nonisolated input names. -/
def active (R : Finset (Site p)) (s : Bool) (a : ℕ) :=
  (extendedInputs p a).filter fun i => ∃ j, (chordGraph R s a).Adj i j

/-- A name is active precisely when its chord meets some other chord. -/
theorem mem_active : i ∈ active R s a ↔ ∃ j, (chordGraph R s a).Adj i j := by
  classical
  rw [active,mem_filter]
  exact and_iff_right_of_imp fun ⟨_,e⟩ => mem_extendedInputs.mpr e.1

/-- The extended outputs have distinct positions whenever the fixed
paths and endpoint orders are correct. -/
theorem distinct_y (ord : OrderedEnds p a (pos R s))
    (li : onLine p a i) (lj : onLine p a j) (ne : i ≠ j) :
    Ycoord p (pos R s (length p) i) ≠ Ycoord p (pos R s (length p) j) := by
  intro eq
  unfold Ycoord at eq
  apply ne
  apply (y_index ord).2.1 (mem_extendedInputs.mpr li) (mem_extendedInputs.mpr lj)
  dsimp
  omega

/-- With correct endpoints the geometric interleaving test gives
an undirected edge of the grid graph. -/
theorem chord_edge (ord : OrderedEnds p a (pos R s))
    (li : onLine p a i) (lj : onLine p a j) (e : Interleaves R s i j) :
    (chordGraph R s a).Adj i j := by
  have ne : i ≠ j := by
    rintro rfl
    exact e (by simp [uncrossed,insideArc])
  refine ⟨li,lj,ne,e,fun h => e ?_⟩
  exact uncrossed_symm (x_ne lj li ne.symm) xy_ne xy_ne.symm (distinct_y ord lj li ne.symm) h

/-- From every edge we get a different edge at the first endpoint.
This is the alternating-colour parity argument of §6. -/
theorem other_chord (ord : OrderedEnds p a (pos R s)) (e : (chordGraph R s a).Adj i j) :
    ∃ k, k ≠ j ∧ (chordGraph R s a).Adj i k := by
  obtain ⟨k,lk,_,ne,c⟩ := second_neighbour ord e.1 e.2.1 e.2.2.2.1
  exact ⟨k,ne,chord_edge ord e.1 lk c⟩

/-- The actual graph satisfies the neighbour hypothesis for the
four-to-six bound. -/
theorem active_neighbours (ord : OrderedEnds p a (pos R s)) :
    TwoNeighbours (chordGraph R s a) (active R s a) := by
  intro i hi
  obtain ⟨j,e⟩ := mem_active.mp hi
  obtain ⟨k,ne,c⟩ := other_chord ord e
  exact ⟨j,mem_active.mpr ⟨_,e.symm⟩,k,mem_active.mpr ⟨_,c.symm⟩,ne.symm,e,c⟩

/-- A single omission does not change the adjacency of two arcs
outside the compared pair. -/
theorem away (hx : x ∉ R) (hs : side x = s) (ni : i ∉ pairAt R x) (nj : j ∉ pairAt R x) :
    (chordGraph (insert x R) s a).Adj i j ↔ (chordGraph R s a).Adj i j := by
  simp only [pairAt,mem_insert,mem_singleton,not_or] at ni nj
  have h {k : ℕ} := pos_other (k := k) (i := entry R x false) (j := entry R x true)
    (mem_insert_self _ _) (erase_insert hx) hs rfl rfl
  simp only [chordGraph,Interleaves,h ni.1 ni.2,h nj.1 nj.2]

/-- Each edge of the interleaving graph must touch the transposition
of any single omission giving a planar support. -/
theorem touches {b : ℕ} (hf : lineSupport (insert x R) s ∈ supports p a b)
    (hx : x ∉ R) (hs : side x = s) (e : (chordGraph R s a).Adj i j) :
    i ∈ pairAt R x ∨ j ∈ pairAt R x := by
  by_contra! bad
  have r := (away hx hs bad.1 bad.2).mpr e
  have nc := extended_uncrossed hf e.1 e.2.1 e.2.2.1
  apply r.2.2.2.1
  rw [pos_support]
  exact nc

end SymFun.HookRibbon.Circular.Tours.LargeLink
