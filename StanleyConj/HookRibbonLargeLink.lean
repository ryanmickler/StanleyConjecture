import StanleyConj.HookRibbonLargeLinkReversal
import StanleyConj.HookRibbonLargeLinkMoves
import StanleyConj.HookRibbonLargeLinkUnique

/-!
# Reducing the large interior link test to the word and disk data

GPT Astra 6.3, *Integral mixed differences for every hook by a shelling
of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`, Theorem 7, §6,
and *A Boolean interval partition of the residual circular complex*,
`residual_tour.md` at `8709e14`, §§3–5 (unpublished).

The abstract reduction is uniform in the machine. For both grids
`OneLinePresentations` suffices because the split case of `Presentations`
is proved in `HookRibbonLargeLinkReversal`.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours

open Finset

namespace LargeLink

variable {E Z : Type*} [DecidableEq E] {X : Finset (Finset E)} {M : Machine E Z}
  {T F G : Finset E} {d : ℕ}

/-- The signs of the two extra contacts, with a positive sign first
when there is just one. The order may be changed using `Moves.reverse`. -/
def signs (M : Machine E Z) (T F : Finset E) : Signs := by
  classical
  exact if M.PositiveOver T F then (true,true)
    else if ∃ x ∈ F \ T, ¬ M.Negative F x then (true,false)
    else (false,false)

/-- The table of signs of all completions above `T`. -/
def linkTable (M : Machine E Z) (X : Finset (Finset E)) (T : Finset E) : Table :=
  (X.filter (T ⊆ ·)).val.map (signs M T)

/-- A bound on the number of double positives gives uniqueness for
the original machine. -/
theorem eq_of_count (hc : (linkTable M X T).count (true,true) ≤ 1)
    (hf : F ∈ X) (hg : G ∈ X) (pf : M.PositiveOver T F) (pg : M.PositiveOver T G) :
    F = G := by
  exact (table_iff _ _).mp hc F (mem_filter.mpr ⟨hf,pf.1⟩) G
    (mem_filter.mpr ⟨hg,pg.1⟩) (by simp [signs, pf]) (by simp [signs, pg])

namespace Disk

/-- The signs of the two comparisons on a canonical repair. The run
records the contacts in reverse word order. -/
def signs (n : ℕ) (r : List ℕ) (root : ℕ) (o : Repair) : Signs :=
  let order := orbit o.pairing r root n
  let ok := fun p : ℕ × ℕ => decide (order.idxOf p.1 < order.idxOf p.2)
  ((o.contacts.take 1).all ok, (o.contacts.drop 1).all ok)

/-- A double positive in the disk table is precisely agreement with
visit order at every comparison. -/
theorem signs_iff {n root : ℕ} {r : List ℕ} {o : Repair} :
    signs n r root o = (true,true) ↔ Positive n r root o := by
  let order := orbit o.pairing r root n
  let ok := fun p : ℕ × ℕ => decide (order.idxOf p.1 < order.idxOf p.2)
  have h : o.contacts.all ok = true ↔ Positive n r root o := by
    simp [Positive, List.all_eq_true, ok, order]
  rw [← h]
  change ((o.contacts.take 1).all ok, (o.contacts.drop 1).all ok) = _ ↔ _
  rw [Prod.mk.injEq, ← Bool.and_eq_true, ← List.all_append, List.take_append_drop]

end Disk

/-- A shortest joined word and the data obtained by restricting to its
connected active arcs. The functions `exchange` and `prescribed` give
the transposition on original names and the required halves for restoring
a given pair of active paths. At an extreme change we need the edge and
its remaining clique after deletion. -/
structure OneDisk (M : Machine E Z) (X : Finset (Finset E)) (T : Finset E) where
  word : Shortest (vertices X T)
  n : ℕ
  h : ℕ
  colour : h ≤ 1
  w : List ℕ
  graph : SimpleGraph ℕ
  diagram : Disk.ConnectedDiagram n h w graph
  active : TwoNeighbours graph (range n)
  exchange : Finset ℕ → Equiv.Perm ℕ
  prescribed : Finset ℕ → ℕ → Bool
  restore : ∀ x, word.Extreme X T x → ∃ s C, Change graph (range n) s C ∧
    word.swap x = exchange s ∧ word.half ∘ word.before x = prescribed s
  exterior : List ℕ
  perm : exterior.Perm (List.range n)
  planar : Disk.planar (1-h) exterior = true
  root : ℕ
  cut : root < n
  completions : Finset Disk.Repair
  legal : ∀ o ∈ completions, Disk.Completion n h w exterior root o
  moves : Moves (linkTable M X T) (completions.val.map (Disk.signs n exterior root))

/-- In a shortest word the two extreme changes yield distinct edges of
the active graph. Their equality would give equal one-omission halves
and the same transposition, forbidden by shortestness. -/
theorem OneDisk.changes (A : OneDisk M X T) (pure : ∀ F ∈ X, F.card = d)
    (ht : T.card + 2 = d) (hi : Interior X T) (hv : (vertices X T).Nonempty) :
    ∃ s t C D, Change A.graph (range A.n) s C ∧ Change A.graph (range A.n) t D ∧ s ≠ t := by
  obtain ⟨x,y,ne,hx,hy⟩ := A.word.extremes pure ht hi hv
  obtain ⟨s,C,hs,ex,px⟩ := A.restore x hx
  obtain ⟨t,D,ht,ey,py⟩ := A.restore y hy
  refine ⟨s,t,C,D,hs,ht,?_⟩
  rintro rfl
  obtain ⟨_,_,jx,_⟩ := hx
  obtain ⟨_,_,jy,_⟩ := hy
  exact ne (A.word.single_inj jx.vertex jy.vertex (ex.trans ey.symm) (px.trans py.symm))

/-- The connected case needs only that the repairs obtained by word
moves pass the canonical test. No converse or cycle count is needed. -/
theorem OneDisk.unique (A : OneDisk M X T) (pure : ∀ F ∈ X, F.card = d)
    (ht : T.card + 2 = d) (hi : Interior X T) (hv : (vertices X T).Nonempty)
    (hf : F ∈ X) (hg : G ∈ X) (pf : M.PositiveOver T F) (pg : M.PositiveOver T G) :
    F = G := by
  obtain ⟨s,t,C,D,hs,ht,ne⟩ := A.changes pure ht hi hv
  apply eq_of_count _ hf hg pf pg
  rw [A.moves.count, table_iff]
  intro o ho q hq po pq
  exact Disk.unique_of_changes A.colour A.diagram A.active hs ht ne A.perm A.planar A.cut
    (A.legal o ho) (A.legal q hq) (Disk.signs_iff.mp po) (Disk.signs_iff.mp pq)

/-- The reduction of a large interior link to either two triangles in
disjoint disks, consecutive equal swaps after word moves, or the
connected active diagram of a shortest word. This is a hypothesis of the
results below. The proof of the sign test in `HookRibbonShortestLine`
does not use it. -/
def Presentations (M : Machine E Z) (X : Finset (Finset E)) (d : ℕ) : Prop :=
  ∀ T : Finset E, T.card + 2 = d → Interior X T → 5 ≤ (vertices X T).card →
    Nonempty (TwoDisks M X T) ∨
    (∃ t, Moves (linkTable M X T) t ∧ DoubleSwap t) ∨ Nonempty (OneDisk M X T)

/-- The presentation problem on the grid when all link vertices lie on a
single specified line. If the active graph is disconnected, two disks
may be needed. -/
def OneLinePresentations {p : ℕ} (M : Machine (Site p) State)
    (X : Finset (Finset (Site p))) (d : ℕ) : Prop :=
  ∀ T : Finset (Site p), T.card + 2 = d → Interior X T → 5 ≤ (vertices X T).card →
    ∀ s, (∀ x ∈ vertices X T, side x = s) →
    Nonempty (TwoDisks M X T) ∨
    (∃ t, Moves (linkTable M X T) t ∧ DoubleSwap t) ∨ Nonempty (OneDisk M X T)

/-- The ordinary split case is proved in all ranks. It suffices to
construct presentations when all link vertices lie on one line. -/
theorem ordinary_presentations_of_one_line {a b : ℕ}
    (one : OneLinePresentations (grid a b) (circularFacets a b) ((a+b+1)^2 - 1)) :
    Presentations (grid a b) (circularFacets a b) ((a+b+1)^2 - 1) := by
  intro T ht hi hv
  rcases ordinary_line_cases ht hi hv with ⟨s,h⟩ | ⟨sp,_⟩
  · exact one T ht hi hv s h
  · exact .inl (ordinary_split ht hi hv sp)

/-- The same reduction for residual ranks. A zero rank precludes a
large link, so no positivity assumption on the ranks is needed. -/
theorem residual_presentations_of_one_line {a b : ℕ}
    (one : OneLinePresentations (residualGrid a b) (residualFacets a b) ((a+b)^2)) :
    Presentations (residualGrid a b) (residualFacets a b) ((a+b)^2) := by
  intro T ht hi hv
  by_cases hz : a = 0 ∨ b = 0
  · exact (residual_no_large_of_zero hz ht hi hv).elim
  rcases residual_line_cases (a := a) (b := b) (by omega) (by omega) ht hi hv with
    ⟨s,h⟩ | ⟨sp,_⟩
  · exact one T ht hi hv s h
  · exact .inl (residual_split ht hi hv sp)

end LargeLink

open LargeLink

/-- The large interior link test follows from purity, opposite ridge
signs and the three geometric or word presentations. -/
theorem Machine.largeLinkUnique_of_presentations {E Z : Type*} [DecidableEq E]
    {X : Finset (Finset E)} {M : Machine E Z} {d : ℕ}
    (pure : ∀ F ∈ X, F.card = d) (opp : M.Opposite X) (rep : Presentations M X d) :
    M.LargeLinkUnique X d := by
  intro T ht hi hv F hf G hg pf pg
  rcases rep T ht hi hv with hB | ⟨t,moves,terminal⟩ | hA
  · obtain ⟨B⟩ := hB
    exact B.unique pure ht hi opp hv hf hg pf pg
  · exact eq_of_count (le_of_eq (moves.count.trans terminal.count)) hf hg pf pg
  · obtain ⟨A⟩ := hA
    exact A.unique pure ht hi (card_pos.mp (by omega)) hf hg pf pg

/-- The sign test on large ordinary links from the grid presentations. The
actual grid supplies opposite signs at ridges. The proof of the sign test
in all ranks, `largeLinkSigns_holds` in `HookRibbonShortestLine`, instead
uses the reduction to shortest one-line links. -/
theorem largeLinkSigns_of_presentations {a b : ℕ}
    (rep : Presentations (grid a b) (circularFacets a b) ((a+b+1)^2 - 1)) :
    LargeLinkSigns a b :=
  Machine.largeLinkUnique_of_presentations (fun _ h => card_facet h) (opposite_holds a b) rep

/-- The residual large link hypothesis in positive ranks under the grid
presentations. The single-line comparison supplies opposite ridge signs.
The disk computation allows the pair at vertex zero. -/
theorem residualLargeLinkUnique_of_presentations {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (rep : Presentations (residualGrid a b) (residualFacets a b) ((a+b)^2)) :
    (residualGrid a b).LargeLinkUnique (residualFacets a b) ((a+b)^2) :=
  Machine.largeLinkUnique_of_presentations (fun _ h => residual_card h) (residual_opposite ha hb) rep

end SymFun.HookRibbon.Circular.Tours
