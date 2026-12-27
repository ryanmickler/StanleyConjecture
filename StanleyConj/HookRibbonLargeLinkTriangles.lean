import StanleyConj.HookRibbonLargeLinkTriangleVisits

/-!
# The disconnected shortest-line sign test

For §6 of GPT Astra 6.3, *Integral mixed differences for every hook by a
shelling of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`,
and §5 of *A Boolean interval partition of the residual circular
complex*, `residual_tour.md` at `559f43b` (unpublished). Number the two
triangles starting at a given winner. Any second winner has an
ordered comparison in common with it. This proves the disconnected
test for the full set of necessary patterns.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Hexagon

variable {p a : ℕ} {s : Bool} {T : Finset (Site p)} {C D : Finset ℕ} {q : Pattern}
  {r : ℕ → ℕ}

/-- Both ordered comparisons have positive cyclic orientation on
a disjoint pair. -/
theorem Pattern.Legal.forward (h : q.Legal (active T s a) (Xcoord p) (yEnd T s))
    (sep : Disjoint q.first.pair q.second.pair) :
    Forward T s q.first.lo q.first.hi ∧ Forward T s q.second.lo q.second.hi :=
  ⟨(h.halves sep).1.quarter h.left (fun _ _ _ _ => xy_ne),
   (h.halves sep).2.quarter h.right (fun _ _ _ _ => xy_ne)⟩

variable (L : ComponentTriangle (chordGraph T s a) (active T s a) C)
  (R : ComponentTriangle (chordGraph T s a) (active T s a) D)

include L R in
/-- Start each cyclic numbering at the directed switch of the first
pattern. This puts that pattern at choice `(0,0)`. -/
theorem Pattern.Legal.anchor (h : q.Legal (active T s a) (Xcoord p) (yEnd T s))
    (ord : OrderedEnds p a (pos T s)) (dis : Disjoint C D) :
    ∃ (N : PairedNames T s C D) (b : Bool), N.Fits q b (0,0) := by
  obtain ⟨f,g⟩ := h.forward (h.separated L R dis)
  have start {E : Finset ℕ} (M : ComponentTriangle (chordGraph T s a) (active T s a) E)
      {v : Letter} (m : v.pair ⊆ E) (e : Forward T s v.lo v.hi) :=
    M.numbering ord (m (mem_insert_self _ _)) (m (mem_insert_of_mem (mem_singleton_self _))) e
  rcases h.triangles L R dis with ⟨l,d⟩|⟨d,l⟩
  · obtain ⟨X,i,j⟩ := start L l f
    obtain ⟨Y,k,m⟩ := start R d g
    exact ⟨⟨X,Y,dis⟩,false,Prod.ext i.symm j.symm,Prod.ext k.symm m.symm⟩
  · obtain ⟨X,i,j⟩ := start L l g
    obtain ⟨Y,k,m⟩ := start R d f
    exact ⟨⟨X,Y,dis⟩,true,Prod.ext k.symm m.symm,Prod.ext i.symm j.symm⟩

include L R in
/-- Locate a second legal pair in the same two numberings. -/
theorem PairedNames.locate (N : PairedNames T s C D)
    (h : q.Legal (active T s a) (Xcoord p) (yEnd T s)) :
    ∃ (b : Bool) (c : Choice), N.Fits q b c := by
  obtain ⟨f,g⟩ := h.forward (h.separated L R N.dis)
  have find {E : Finset ℕ} (M : TriangleNames T s E) (size : E.card = 3)
      {v : Letter} (m : v.pair ⊆ E) (e : Forward T s v.lo v.hi) :=
    M.locate size (m (mem_insert_self _ _)) (m (mem_insert_of_mem (mem_singleton_self _))) e
  rcases h.triangles L R N.dis with ⟨l,d⟩|⟨d,l⟩
  · obtain ⟨x,i,j⟩ := find N.left L.size l f
    obtain ⟨y,k,m⟩ := find N.right R.size d g
    exact ⟨false,(x,y),Prod.ext i.symm j.symm,Prod.ext k.symm m.symm⟩
  · obtain ⟨x,i,j⟩ := find N.left L.size l g
    obtain ⟨y,k,m⟩ := find N.right R.size d f
    exact ⟨true,(x,y),Prod.ext k.symm m.symm,Prod.ext i.symm j.symm⟩


/-- **Two triangles on a single line.** The projected visit orders
give an overlap for any two winners, without an assumption that the
projected matching is itself planar or that all repairs occur. -/
theorem triangleTest_holds : TriangleTest := by
  intro p a b U T s H
  dsimp only
  intro size C L R r k u P pl root cut q t l m w v
  have dis : Disjoint C (active T s a \ C) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  obtain ⟨N,d,h⟩ := l.anchor L R H.ordered dis
  obtain ⟨d',c,g⟩ := N.locate L R m
  have img := N.image L R size
  obtain ⟨f,z,rfl,inj,hf⟩ := N.induced img P.active cut
  have turns := N.mixed L R H.ordered P pl hf
  have one := h.accepts size img hf z (l.separated L R dis) w
  have two := g.accepts size img hf z (m.separated L R dis) v
  obtain ⟨d,e⟩ : ∃ i, edge c i = edge (0,0) i := by
    rcases winner_overlap inj turns one two with eq|eq
    · exact ⟨false,eq⟩
    · exact ⟨true,eq⟩
  have eq : N.comparison c d = N.comparison (0,0) d := by rw [PairedNames.comparison,e]; rfl
  exact ⟨_,mem_inter.mpr ⟨h.mem d,eq ▸ g.mem d⟩⟩

/-- For ordinary shortest links the full exterior rule and the overlap
calculation on the bounded alternating diagrams suffice. Lean proves
both (`ordinary_planarRule`, `smallTest_holds`). -/
theorem ordinary_shortest_of_small {b : ℕ}
    (rule : PlanarRule (a+b+1) a b (connect a b)) (small : SmallTest) :
    (grid a b).ShortestLineUnique (circularFacets a b) ((a+b+1)^2-1) :=
  ordinary_shortest_of_tests rule small triangleTest_holds

/-- For residual shortest links the same two statements suffice.
Planarity is required only for positive ranks. Lean proves both
(`residual_planarRule`, `smallTest_holds`). -/
theorem residual_shortest_of_small {b : ℕ}
    (rule : 0 < a → 0 < b → PlanarRule (a+b) a b (residualConnect a b)) (small : SmallTest) :
    (residualGrid a b).ShortestLineUnique (residualFacets a b) ((a+b)^2) :=
  residual_shortest_of_tests rule small triangleTest_holds

end SymFun.HookRibbon.Circular.Tours.LargeLink
