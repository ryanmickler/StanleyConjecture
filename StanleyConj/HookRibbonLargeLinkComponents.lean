import StanleyConj.HookRibbonLargeLinkActive

/-!
# Disconnected active graphs consist of two triangles

In §6, "The crossing graph when the label varies", of GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the
circular complex*, `mixed_hook_tours.md` at `6a9e64d` (unpublished),
connectivity is used to propagate the side of an inactive chord.
Use integer labels constant along edges for this test. If the test
fails, every nonempty colour class has at least three vertices.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset

variable {G : SimpleGraph ℕ} {V C : Finset ℕ}

/-- Connectivity on the selected names expressed as constancy of
every integer labelling that agrees across edges. -/
def OneComponent (G : SimpleGraph ℕ) (V : Finset ℕ) : Prop :=
  ∀ f : ℕ → ℤ, (∀ i ∈ V, ∀ j ∈ V, G.Adj i j → f i = f j) →
    ∀ i ∈ V, ∀ j ∈ V, f i = f j

/-- An isolated triangle in the active graph. -/
structure ComponentTriangle (G : SimpleGraph ℕ) (V C : Finset ℕ) : Prop where
  sub : C ⊆ V
  size : C.card = 3
  edge : ∀ i ∈ C, ∀ j ∈ V, G.Adj i j ↔ j ∈ C ∧ i ≠ j

/-- Each nonempty union of components contains a name and its
two neighbours. -/
theorem TwoNeighbours.three (H : TwoNeighbours G V) (sub : C ⊆ V) (ne : C.Nonempty)
    (closed : ∀ x ∈ C, ∀ y ∈ V, G.Adj x y → y ∈ C) :
    3 ≤ C.card ∧ (C.card = 3 → ComponentTriangle G V C) := by
  have triple (x : ℕ) (hx : x ∈ C) :
      ∃ t : Finset ℕ, t ⊆ C ∧ t.card = 3 ∧ ∀ i ∈ t, i ≠ x → G.Adj x i := by
    obtain ⟨y,hy,z,hz,ne,a,b⟩ := H _ (sub hx)
    refine ⟨{x,y,z},insert_subset hx (insert_subset (closed _ hx _ hy a)
      (singleton_subset_iff.mpr (closed _ hx _ hz b))),?_,?_⟩
    · simp [a.ne,b.ne,ne]
    · intro i hi h
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · exact (h rfl).elim
      · exact a
      · exact b
  obtain ⟨x,hx⟩ := ne
  obtain ⟨t,ht,card,_⟩ := triple _ hx
  refine ⟨card ▸ card_le_card ht,fun hc => ⟨sub,hc,?_⟩⟩
  intro i hi j hj
  refine ⟨fun h => ⟨closed _ hi _ hj h,h.ne⟩,fun ⟨m,n⟩ => ?_⟩
  obtain ⟨u,hu,size,adj⟩ := triple _ hi
  have eq := eq_of_subset_of_card_le hu (by omega)
  exact adj _ (eq.symm ▸ m) n.symm

/-- Two separated colours already account for all six possible
active names. Consequently both components are triangles. -/
theorem components (H : TwoNeighbours G V) (le : V.card ≤ 6) :
    OneComponent G V ∨ ∃ C, ComponentTriangle G V C ∧ ComponentTriangle G V (V \ C) := by
  classical
  by_cases h : OneComponent G V
  · exact .inl h
  right
  unfold OneComponent at h
  push Not at h
  obtain ⟨f,edge,x,hx,y,hy,ne⟩ := h
  let C := V.filter fun i => f i = f x
  have sub : C ⊆ V := filter_subset _ _
  have hC : C.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have hD : (V \ C).Nonempty :=
    ⟨y,mem_sdiff.mpr ⟨hy,fun e => ne (mem_filter.mp e).2.symm⟩⟩
  obtain ⟨c,hc⟩ := H.three sub hC fun i hi j hj adj =>
    mem_filter.mpr ⟨hj,(edge _ (sub hi) _ hj adj).symm.trans (mem_filter.mp hi).2⟩
  obtain ⟨d,hd⟩ := H.three sdiff_subset hD (by
    intro i hi j hj adj
    obtain ⟨m,n⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hj,fun e => n (mem_filter.mpr ⟨m,(edge _ m _ hj adj).trans
      (mem_filter.mp e).2⟩)⟩)
  have size := card_sdiff_add_card_eq_card sub
  exact ⟨C,hc (by omega),hd (by omega)⟩

/-- Every actual shortest one-line link has either one active
component or exactly two three-element components. -/
theorem ShortGrid.components {p a b : ℕ} {s : Bool} {T : Finset (Site p)}
    {U : Finset (Finset (Site p))} (H : ShortGrid U T s a b) :
    OneComponent (chordGraph T s a) (active T s a) ∨
      ∃ C, ComponentTriangle (chordGraph T s a) (active T s a) C ∧
        ComponentTriangle (chordGraph T s a) (active T s a) (active T s a \ C) :=
  LargeLink.components (active_neighbours H.ordered) H.bounds.2

end SymFun.HookRibbon.Circular.Tours.LargeLink
