import StanleyConj.HookRibbonLargeLinkGap

/-!
# Separation of two triangles on the same line

For the disconnected case of §6 of GPT Astra 6.3, *Integral mixed
differences for every hook by a shelling of the circular complex*,
`mixed_hook_tours.md` at `6a9e64d` (unpublished), the two triangles can
be enclosed in disjoint disks. We use the corresponding identity of
signed comparisons. The difference of comparisons with any two
ends of the first triangle is constant on the second.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Boundary

variable {p a i : ℕ} {s : Bool} {T : Finset (Site p)}
  {C D : Finset ℕ} {u v x y : ℕ}

/-- A position that is an input or an output of a chord in `C`. -/
def AtEnd (T : Finset (Site p)) (s : Bool) (C : Finset ℕ) (x : ℕ) : Prop :=
  ∃ i ∈ C, x = Xcoord p i ∨ x = yEnd T s i

/-- Signed comparison of two positions against a test point. -/
def fieldAt (u v x : ℕ) := Boundary.cmp u x - Boundary.cmp v x

/-- Equality of comparison differences is symmetric in the two
ordered pairs of positions. -/
theorem field_swap (h : fieldAt u v x = fieldAt u v y) :
    fieldAt x y u = fieldAt x y v := by
  unfold fieldAt at *
  rw [skew x u,skew y u,skew x v,skew y v]
  omega

/-- All six ends of a triangle give the same comparison with any
cut disjoint from the triangle that does not split a chord. -/
theorem ComponentTriangle.constant
    (L : ComponentTriangle (chordGraph T s a) (active T s a) C)
    (ne : ∀ z, AtEnd T s C z → u ≠ z ∧ v ≠ z)
    (miss : ∀ i ∈ C, uncrossed u v (Xcoord p i) (yEnd T s i))
    (hx : AtEnd T s C x) (hy : AtEnd T s C y) : fieldAt u v x = fieldAt u v y := by
  have same {i t} (m : i ∈ C) (e : t = Xcoord p i ∨ t = yEnd T s i) :
      fieldAt u v t = fieldAt u v (Xcoord p i) := by
    rcases e with rfl|rfl
    · rfl
    have l := ne _ ⟨_,m,.inl rfl⟩
    have r := ne _ ⟨_,m,.inr rfl⟩
    exact (same_diff l.1 r.1 l.2 r.2 (miss i m)).symm
  obtain ⟨i,hi,ex⟩ := hx
  obtain ⟨j,hj,ey⟩ := hy
  rw [same hi ex,same hj ey]
  by_cases eq : i = j
  · rw [eq]
  have l := ne _ ⟨_,hi,.inl rfl⟩
  have r := ne _ ⟨_,hj,.inl rfl⟩
  have adj := (L.edge _ hi _ (L.sub hj)).mpr ⟨hj,eq⟩
  exact same_diff l.1 r.1 l.2 r.2 (same_side (miss i hi) (miss j hj) adj.2.2.2.1)

/-- A chord outside the component has endpoints different from
all six ends of the component. -/
theorem ComponentTriangle.outside
    (L : ComponentTriangle (chordGraph T s a) (active T s a) C)
    (ord : OrderedEnds p a (pos T s)) (li : onLine p a i) (ni : i ∉ C)
    (hx : AtEnd T s C x) : yEnd T s i ≠ x ∧ Xcoord p i ≠ x := by
  obtain ⟨j,hj,e⟩ := hx
  have lj := active_line (L.sub hj)
  have ne : i ≠ j := fun n => ni (n.symm ▸ hj)
  rcases e with rfl|rfl
  · exact ⟨xy_ne.symm,x_ne li lj ne⟩
  · exact ⟨distinct_y ord li lj ne,xy_ne⟩

/-- Every original chord outside a triangle misses the component,
whether or not that chord is itself active. -/
theorem ComponentTriangle.gap
    (L : ComponentTriangle (chordGraph T s a) (active T s a) C)
    (ord : OrderedEnds p a (pos T s)) (li : onLine p a i) (ni : i ∉ C)
    (hx : AtEnd T s C x) (hy : AtEnd T s C y) :
    fieldAt (yEnd T s i) (Xcoord p i) x = fieldAt (yEnd T s i) (Xcoord p i) y := by
  refine L.constant (fun _ => L.outside ord li ni) ?_ hx hy
  intro j hj
  have h : ¬ Interleaves T s i j := by
    intro e
    have edge := chord_edge ord li (active_line (L.sub hj)) e
    exact ni ((L.edge _ hj i (mem_active.mpr ⟨_,edge⟩)).mp edge.symm).1
  unfold Interleaves at h
  rw [not_not] at h
  unfold yEnd uncrossed insideArc at *
  tauto

/-- Two isolated triangles have separated sets of ends. In
particular, the cross terms cancel in the comparison of two
differences of paths joining the triangles. -/
theorem ComponentTriangle.separated
    (L : ComponentTriangle (chordGraph T s a) (active T s a) C)
    (R : ComponentTriangle (chordGraph T s a) (active T s a) D)
    (ord : OrderedEnds p a (pos T s)) (dis : Disjoint C D)
    (hu : AtEnd T s C u) (hv : AtEnd T s C v)
    (hx : AtEnd T s D x) (hy : AtEnd T s D y) :
    fieldAt u v x = fieldAt u v y := by
  refine R.constant ?_ ?_ hx hy
  · rintro z ⟨j,hj,e⟩
    have h {w : ℕ} (m : AtEnd T s C w) :=
      L.outside ord (active_line (R.sub hj)) (disjoint_left.mp dis.symm hj) m
    rcases e with rfl|rfl
    · exact ⟨(h hu).2.symm,(h hv).2.symm⟩
    · exact ⟨(h hu).1.symm,(h hv).1.symm⟩
  · intro i hi
    have eq := L.gap ord (active_line (R.sub hi)) (disjoint_left.mp dis.symm hi) hu hv
    exact (uncrossed_of_diff (field_swap eq)).symm

end SymFun.HookRibbon.Circular.Tours.LargeLink
