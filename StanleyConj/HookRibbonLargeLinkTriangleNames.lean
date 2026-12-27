import StanleyConj.HookRibbonLargeLinkTriangleOrder
import StanleyConj.HookRibbonLargeLinkTriangleTurn

/-!
# Cyclic numbering of an isolated triangle

In §6 of GPT Astra 6.3, *Integral mixed differences for every hook by
a shelling of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`
(unpublished), the three crossing chords of a component give a disk
of three diameters. Their directed comparisons form a cycle since
the two neighbours of any chord must contribute opposite colours
to its interior.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Boundary Classical

variable {p a i j k : ℕ} {s : Bool} {T : Finset (Site p)} {C : Finset ℕ}

/-- Positive cyclic orientation of a pair of interleaving chords. -/
def Forward (T : Finset (Site p)) (s : Bool) (i j : ℕ) :=
  Quarter (Xcoord p i) (Xcoord p j) (yEnd T s i) (yEnd T s j)

/-- The opposite direction of a positive pair is negative. -/
theorem Forward.asymm (h : Forward T s i j) : ¬ Forward T s j i := by
  unfold Forward Quarter at *
  omega

/-- Interleaving of four distinct ordered positions gives one of
the two cyclic orders. -/
theorem quarter_or {x y u v : ℕ} (xx : x ≠ u) (yy : y ≠ v) (xy : x ≠ v) (yx : u ≠ y)
    (cross : ¬ uncrossed x y u v) : Quarter x u y v ∨ Quarter u x v y := by
  unfold Quarter
  unfold uncrossed insideArc at cross
  grind

/-- Adjacent chords in the active graph have one of the two
cyclic orientations. -/
theorem forward_or (ord : OrderedEnds p a (pos T s)) (e : (chordGraph T s a).Adj i j) :
    Forward T s i j ∨ Forward T s j i := by
  have cross : ¬ uncrossed (Xcoord p i) (yEnd T s i) (Xcoord p j) (yEnd T s j) := e.2.2.2.1
  have xx := x_ne e.1 e.2.1 e.2.2.1
  have yy : yEnd T s i ≠ yEnd T s j := distinct_y ord e.1 e.2.1 e.2.2.1
  have xy : Xcoord p i ≠ yEnd T s j := xy_ne
  have yx : Xcoord p j ≠ yEnd T s i := xy_ne
  exact quarter_or xx yy xy yx cross

/-- No chord in a triangle can point to both its neighbours. If
it did, only one colour would occur among the two unpaired ends
in its interior, contradicting interval balance. -/
theorem ComponentTriangle.single (L : ComponentTriangle (chordGraph T s a) (active T s a) C)
    (ord : OrderedEnds p a (pos T s)) (hi : i ∈ C)
    (hj : j ∈ C) (hk : k ∈ C) (f : Forward T s i j) (g : Forward T s i k) (ne : j ≠ k) : False := by
  let W := extendedInputs p a
  let inside := insideArc (Xcoord p i) (yEnd T s i)
  let U := W.filter fun l => inside (Xcoord p l)
  let Z := W.filter fun l => inside (yEnd T s l)
  have li := active_line (L.sub hi)
  have mem : i ∈ W := mem_extendedInputs.mpr li
  have eq : U.card = Z.card := by
    have hx := x_index p a
    have hy := y_index ord
    exact (card_filter_bij hx (fun z => inside (2*z))).trans
      ((interval_balance (hx.1 mem) (hy.1 mem)).trans
        (card_filter_bij hy (fun z => inside (2*z+1))).symm)
  have n : i ≠ j := by rintro rfl; exact f.asymm f
  have m : i ≠ k := by rintro rfl; exact g.asymm g
  have colour {l : ℕ} (h : Forward T s i l) :
      (inside (Xcoord p l) ↔ Xcoord p i < yEnd T s i) ∧
      (inside (yEnd T s l) ↔ ¬ Xcoord p i < yEnd T s i) := by
    unfold Forward Quarter at h
    unfold inside insideArc
    constructor <;> omega
  have all : ({i,j,k} : Finset ℕ) = C :=
    eq_of_subset_of_card_le (insert_subset hi (insert_subset hj
      (singleton_subset_iff.mpr hk))) (by rw [L.size]; simp [n,m,ne])
  have outside (l : ℕ) (le : l ≠ j) (lk : l ≠ k) : l ∈ U ↔ l ∈ Z := by
    simp only [U,Z,mem_filter]
    apply and_congr_right
    intro ml
    by_contra h
    have adj := chord_edge ord li (mem_extendedInputs.mp ml) h
    have ml' := ((L.edge _ hi _ (mem_active.mpr ⟨_,adj.symm⟩)).mp adj).1
    rw [← all] at ml'
    simp [le,lk,adj.ne.symm] at ml'
  have lj : j ∈ W := mem_extendedInputs.mpr (active_line (L.sub hj))
  by_cases b : Xcoord p i < yEnd T s i
  · have notJ : j ∉ Z := fun l => (colour f).2.mp (mem_filter.mp l).2 b
    have notK : k ∉ Z := fun l => (colour g).2.mp (mem_filter.mp l).2 b
    have sub : Z ⊆ U := fun l h => (outside l (by rintro rfl; contradiction)
      (by rintro rfl; contradiction)).mpr h
    exact notJ ((eq_of_subset_of_card_le sub eq.le).symm ▸
      (show j ∈ U from mem_filter.mpr ⟨lj,(colour f).1.mpr b⟩))
  · have notJ : j ∉ U := fun l => b ((colour f).1.mp (mem_filter.mp l).2)
    have notK : k ∉ U := fun l => b ((colour g).1.mp (mem_filter.mp l).2)
    have sub : U ⊆ Z := fun l h => (outside l (by rintro rfl; contradiction)
      (by rintro rfl; contradiction)).mp h
    exact notJ ((eq_of_subset_of_card_le sub eq.ge).symm ▸
      (show j ∈ Z from mem_filter.mpr ⟨lj,(colour f).2.mpr b⟩))


/-- A cyclic numbering of a triangle of original chords. -/
structure TriangleNames (T : Finset (Site p)) (s : Bool) (C : Finset ℕ) where
  idx : Fin 3 → ℕ
  mem : ∀ i, idx i ∈ C
  inj : Function.Injective idx
  cycle : ∀ i, Forward T s (idx i) (idx (Hexagon.next i))

/-- Start the cyclic numbering with a specified oriented edge.
The third vertex must point back to the first. -/
theorem ComponentTriangle.numbering (L : ComponentTriangle (chordGraph T s a) (active T s a) C)
    (ord : OrderedEnds p a (pos T s)) (hi : i ∈ C) (hj : j ∈ C) (f : Forward T s i j) :
    ∃ N : TriangleNames T s C, N.idx 0 = i ∧ N.idx 1 = j := by
  have ij : i ≠ j := by rintro rfl; exact f.asymm f
  have rem : (C \ {i,j}).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff_of_subset (insert_subset hi (singleton_subset_iff.mpr hj)),L.size]
    simp [ij]
  obtain ⟨k,hk⟩ := rem
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hk
  obtain ⟨mk,ki,kj⟩ := hk
  change k ≠ i at ki
  change k ≠ j at kj
  have g := (forward_or ord ((L.edge _ hi _ (L.sub mk)).mpr ⟨mk,ki.symm⟩)).resolve_left
    (fun h => L.single ord hi hj mk f h kj.symm)
  have l := (forward_or ord ((L.edge _ mk _ (L.sub hj)).mpr ⟨hj,kj⟩)).resolve_left
    (fun h => L.single ord mk hi hj g h ij)
  let d := fun t : Fin 3 => if t = 0 then i else if t = 1 then j else k
  have cases3 (t : Fin 3) : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  refine ⟨⟨d,?_,?_,?_⟩,rfl,rfl⟩
  · intro t
    rcases cases3 t with rfl|rfl|rfl
    · exact hi
    · exact hj
    · exact mk
  · intro t v
    rcases cases3 t with rfl|rfl|rfl <;> rcases cases3 v with rfl|rfl|rfl <;>
      simp [d,ij,ki,kj,ij.symm,ki.symm,kj.symm]
  · intro t
    rcases cases3 t with rfl|rfl|rfl
    · exact f
    · exact l
    · exact g

namespace TriangleNames

variable (N : TriangleNames T s C)

/-- A numbering covers the triangle. -/
theorem onto (size : C.card = 3) (hi : i ∈ C) : ∃ t, N.idx t = i := by
  have eq : univ.image N.idx = C :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun t _ => N.mem t)
      (by rw [size,card_image_of_injective _ N.inj]; simp)
  rw [← eq] at hi
  obtain ⟨t,_,h⟩ := mem_image.mp hi
  exact ⟨t,h⟩

/-- Every oriented internal switch starts at a unique cyclic
position and ends at its successor. -/
theorem locate (size : C.card = 3) (hi : i ∈ C) (hj : j ∈ C) (f : Forward T s i j) :
    ∃ t, N.idx t = i ∧ N.idx (Hexagon.next t) = j := by
  obtain ⟨u,rfl⟩ := N.onto size hi
  obtain ⟨v,rfl⟩ := N.onto size hj
  have cases3 : ∀ x y : Fin 3, x = y ∨ Hexagon.next x = y ∨ Hexagon.next y = x := by decide +kernel
  rcases cases3 u v with rfl|h|h
  · exact (f.asymm f).elim
  · exact ⟨u,rfl,congrArg _ h⟩
  · exact (f.asymm (h ▸ N.cycle v)).elim

end TriangleNames

end SymFun.HookRibbon.Circular.Tours.LargeLink
