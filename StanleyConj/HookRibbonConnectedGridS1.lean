import StanleyConj.HookRibbonConnectedGridCompatibility
import StanleyConj.HookRibbonConnectedS1

/-!
# S1 with a fixed opposite grid

This is the application of the circle model of `shelling.md` at `787214f`, §2, to
assertion 1 of Proposition 7 in GPT Astra 6.3, *Connectivity for a fixed matching
in the hook degeneration*, unpublished `bdd_circular_subwords.md` at `52e4bc7`,
§6, and Lemma 5 of `residual_tour.md` at `2253b1a`, §4. We separate the
single-side family identification from the lifting of a line to a ridge. The
latter is not needed for a path of lines.
-/

namespace SymFun.HookRibbon.Circle

open Finset Circular Relation

variable {p a b : ℕ} {o : Bool} {P L M R : Finset (LSite p)}
  {x y t : ℕ → ℕ} {r : Finset ℕ → ℕ}

/-- A largest support containing the prescribed sites P represents
the partition x, allowing any choice of its block names. -/
def Represents (a b : ℕ) (P L : Finset (LSite p)) (x : ℕ → ℕ) : Prop :=
  L ∈ supports p a b ∧ P ⊆ L ∧ Same (range (p+1)) (gridBlocks a L) x

/-- The only extra label restriction in ordinary ranks. In residual
ranks a singleton zero block is permitted. -/
def ZeroTest (p : ℕ) (o : Bool) (x : ℕ → ℕ) : Prop :=
  o = true → ∃ i ∈ range (p+1), i ≠ 0 ∧ x 0 = x i

/-- **Admissible partitions on a single side.** For the prescription P,
the represented partitions are precisely the positroid family
subject to the ordinary zero test. No hypothesis on the opposite
side or on connectivity occurs here. Proved for the rank function
`gridRank a P` as `gridFamily_holds` in `HookRibbonConnectedGridFamily`. -/
def GridFamily (o : Bool) (a b : ℕ) (P : Finset (LSite p)) (r : Finset ℕ → ℕ) : Prop :=
  Positroid (range (p+1)) (a+1) r ∧
  ∀ x, (∃ L, Represents a b P L x) ↔ Family (range (p+1)) (a+1) r x ∧ ZeroTest p o x

/-- The label of a grid representing the same partition is unique. -/
theorem Represents.label_eq (h : Represents a b P L x) (g : Represents a b P M y)
    (e : Same (range (p+1)) x y) : label L = label M :=
  (grid_same_iff h.1 g.1).mp fun _ _ hi hj =>
    (h.2.2 hi hj).trans ((e hi hj).trans (g.2.2 hi hj).symm)

/-- For ordinary ranks the isolated opposite zero forces the moving
zero block to meet another point. Thus no S1 vertex is lost. -/
theorem zeroTest_of_joined (hp : p = a+b+o.toNat)
    (h : Joined (range (p+1)) (opposite p o t) x) : ZeroTest p o x := by
  rintro rfl
  let A := (range (p+1)).erase 0
  have ha : 0 ∉ A := notMem_erase _ _
  have he : insert 0 A = range (p+1) := insert_erase (mem_range.mpr (by omega))
  have pos : A.Nonempty :=
    ⟨1,mem_erase.mpr ⟨by decide,mem_range.mpr (by simp at hp; omega)⟩⟩
  have fresh : opposite p true t 0 ∉ A.image (opposite p true t) := by
    intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    change isolate (t ∘ mirror p) i = isolate (t ∘ mirror p) 0 at e
    exact (mem_erase.mp hi).1 ((isolate_eq.mp e).2.mpr rfl)
  have join : Joined (insert 0 A) (opposite p true t) x := he.symm ▸ h
  obtain ⟨i,hi,e⟩ := mem_image.mp (join.nonleaf ha pos fresh)
  exact ⟨i,(mem_erase.mp hi).2,(mem_erase.mp hi).1,e.symm⟩

/-- S1 vertices are exactly the realized partitions compatible with
the fixed grid. The forward direction obtains a representative over
P from the single-side family hypothesis. -/
theorem grid_vertex_iff (hp : p = a+b+o.toNat) (fam : GridFamily o a b P r)
    (hr : R ∈ supports p b a) :
    Vertex (range (p+1)) (a+1) r (opposite p o (gridBlocks b R)) x ↔
      ∃ L, Represents a b P L x ∧ compatible p (label L) (label R) := by
  constructor
  · intro v
    obtain ⟨L,h⟩ := (fam.2 x).mpr ⟨v.1,zeroTest_of_joined hp v.2.2⟩
    exact ⟨L,h,(compatible_iff_complementary hp h.1 hr).mpr
      ⟨by rw [grid_count h.1]; exact v.2.1,(v.rename h.2.2.symm).2.2⟩⟩
  · rintro ⟨L,h,hc⟩
    have family := ((fam.2 x).mp ⟨L,h⟩).1
    have comp := (compatible_iff_complementary hp h.1 hr).mp hc
    refine ⟨family,by rw [← grid_count h.1]; exact comp.1,?_⟩
    intro V it ix
    exact comp.2 V it (fun _ _ hi hj e => ix hi hj ((h.2.2 hi hj).mp e))

/-- A line between the partitions of two grids. The names can be
chosen to coincide on the unchanged blocks as required by `Line`. -/
def GridLine (a : ℕ) (L M : Finset (LSite p)) : Prop :=
  ∃ x y U, Same (range (p+1)) (gridBlocks a L) x ∧
    Same (range (p+1)) (gridBlocks a M) y ∧ Line (range (p+1)) U x y

/-- The moving grid lies over P and is compatible with the fixed label. -/
def Over (a b : ℕ) (P R L : Finset (LSite p)) : Prop :=
  L ∈ supports p a b ∧ P ⊆ L ∧ compatible p (label L) (label R)

/-- Change only the representative of a label or move on one line
of the circle, retaining compatibility and the prescription. -/
def GridStep (a b : ℕ) (P R L M : Finset (LSite p)) : Prop :=
  Over a b P R L ∧ Over a b P R M ∧ (label L = label M ∨ GridLine a L M)

/-- **Theorem S1 on grid representatives**, from the identification of the
family on a single side. Intermediate choices of representatives are
arbitrary. Consecutive grids have equal labels or lie on a line. -/
theorem grid_s1 (hp : p = a+b+o.toNat) (fam : GridFamily o a b P r)
    (hr : R ∈ supports p b a) (hl : Over a b P R L) (hm : Over a b P R M) :
    ReflTransGen (GridStep a b P R) L M := by
  let V := Vertex (range (p+1)) (a+1) r (opposite p o (gridBlocks b R))
  let E := Step (range (p+1)) (a+1) r (opposite p o (gridBlocks b R))
  have rep {K : Finset (LSite p)} (h : Over a b P R K) :
      Represents a b P K (gridBlocks a K) := ⟨h.1,h.2.1,fun _ _ _ _ => Iff.rfl⟩
  have vert {K : Finset (LSite p)} (h : Over a b P R K) : V (gridBlocks a K) :=
    (grid_vertex_iff hp fam hr).mpr ⟨K,rep h,h.2.2⟩
  have path : ReflTransGen E (gridBlocks a L) (gridBlocks a M) :=
    theorem_S1 fam.1 ((grid_nc hr).opposite o) (vert hl) (vert hm)
  have lift : ∀ y, ReflTransGen E (gridBlocks a L) y →
      ∀ K, Represents a b P K y → compatible p (label K) (label R) →
        ReflTransGen (GridStep a b P R) L K := by
    intro y h
    induction h with
    | refl =>
      intro K hk hc
      exact .single ⟨hl,⟨hk.1,hk.2.1,hc⟩,.inl
        ((rep hl).label_eq hk (fun _ _ _ _ => Iff.rfl))⟩
    | tail _ step ih =>
      intro K hk hc
      obtain ⟨J,hj,cj⟩ := (grid_vertex_iff hp fam hr).mp step.1
      refine (ih J hj cj).tail ⟨⟨hj.1,hj.2.1,cj⟩,⟨hk.1,hk.2.1,hc⟩,?_⟩
      rcases step.2.2 with e|⟨U,line⟩
      · exact .inl (hj.label_eq hk e)
      · exact .inr ⟨_,_,U,hj.2.2,hk.2.2,line⟩
  exact lift _ path M (rep hm) hm.2.2

end SymFun.HookRibbon.Circle
