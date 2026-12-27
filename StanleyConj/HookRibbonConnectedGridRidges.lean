import StanleyConj.HookRibbonConnectedGridS1
import StanleyConj.HookRibbonConnectedFacets

/-!
# The first assertion of Proposition 7 on grids

GPT Astra 6.3, *Connectivity for a fixed matching in the hook
degeneration*, unpublished `bdd_circular_subwords.md` at `52e4bc7`, §6,
Proposition 7, assertion 1. See also `residual_tour.md` at `2253b1a`,
§4, Lemmas 5 and 6. Given single-side admissibility and the lift of a
circle line to a common ridge, S1 and fixed-label connectivity give
paths of actual site exchanges with the entire opposite support fixed.
-/

namespace SymFun.HookRibbon.Circle

open Finset Circular Circular.Connected Relation

variable {p a b : ℕ} {o : Bool} {P L M R : Finset (LSite p)} {r : Finset ℕ → ℕ}

/-- **Ridges on a single side.** For any two witnessed labels on one
line, some representatives of the two labels over the prescription P
share a ridge. No fixed opposite support enters this assertion. Proved
as `liftsLines_holds` in `HookRibbonLiftLines`. -/
def LiftsLines (a b : ℕ) (P : Finset (LSite p)) : Prop :=
  ∀ L M, L ∈ supports p a b → M ∈ supports p a b → P ⊆ L → P ⊆ M →
    label L ≠ label M → GridLine a L M →
    ∃ X Y, X ∈ supports p a b ∧ Y ∈ supports p a b ∧ P ⊆ X ∧ P ⊆ Y ∧
      label X = label L ∧ label Y = label M ∧ (X ∩ Y).card + 1 = Y.card

/-- A site exchange over P with both labels compatible with the fixed
opposite grid R. The moving grid is read first in local order. -/
def RidgeStep (a b : ℕ) (P R L M : Finset (LSite p)) : Prop :=
  Over a b P R L ∧ Over a b P R M ∧ L ≠ M ∧ (L ∩ M).card + 1 = M.card

/-- The fixed-label case of a path of compatible representatives
uses only the subword theorem, with no admissibility or line input. -/
theorem ridge_fixed_label (hl : Over a b P R L) (hm : Over a b P R M) (e : label L = label M) :
    ReflTransGen (RidgeStep a b P R) L M := by
  have path := fixed_label_connected hl.1 hm.1 hl.2.1 hm.2.1 rfl e.symm
  refine ReflTransGen.mono ?_ _ _ path
  rintro X Y ⟨hx,hy,ex,ey,ne,px,py,card⟩
  exact ⟨⟨hx,px,by rw [ex]; exact hl.2.2⟩,⟨hy,py,by rw [ey]; exact hl.2.2⟩,ne,card⟩

/-- Lift one line by joining the chosen endpoints to the two
representatives provided by the common-ridge hypothesis. -/
theorem GridStep.ridges (h : GridStep a b P R L M) (lift : LiftsLines a b P) :
    ReflTransGen (RidgeStep a b P R) L M := by
  obtain ⟨hl,hm,mv⟩ := h
  by_cases e : label L = label M
  · exact ridge_fixed_label hl hm e
  obtain ⟨X,Y,hx,hy,px,py,ex,ey,card⟩ :=
    lift L M hl.1 hm.1 hl.2.1 hm.2.1 e (mv.resolve_left e)
  have ox : Over a b P R X := ⟨hx,px,by rw [ex]; exact hl.2.2⟩
  have oy : Over a b P R Y := ⟨hy,py,by rw [ey]; exact hm.2.2⟩
  have ne : X ≠ Y := fun eq => e (ex.symm.trans ((congrArg label eq).trans ey))
  exact ((ridge_fixed_label hl ox ex.symm).tail (c := Y) ⟨ox,oy,ne,card⟩).trans
    (ridge_fixed_label oy hm ey)

/-- **Connectivity with an opposite grid fixed.** For either rank sum,
the two explicit single-side inputs imply a path of site exchanges,
preserving P and compatibility with the opposite label at every step. -/
theorem fixed_grid_connected (hp : p = a+b+o.toNat) (fam : GridFamily o a b P r)
    (lift : LiftsLines a b P) (hr : R ∈ supports p b a)
    (hl : Over a b P R L) (hm : Over a b P R M) :
    ReflTransGen (RidgeStep a b P R) L M := by
  have path := grid_s1 hp fam hr hl hm
  clear hm
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact ih.trans (step.ridges lift)

/-- The one-triangle graph of Proposition 7. Only distinct labels
are adjacent, witnessed by a ridge over P with both labels compatible
with the opposite label. -/
def LabelEdge (a b : ℕ) (P R : Finset (LSite p)) (l m : List (ℕ × ℕ)) : Prop :=
  l ≠ m ∧ Relation.Map (RidgeStep a b P R) label label l m

/-- **Proposition 7, assertion 1**, from the family and ridge statements
for the moving triangle. The theorem without these hypotheses is
`prop7_first_holds` in `HookRibbonCommonGrid`. The opposite support is used
only through its label. For the second triangle exchange the ranks
and apply `compatible_swap` to both endpoint tests. -/
theorem prop7_first (hp : p = a+b+o.toNat) (fam : GridFamily o a b P r)
    (lift : LiftsLines a b P) (hr : R ∈ supports p b a)
    (hl : Over a b P R L) (hm : Over a b P R M) :
    ReflTransGen (LabelEdge a b P R) (label L) (label M) := by
  have path := fixed_grid_connected hp fam lift hr hl hm
  clear hm
  induction path with
  | refl => exact .refl
  | @tail X Y _ step ih =>
    by_cases e : label X = label Y
    · rwa [← e]
    · exact ih.tail ⟨e,X,Y,step,rfl,rfl⟩

/-- Fix the actual right support in the grid facet graph. Only the
left side needs the two single-side inputs. -/
theorem fixed_right_path {F : Finset (Site p)} (hp : p = a+b+o.toNat)
    (fam : GridFamily o a b F.toLeft r) (lift : LiftsLines a b F.toLeft)
    (hr : R ∈ supports p b a) (inc : F.toRight ⊆ R)
    (hl : Over a b F.toLeft R L) (hm : Over a b F.toLeft R M) :
    ReflTransGen (fun X Y => Pairs.Adj a b F X Y ∧ X.toRight = R ∧ Y.toRight = R)
      (L.disjSum R) (M.disjSum R) := by
  refine ReflTransGen.lift (fun X => X.disjSum R) ?_ _ _
    (fixed_grid_connected hp fam lift hr hl hm)
  rintro X Y ⟨hx,hy,ne,card⟩
  exact ⟨Pairs.facet_adj_left hx.1 hy.1 hr hx.2.1 hy.2.1 inc ne card hx.2.2 hy.2.2,
    toRight_disjSum,toRight_disjSum⟩

/-- Fix the actual left support, converting local compatibility back
to the original ordering of both grids at every step. -/
theorem fixed_left_path {F : Finset (Site p)} (hp : p = a+b+o.toNat)
    (fam : GridFamily o b a F.toRight r) (lift : LiftsLines b a F.toRight)
    (hl : L ∈ supports p a b) (inc : F.toLeft ⊆ L)
    (hr : Over b a F.toRight L R) (hm : Over b a F.toRight L M) :
    ReflTransGen (fun X Y => Pairs.Adj a b F X Y ∧ X.toLeft = L ∧ Y.toLeft = L)
      (L.disjSum R) (L.disjSum M) := by
  refine ReflTransGen.lift (fun X => L.disjSum X) ?_ _ _
    (fixed_grid_connected (by omega : p = b+a+o.toNat) fam lift hl hr hm)
  rintro X Y ⟨hx,hy,ne,card⟩
  exact ⟨Pairs.facet_adj_right hl hx.1 hy.1 inc hx.2.1 hy.2.1 ne card
    ((compatible_swap hl hx.1).mpr hx.2.2) ((compatible_swap hl hy.1).mpr hy.2.2),
    toLeft_disjSum,toLeft_disjSum⟩

end SymFun.HookRibbon.Circle
