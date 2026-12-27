import StanleyConj.HookRibbonLargeLinkEndpoint
import StanleyConj.HookRibbonLargeLinkSmall

/-!
# Shortest-link reduction for both actual sign rules

For §6 of GPT Astra 6.3, *Integral mixed differences for every hook
by a shelling of the circular complex*, `mixed_hook_tours.md` at
`6a9e64d`, and §5 of *A Boolean interval partition of the residual
circular complex*, `residual_tour.md` at `559f43b` (unpublished).
The full planar return is a statement about a single facet and a
line. It contains no link or shortestness assumptions. The connected
calculation then needs only two permutations of four to six names.
The disconnected test applies exclusively to two triangles.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

variable {p a b : ℕ} {d : Bool → ℕ → Bool × ℕ}

/-- Planarity of the first return to all extended inputs of a side
in the completed circuit, before restriction to the active inputs.
The outputs include the extra position when present. -/
def PlanarRule (p a b : ℕ) (d : Bool → ℕ → Bool × ℕ) : Prop :=
  ∀ F ∈ pairedFacets p a b, ∀ (s : Bool) (z : Slot p),
    let c := if s then b else a
    ∃ (σ : Perm (Slot p)) (ρ : Slot p → ℕ), ReadsSlots d F σ ∧
      σ.IsCycleOn (univ : Finset (Slot p)) ∧ Hits (extendedInputs p c) (selected z s) σ ρ ∧
      ∀ j < 2*p, j < p ∨ j = p+c → ∀ l < 2*p, l < p ∨ l = p+c → j ≠ l →
        uncrossed (Ycoord p j) (Xcoord p (ρ (atPair z (d s j))))
          (Ycoord p l) (Xcoord p (ρ (atPair z (d s l))))

/-- A planar full projection with its restriction and original
output names. This interface also retains the comparison formula
for the disconnected case. -/
theorem PlanarRule.project (rule : PlanarRule p a b d)
    {T : Finset (Site p)} {s : Bool} {z : Slot p}
    (H : ShortGrid (pairedFacets p a b) T s (if s then b else a) (if s then a else b))
    (A : ActiveCut (pairedFacets p a b) T s (if s then b else a) d z) :
    let c := if s then b else a
    let V := active T s c
    let W := extendedInputs p c
    ∃ u, Restriction V W A.returnMap (A.hit ∘ selected z s) u ∧
      Flat W (yEnd T s) (Xcoord p ∘ u) ∧ A.root ∈ V := by
  obtain ⟨x,hx⟩ := H.nonempty
  obtain ⟨F,hf,_⟩ := mem_biUnion.mp hx
  obtain ⟨hf,sub⟩ := mem_filter.mp hf
  obtain ⟨σ,ρ,read,cy,hit,pl⟩ := rule F hf s z
  have R := A.restrict H hf sub read cy hit
  refine ⟨_,R,flat_of_uncrossed (inj_yEnd H.ordered)
    ((inj_Xcoord p _).comp R.full.2.1 R.full.1) (fun _ _ _ _ => xy_ne.symm) ?_,
    (A.common _ hf sub _ read).mem z⟩
  intro i hi j hj ne
  have li := mem_extendedInputs.mp hi
  have lj := mem_extendedInputs.mp hj
  have out (l : ℕ) (hl : onLine p (if s then b else a) l) :
      pos T s (length p) l < p ∨ pos T s (length p) l = p + (if s then b else a) :=
    or_iff_not_imp_left.mpr fun h => H.ordered.extra (runs_pos T s) hl (le_of_not_gt h)
  exact pl _ (pos_lt T s le_rfl li.1) (out i li) _ (pos_lt T s le_rfl lj.1) (out j lj)
    ((pos T s (length p)).injective.ne ne)

/-- The disconnected case, expressed in the original endpoint names.
The active graph has exactly six vertices, split into two isolated
triangles. Only the projection of a planar exterior along unchanged
inactive chords is tested. Proved as `triangleTest_holds` in
`HookRibbonLargeLinkTriangles`. -/
def TriangleTest : Prop :=
  ∀ {p a b : ℕ} {U : Finset (Finset (Site p))} {T : Finset (Site p)} {s : Bool},
    ShortGrid U T s a b →
    let G := chordGraph T s a
    let V := active T s a
    let W := extendedInputs p a
    V.card = 6 → ∀ C, ComponentTriangle G V C → ComponentTriangle G V (V \ C) →
    ∀ r k u, Restriction V W r k u → Flat W (yEnd T s) (Xcoord p ∘ u) →
      ∀ root ∈ V, Pattern.Overlap V (Xcoord p) (yEnd T s) r root

/-- Apply the small test on the connected branch. All links with
four or five active paths lie on this branch. Only a pair of
three-element components uses the triangle hypothesis. -/
theorem active_of_tests (rule : PlanarRule p a b d) (small : SmallTest) (two : TriangleTest) :
    ActiveTest p a b d := by
  intro T s _ H z A _ lo hi
  obtain ⟨u,R,ext,cut⟩ := rule.project H A
  rcases H.components with conn|⟨C,L,D⟩
  · obtain ⟨_,alt⟩ := H.alternating conn
    have flat := R.flat ext (inactive_flat H.ordered)
      (fun _ hi _ hj => active_gap H.ordered conn hi hj (R.active.1 hj))
    refine alt.overlap small lo hi R.active ?_ (fun _ i _ j => uncrossed_of_diff (flat _ i _ j)) cut
    intro i m
    obtain ⟨j,e⟩ := mem_active.mp m
    exact ⟨j,mem_active.mpr ⟨i,e.symm⟩,e.2.2.2.1⟩
  · have size := card_sdiff_add_card_eq_card L.sub
    rw [D.size,L.size] at size
    exact two H size.symm C L D _ _ _ R ext _ cut

/-- For ordinary ranks the hypotheses are planarity of the full
exterior, the bounded overlap test and the two-triangle test.
`ordinary_shortest_holds` in `HookRibbonShortestLine` supplies all three. -/
theorem ordinary_shortest_of_tests (rule : PlanarRule (a+b+1) a b (connect a b))
    (small : SmallTest) (two : TriangleTest) :
    (grid a b).ShortestLineUnique (circularFacets a b) ((a+b+1)^2-1) :=
  ordinary_shortest_of_active (active_of_tests rule small two)

/-- The residual version uses full exterior planarity only at positive
ranks. The other two tests are shared with the ordinary grid. -/
theorem residual_shortest_of_tests
    (rule : 0 < a → 0 < b → PlanarRule (a+b) a b (residualConnect a b))
    (small : SmallTest) (two : TriangleTest) :
    (residualGrid a b).ShortestLineUnique (residualFacets a b) ((a+b)^2) :=
  residual_shortest_of_active fun ha hb => active_of_tests (rule ha hb) small two

end SymFun.HookRibbon.Circular.Tours.LargeLink
