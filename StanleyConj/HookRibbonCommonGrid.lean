import StanleyConj.HookRibbonCommonRank
import StanleyConj.HookRibbonLiftLines
import StanleyConj.HookRibbonConnectedGridFamily
import StanleyConj.HookRibbonResidualConnectivity

/-!
# Paths with one side fixed and a common intermediate support

The first assertion of Proposition 7 in `bdd_circular_subwords.md` at
`52e4bc7`, §6, follows for both rank conventions from the grid family
and the lift of circle lines. For the second assertion, §7 of
`common_complement.md` at `91c3699` uses a common complement. Here we
keep the extra point in both conventions. In ordinary ranks the fixed
partition isolates this point, so a complement already passes the moving
grid's zero test.
-/

namespace SymFun.HookRibbon.Circle

open Finset Circular Circular.Connected Relation

variable {p a b : ℕ} {o : Bool} {P L M R S : Finset (LSite p)}
  {r : Finset ℕ → ℕ}

/-- **Proposition 7, first assertion.** With an opposite support fixed,
any two compatible labels over the prescribed sites are joined by
label changes witnessed by actual one-site exchanges. This includes
the residual size p = a + b. -/
theorem prop7_first_holds (hp : p = a+b+o.toNat) (hr : R ∈ supports p b a)
    (hl : Over a b P R L) (hm : Over a b P R M) :
    ReflTransGen (LabelEdge a b P R) (label L) (label M) :=
  prop7_first hp (gridFamily_holds hp hl.1 hl.2.1) (liftsLines_holds a b P) hr hl hm

/-- A common complement on the extended circle gives a single support
compatible with both fixed supports. Representatives obtained from
the two compatibility tests can differ, but their labels agree. -/
theorem common_grid (hp : p = a+b+o.toNat) (fam : GridFamily o a b P r)
    (cp : CommonPartner (range (p+1)) (a+1) r)
    (hr : R ∈ supports p b a) (hs : S ∈ supports p b a)
    (hl : Over a b P R L) (hm : Over a b P S M) :
    ∃ U, Over a b P R U ∧ Over a b P S U := by
  have v := (grid_vertex_iff (x := gridBlocks a L) hp fam hr).mpr
    ⟨L,⟨hl.1,hl.2.1,fun _ _ _ _ => Iff.rfl⟩,hl.2.2⟩
  have w := (grid_vertex_iff (x := gridBlocks a M) hp fam hs).mpr
    ⟨M,⟨hm.1,hm.2.1,fun _ _ _ _ => Iff.rfl⟩,hm.2.2⟩
  obtain ⟨x,xr,xs⟩ := cp _ _ ⟨_,v⟩ ⟨_,w⟩
  obtain ⟨U,hu,hru⟩ := (grid_vertex_iff hp fam hr).mp xr
  obtain ⟨V,hv,hsv⟩ := (grid_vertex_iff hp fam hs).mp xs
  have eq := hu.label_eq hv (fun _ _ _ _ => Iff.rfl)
  exact ⟨U,⟨hu.1,hu.2.1,hru⟩,hu.1,hu.2.1,by rwa [eq]⟩

/-- The instance of the common partner assertion needed for a grid.
Only the left rank and prescriptions extending to a support occur. -/
def GridCommonPartner (p a b : ℕ) : Prop :=
  ∀ P L : Finset (LSite p), L ∈ supports p a b → P ⊆ L →
    CommonPartner (range (p+1)) (a+1) (gridRank a P)

/-- The two rank tests suffice for the grid common partner assertion
since every prescription used in a path has a supporting facet. -/
theorem CommonRankCriterion.grid (h : CommonRankCriterion) (hp : p = a+b+o.toNat) :
    GridCommonPartner p a b :=
  fun _ _ hl sub => (h _ _ _ (gridFamily_holds hp hl sub).1).partner

/-- **Proposition 7, second assertion, assuming the common partner
assertion for the first grid.** Join the left support to a common
support, change the right support there, and finish the change on
the left. Every exchange retains all the prescribed sites. -/
theorem connected_of_gridCommonPartner (hp : p = a+b+o.toNat) (cp : GridCommonPartner p a b) :
    Tours.Machine.ConnectedOverFaces (Pairs.facets p a b) := by
  intro P F G hf hg pf pg
  obtain ⟨hl,hr,hc⟩ := Pairs.facet_iff.mp hf
  obtain ⟨hm,hs,hd⟩ := Pairs.facet_iff.mp hg
  have pl := toLeft_subset_toLeft pf
  have pr := toRight_subset_toRight pf
  have pm := toLeft_subset_toLeft pg
  have ps := toRight_subset_toRight pg
  have fam := gridFamily_holds hp hl pl
  have opp := gridFamily_holds (by omega : p = b+a+o.toNat) hr pr
  have left : Over a b P.toLeft F.toRight F.toLeft := ⟨hl,pl,hc⟩
  have right : Over a b P.toLeft G.toRight G.toLeft := ⟨hm,pm,hd⟩
  obtain ⟨U,ur,us⟩ := common_grid hp fam (cp _ _ hl pl) hr hs left right
  have lift := liftsLines_holds a b P.toLeft
  have first := fixed_right_path (F := P) hp fam lift hr pr left ur
  have mid := fixed_left_path (F := P) hp opp (liftsLines_holds b a _) ur.1 ur.2.1
    ⟨hr,pr,(compatible_swap ur.1 hr).mp ur.2.2⟩ ⟨hs,ps,(compatible_swap us.1 hs).mp us.2.2⟩
  have last := fixed_right_path (F := P) hp fam lift hs ps us right
  have path : ReflTransGen (Pairs.Adj a b P)
      (F.toLeft.disjSum F.toRight) (G.toLeft.disjSum G.toRight) :=
    (ReflTransGen.mono (fun _ _ h => h.1) _ _ first).trans
      ((ReflTransGen.mono (fun _ _ h => h.1) _ _ mid).trans
        (ReflTransGen.mono (fun _ _ h => h.1) _ _ last))
  rw [toLeft_disjSum_toRight, toLeft_disjSum_toRight] at path
  exact path

/-- For either size, sufficiency of the two rank tests gives
connectivity of the pairs of labels over every face. -/
theorem CommonRankCriterion.labels (h : CommonRankCriterion) (hp : p = a+b+o.toNat) :
    LabelPairsConnected p a b :=
  connectedOverFaces_iff_labels.mp (connected_of_gridCommonPartner hp (h.grid hp))

end SymFun.HookRibbon.Circle
