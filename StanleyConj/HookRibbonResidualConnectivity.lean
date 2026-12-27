import StanleyConj.HookRibbonConnectedFacets
import StanleyConj.HookRibbonResidualCover

/-!
# Residual intervals after contraction of the fixed-label paths

For §4 of `residual_tour.md` at `3424741`, every pair of facets with
the same labels is connected over the prescribed face. Thus Lemma 6
reduces to moves between label pairs, each with representatives
differing by a single site. The connectivity of label pairs is proved as
`prop7_second_holds` in `HookRibbonCommonConnectivity`. The interval
partition below also takes positive interiority and the large interior
link test as hypotheses.
-/

namespace SymFun.HookRibbon.Circular

open Finset Relation Connected

variable {p a b : ℕ}

/-- Connectivity after contracting the facets with a common pair of
labels. An edge between two pairs requires adjacent representatives
over the given sites. Different edges may use different representatives. -/
def LabelPairsConnected (p a b : ℕ) : Prop :=
  ∀ P F G : Finset (Site p), F ∈ Pairs.facets p a b → G ∈ Pairs.facets p a b →
    P ⊆ F → P ⊆ G →
    ReflTransGen (Relation.Map (Pairs.Adj a b P) labels labels) (labels F) (labels G)

/-- The contraction of the fixed-pair paths loses no connectivity for
any choice of ranks. -/
theorem connectedOverFaces_iff_labels :
    Tours.Machine.ConnectedOverFaces (Pairs.facets p a b) ↔ LabelPairsConnected p a b := by
  constructor
  · intro conn P F G hf hg hp hq
    exact (Pairs.facet_path_iff hf hg hp hq).mp (conn P F G hf hg hp hq)
  · intro conn P F G hf hg hp hq
    exact (Pairs.facet_path_iff hf hg hp hq).mpr (conn P F G hf hg hp hq)

/-- The ordinary complex is connected over every face exactly when its
pairs of labels are. -/
theorem circularConnected_iff_labels :
    CircularConnected a b ↔ LabelPairsConnected (a+b+1) a b :=
  connectedOverFaces_iff_labels (p := a+b+1) (a := a) (b := b)

namespace Tours.Residual

/-- For residual ranks the same contraction applies with size `a+b`.
In particular the extra blank on each side does not change this step. -/
theorem connected_iff_labels :
    Machine.ConnectedOverFaces (residualFacets a b) ↔ LabelPairsConnected (a+b) a b :=
  connectedOverFaces_iff_labels (p := a+b) (a := a) (b := b)

/-- With a prescribed face and fixed labels, residual facets can be joined
by one-site exchanges retaining both labels throughout the path. -/
theorem fixed_pair_connected {P F G : Finset (Site (a+b))}
    (hf : F ∈ residualFacets a b) (hg : G ∈ residualFacets a b)
    (hp : P ⊆ F) (hq : P ⊆ G) (he : labels F = labels G) :
    ReflTransGen (fun X Y => Pairs.Adj a b P X Y ∧ labels X = labels F ∧ labels Y = labels F)
      F G :=
  Pairs.fixed_pair_connected (p := a+b) (a := a) (b := b) hf hg hp hq he

/-- **The residual interval containing a face.** For positive ranks
its upper end is unique under connectivity of label pairs, interiority
of the positive contacts and the large interior link test. Its lower
end consists of the negative contacts of that same facet. -/
theorem unique_completion_of_labels (ha : 0 < a) (hb : 0 < b)
    (conn : LabelPairsConnected (a+b) a b)
    (hi : (residualGrid a b).PositiveInterior (residualFacets a b))
    (hl : (residualGrid a b).LargeLinkUnique (residualFacets a b) ((a+b)^2))
    {S : Finset (Site (a+b))} (hs : ∃ F ∈ residualFacets a b, S ⊆ F) :
    ∃! F, F ∈ residualFacets a b ∧ (residualGrid a b).negativeSites F ⊆ S ∧ S ⊆ F :=
  unique_completion ha hb (connected_iff_labels.mpr conn) (opposite_holds ha hb) hi hl hs

/-- The three tests for positive residual ranks suffice for the partition
in all ranks. At a zero rank the complex is a simplex. -/
theorem intervals_of_labels
    (conn : 0 < a → 0 < b → LabelPairsConnected (a+b) a b)
    (hi : 0 < a → 0 < b → (residualGrid a b).PositiveInterior (residualFacets a b))
    (hl : 0 < a → 0 < b →
      (residualGrid a b).LargeLinkUnique (residualFacets a b) ((a+b)^2)) :
    ResidualIntervals a b :=
  intervals_of_local (fun ha hb => connected_iff_labels.mpr (conn ha hb))
    opposite_holds hi hl

end Tours.Residual

end SymFun.HookRibbon.Circular
