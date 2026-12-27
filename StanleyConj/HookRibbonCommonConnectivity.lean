import StanleyConj.HookRibbonCommonComplement
import StanleyConj.HookRibbonCommonTour

/-!
# Connectivity of both circular complexes over every face

Proposition 7 of `bdd_circular_subwords.md` at `52e4bc7`, §6, and Lemma 6
of `residual_tour.md` at `559f43b`, §4. Apply the common-complement
theorem on the extended circle. `HookRibbonIntervalPartitions` combines
this with the sign test on shortest one-line links to obtain the ordinary
shelling and the residual interval partition.
-/

namespace SymFun.HookRibbon.Circle

open Circular Circular.Connected

variable {p a b : ℕ} {o : Bool}

/-- **Proposition 7, second assertion.** For either rank convention,
any two compatible pairs of labels over the prescribed sites can
be joined by label changes witnessed by one-site exchanges. -/
theorem prop7_second_holds (hp : p = a+b+o.toNat) : LabelPairsConnected p a b :=
  commonRankCriterion_holds.labels hp

/-- Any two actual facets containing a given face are joined by a
path of ridge exchanges retaining that face. This holds in all ranks
for both sizes, even if one of the two ranks is zero. -/
theorem connectedOverFaces_holds (hp : p = a+b+o.toNat) :
    Tours.Machine.ConnectedOverFaces (Pairs.facets p a b) :=
  connected_of_gridCommonPartner hp (commonRankCriterion_holds.grid hp)

end SymFun.HookRibbon.Circle

namespace SymFun.HookRibbon.Circular

open _root_.SymFun.HookRibbon.Circle Tours

variable {a b : ℕ}

/-- The ordinary circular complex has connected links in the
ridge graph for every pair of ranks. -/
theorem circularConnected_holds (a b : ℕ) : CircularConnected a b :=
  connectedOverFaces_holds (o := true) (a := a) (b := b) rfl

/-- **Ordinary shelling from the shortest-line test.** The test
is required only for positive ranks and only on large interior
links with all additions on one line. -/
theorem circularShelling_of_shortest
    (short : 0 < a → 0 < b →
      (grid a b).ShortestLineUnique (circularFacets a b) ((a+b+1)^2-1)) :
    CircularShelling a b :=
  commonRankCriterion_holds.circularShelling short

namespace Tours.Residual

/-- **Lemma 6.** For every residual face, the facets above it
are connected by exchanges preserving the face. -/
theorem connectedOverFaces (a b : ℕ) : Machine.ConnectedOverFaces (residualFacets a b) :=
  connectedOverFaces_holds (o := false) (a := a) (b := b) rfl

/-- For positive ranks the interval containing a face has a unique
upper facet under the shortest-line sign condition. Its lower end
is the set of negative contacts of that facet. -/
theorem unique_completion_of_shortest (ha : 0 < a) (hb : 0 < b)
    (short : (residualGrid a b).ShortestLineUnique (residualFacets a b) ((a+b)^2))
    {S : Finset (Site (a+b))} (hs : ∃ H ∈ residualFacets a b, S ⊆ H) :
    ∃! F, F ∈ residualFacets a b ∧ (residualGrid a b).negativeSites F ⊆ S ∧ S ⊆ F :=
  commonRankCriterion_holds.unique_completion ha hb short hs

/-- **Residual Boolean intervals from the shortest-line test.**
All ranks are included. If a rank vanishes the complex is a
simplex, so no sign test is needed. -/
theorem intervals_of_shortest
    (short : 0 < a → 0 < b →
      (residualGrid a b).ShortestLineUnique (residualFacets a b) ((a+b)^2)) :
    ResidualIntervals a b :=
  commonRankCriterion_holds.residualIntervals short

end Tours.Residual

end SymFun.HookRibbon.Circular
