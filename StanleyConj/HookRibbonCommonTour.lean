import StanleyConj.HookRibbonCommonGrid
import StanleyConj.HookRibbonTourShortestLinks
import StanleyConj.HookRibbonToursInteriority

/-!
# The two applications of common complements to the circular tours

Use the same rank criterion in both parts of the hook construction. For
the residual part we only seek a partition into Boolean intervals. For
the ordinary part the order of the tour gives a shelling. The sign
condition on shortest lines is independent of connectivity. See
`common_complement.md` at `91c3699`, §7, and `residual_tour.md` at
`559f43b`, §§4–5.
-/

namespace SymFun.HookRibbon.Circle

open Circular Circular.Tours

variable {a b : ℕ}

/-- For positive ranks the interval containing any given face is
unique under the two rank and sign conditions. Its lower end is
exactly the negative sites of its upper end. -/
theorem CommonRankCriterion.unique_completion (h : CommonRankCriterion)
    (ha : 0 < a) (hb : 0 < b)
    (short : (residualGrid a b).ShortestLineUnique (residualFacets a b) ((a+b)^2))
    {S : Finset (Site (a+b))} (hs : ∃ H ∈ residualFacets a b, S ⊆ H) :
    ∃! F, F ∈ residualFacets a b ∧ (residualGrid a b).negativeSites F ⊆ S ∧ S ⊆ F :=
  Residual.unique_completion_of_labels ha hb (h.labels (o := false) rfl)
    (Residual.positiveInterior ha hb) (Residual.largeLinkUnique_of_shortest short) hs

/-- For every residual face the tour selects the unique interval
whose upper end contains that face and whose negative contacts belong
to the face. This uses the two rank tests as a sufficient criterion
and the shortest-line sign condition in positive ranks. At the two
end ranks the complex is a simplex. -/
theorem CommonRankCriterion.residualIntervals (h : CommonRankCriterion)
    (short : 0 < a → 0 < b →
      (residualGrid a b).ShortestLineUnique (residualFacets a b) ((a+b)^2)) :
    ResidualIntervals a b :=
  Residual.intervals_of_connectivity_and_shortest (fun _ _ => h.labels (o := false) rfl) short

/-- For the ordinary size the two rank tests and the shortest-line
sign condition suffice for the full shelling. The sign condition is
needed only for positive ranks. -/
theorem CommonRankCriterion.circularShelling (h : CommonRankCriterion)
    (short : 0 < a → 0 < b →
      (Tours.grid a b).ShortestLineUnique (circularFacets a b) ((a+b+1)^2-1)) :
    CircularShelling a b :=
  circularShelling_of_connectivity_and_signs (fun _ _ => h.labels (o := true) rfl)
    (fun ha hb => largeLinkSigns_of_shortest (short ha hb))

end SymFun.HookRibbon.Circle
