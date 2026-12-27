import StanleyConj.HookRibbonResidualConnectivity
import StanleyConj.HookRibbonToursInteriorRepairs
import StanleyConj.HookRibbonToursTriangleShared

/-!
# The residual Boolean intervals cover every face

For the two positive ranks in `residual_tour.md` at `3424741`,
§§3–5, every negative contact admits a second repair. In particular
every face belongs to the interval of the first facet containing it.
For a partition it then suffices to prove uniqueness.
-/

namespace SymFun.HookRibbon.Circular.Tours.Residual

open Finset

variable {a b : ℕ} {S F : Finset (Site (a+b))} {x : Site (a+b)}

/-- **Lemma 3 for residual ranks.** Deleting any contact of two
nonfixed paths admits exactly one other facet. A same-label repair
works immediately. In a triangle exactly one alternative joins the
two cycles of the ridge. -/
theorem unique_nonfixed_repair (ha : 0 < a) (hb : 0 < b)
    (hf : F ∈ residualFacets a b) (hx : x ∈ F) (hn : NonfixedContact a b F x) :
    ∃! G, G ∈ residualFacets a b ∧ G ≠ F ∧ F.erase x ⊆ G :=
  unique_other_facet ha hb hf hx
    ((circuitRule ha hb).nonfixedShared (nonfixedRepairs_holds le_rfl) F hf x hx hn)

/-- **Interiority in Lemma 4.** The positive contacts of any residual
facet with both ranks positive are contained in no boundary ridge. -/
theorem positiveInterior (ha : 0 < a) (hb : 0 < b) :
    (residualGrid a b).PositiveInterior (residualFacets a b) :=
  positiveInterior_of_nonfixed ha hb
    ((circuitRule ha hb).nonfixedShared (nonfixedRepairs_holds le_rfl))

/-- **Coverage in §5.** For positive ranks every face belongs to a
Boolean interval from the negative contacts to the full facet.
Neither connectivity nor the sign test on large links is required. -/
theorem cover (ha : 0 < a) (hb : 0 < b) (hs : ∃ H ∈ residualFacets a b, S ⊆ H) :
    ∃ F ∈ residualFacets a b, (residualGrid a b).negativeSites F ⊆ S ∧ S ⊆ F :=
  cover_of_interior ha hb (positiveInterior ha hb) hs

/-- **Residual partition with the two remaining uniqueness tests.**
When both ranks are positive we require connectivity between pairs
of labels over each face and the sign test on large interior links
two sites short of a facet. At a zero rank the complex is a simplex. -/
theorem intervals_of_connectivity_and_signs
    (conn : 0 < a → 0 < b → LabelPairsConnected (a+b) a b)
    (hl : 0 < a → 0 < b →
      (residualGrid a b).LargeLinkUnique (residualFacets a b) ((a+b)^2)) :
    ResidualIntervals a b :=
  intervals_of_labels conn positiveInterior hl

end SymFun.HookRibbon.Circular.Tours.Residual
