import StanleyConj.HookRibbonResidualComplete
import StanleyConj.HookRibbonToursCircuits

/-!
# The residual circuit theorem and the interval criterion

For the residual complex of `residual_tour.md` at `3424741`, §2, this
module proves in positive ranks that the tour is complete, which gives
the two endpoints of each interval. It then deduces the partition of the
faces from the exchange, connectivity and link results of §§3–5, which
are hypotheses here. If either rank is zero the partition needs no
hypothesis. The partition in all ranks is `residualIntervals_holds` in
`HookRibbonIntervalPartitions`.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours.Residual

open Finset Shelling

variable {a b : ℕ}

/-- **The residual tour visits each input once.** At every positive
rank split, the fixed blanks and the physical paths satisfy the two
exit rules. The extra contacts change the sign of the joined grids
and the new blank rule changes it back, forcing a single circuit. -/
theorem complete_of_facet (ha : 0 < a) (hb : 0 < b)
    {F : Finset (Site (a+b))} (hf : F ∈ residualFacets a b) :
    (residualGrid a b).Complete F :=
  complete_of_lineExits ha hb (lineExits_residual a b) (lineExits_general _ _ _) hf

/-- The outgoing positions determine a residual facet uniquely.
This provides the proposed total order before any exchanges are proved. -/
theorem key_injOn (ha : 0 < a) (hb : 0 < b) :
    Set.InjOn (residualGrid a b).key (residualFacets a b) :=
  (residualGrid a b).key_injOn (fun _ h => complete_of_facet ha hb h)

/-- **Facet containing a prescribed face.** Given the local tests in
§§3–5, among all facets containing `S` there is exactly one for which
every contact outside `S` is positive. This states the interval rule
without introducing an enumeration of facets in its conclusion. -/
theorem unique_completion (ha : 0 < a) (hb : 0 < b)
    (conn : Machine.ConnectedOverFaces (residualFacets a b))
    (opp : (residualGrid a b).Opposite (residualFacets a b))
    (hi : (residualGrid a b).PositiveInterior (residualFacets a b))
    (hl : (residualGrid a b).LargeLinkUnique (residualFacets a b) ((a+b)^2))
    {S : Finset (Site (a+b))} (hs : ∃ F ∈ residualFacets a b, S ⊆ F) :
    ∃! F, F ∈ residualFacets a b ∧ (residualGrid a b).negativeSites F ⊆ S ∧ S ⊆ F := by
  obtain ⟨n,f,hf,_,part⟩ := residualTour_intervals conn
    (fun _ h => complete_of_facet ha hb h) opp hi hl
  rw [← hf] at hs ⊢
  obtain ⟨F,hF,t⟩ := hs
  obtain ⟨i,_,rfl⟩ := mem_image.mp hF
  obtain ⟨k,hk,hu⟩ := part.2 S (mem_faces.mpr ⟨i,t⟩)
  refine ⟨f k, ⟨mem_image_of_mem f (mem_univ _), hk⟩, ?_⟩
  rintro G ⟨hG, h⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp hG
  exact congrArg f (hu _ h)

/-- **Interval criterion in all residual ranks.** Only opposite signs
at shared ridges, interiority, connectivity over faces and uniqueness on
large interior links need to be supplied for positive ranks. No
hypothesis on the traversal, the endpoint cases or small links remains. -/
theorem intervals_of_local
    (conn : 0 < a → 0 < b → Machine.ConnectedOverFaces (residualFacets a b))
    (opp : 0 < a → 0 < b → (residualGrid a b).Opposite (residualFacets a b))
    (hi : 0 < a → 0 < b → (residualGrid a b).PositiveInterior (residualFacets a b))
    (hl : 0 < a → 0 < b →
      (residualGrid a b).LargeLinkUnique (residualFacets a b) ((a+b)^2)) :
    ResidualIntervals a b := by
  by_cases hz : a = 0 ∨ b = 0
  · exact residualIntervals_of_zero hz
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  obtain ⟨n,f,hf,_,part⟩ := residualTour_intervals (conn ha hb)
    (fun _ h => complete_of_facet ha hb h) (opp ha hb) (hi ha hb) (hl ha hb)
  exact ⟨n, f, _, hf, part⟩

end SymFun.HookRibbon.Circular.Tours.Residual
