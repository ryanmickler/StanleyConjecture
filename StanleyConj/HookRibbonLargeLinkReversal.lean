import StanleyConj.HookRibbonLargeLinkGluing

/-!
# Reversal and uniqueness for split large links in both complexes

This proves the split case of Theorem 7, §6 of GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the
circular complex*, `mixed_hook_tours.md` at `6a9e64d`, and §5 of
*A Boolean interval partition of the residual circular complex*,
`residual_tour.md` at `559f43b` (unpublished). In both complexes the
reversal follows from comparison sums on the two actual boundaries.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset

variable {p a b D : ℕ} {d : Bool → ℕ → Bool × ℕ}

/-- Reversal for the common first return of a split face. The two
orders come from the three comparisons on each line. The physical
rule and a single extra connection suffice to glue the boundaries. -/
theorem SplitReturn.reversal {T : Finset (Site p)}
    (A : SplitReturn (pairedFacets p a b) T d)
    (pure : ∀ F ∈ pairedFacets p a b, F.card = D) (ht : T.card + 2 = D)
    (ha : a < p) (hb : b < p) (rule : CircuitRule p a b d) (extra : SplitReturn.Extra p a b d) :
    ∃ k, A.exterior = Hexagon.reflect k := by
  let L : Triple T false a b := A.triple pure ht false
  let R : Triple T true b a := A.triple pure ht true
  have l : A.Aligned L := fun i => A.names.tail (false,i)
  have r : A.Aligned R := fun i => A.names.tail (true,i)
  exact (A.glued L R l r ha hb rule.1 extra).reflect_eq A.between A.bijective.1
    (A.diameter_order L) (A.diameter_order R)

/-- The ordinary false extra output closes directly on its own input. -/
theorem ordinary_extra (a b : ℕ) : SplitReturn.Extra (a+b+1) a b (connect a b) := by
  left
  simp [connect,nextBlank]
  omega

/-- The residual true extra output goes directly to the false extra input. -/
theorem residual_extra (a b : ℕ) : SplitReturn.Extra (a+b) a b (residualConnect a b) := by
  right
  simp [residualConnect,residualNextBlank]

/-- Every large ordinary interior link split across the two lines has
a two-disk presentation, with no hypothesis on the exterior. -/
theorem ordinary_split {T : Finset (Site (a+b+1))}
    (ht : T.card + 2 = (a+b+1)^2 - 1) (hi : Interior (circularFacets a b) T)
    (hv : 5 ≤ (vertices (circularFacets a b) T).card) (sp : Split (circularFacets a b) T) :
    Nonempty (TwoDisks (grid a b) (circularFacets a b) T) := by
  obtain ⟨A⟩ := ordinary_split_return ht hi hv sp
  exact ordinary_twoDisks A (SplitReturn.reversal A (fun _ h => card_facet h) ht
    (by omega) (by omega) (circuitRule a b) (ordinary_extra a b))

/-- Every large residual interior link split across the two lines has
a two-disk presentation. At an endpoint rank no such link exists. -/
theorem residual_split {T : Finset (Site (a+b))}
    (ht : T.card + 2 = (a+b)^2) (hi : Interior (residualFacets a b) T)
    (hv : 5 ≤ (vertices (residualFacets a b) T).card) (sp : Split (residualFacets a b) T) :
    Nonempty (TwoDisks (residualGrid a b) (residualFacets a b) T) := by
  by_cases hz : a = 0 ∨ b = 0
  · exact (residual_no_large_of_zero hz ht hi hv).elim
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  obtain ⟨A⟩ := residual_split_return ha hb ht hi hv sp
  exact residual_twoDisks ha hb A (SplitReturn.reversal A (fun _ h => residual_card h) ht
    (by omega) (by omega) (Residual.circuitRule ha hb) (residual_extra a b))


/-- The ordinary large-link sign test on every split face, in all ranks. -/
theorem ordinary_split_unique {T F G : Finset (Site (a+b+1))}
    (ht : T.card + 2 = (a+b+1)^2 - 1) (hi : Interior (circularFacets a b) T)
    (hv : 5 ≤ (vertices (circularFacets a b) T).card) (sp : Split (circularFacets a b) T)
    (hf : F ∈ circularFacets a b) (hg : G ∈ circularFacets a b)
    (pf : (grid a b).PositiveOver T F) (pg : (grid a b).PositiveOver T G) : F = G := by
  obtain ⟨B⟩ := ordinary_split ht hi hv sp
  exact B.unique (fun _ h => card_facet h) ht hi (opposite_holds a b) hv hf hg pf pg

/-- The residual large-link sign test on every split face, in all ranks. -/
theorem residual_split_unique {T F G : Finset (Site (a+b))}
    (ht : T.card + 2 = (a+b)^2) (hi : Interior (residualFacets a b) T)
    (hv : 5 ≤ (vertices (residualFacets a b) T).card) (sp : Split (residualFacets a b) T)
    (hf : F ∈ residualFacets a b) (hg : G ∈ residualFacets a b)
    (pf : (residualGrid a b).PositiveOver T F) (pg : (residualGrid a b).PositiveOver T G) :
    F = G := by
  by_cases hz : a = 0 ∨ b = 0
  · exact (residual_no_large_of_zero hz ht hi hv).elim
  obtain ⟨B⟩ := residual_split ht hi hv sp
  exact B.unique (fun _ h => residual_card h) ht hi (Residual.opposite_holds (by omega) (by omega))
    hv hf hg pf pg

end SymFun.HookRibbon.Circular.Tours.LargeLink
