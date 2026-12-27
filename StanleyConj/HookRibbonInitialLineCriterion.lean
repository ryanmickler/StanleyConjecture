import StanleyConj.HookRibbonInitialRectangleLimit
import StanleyConj.HookRibbonInitialCommonSources

/-!
# Reduction of facet exclusion to two one-line assertions

Codex, `bdd_circular_facets.md` §§2–5 and `bdd_circular_loops.md` §5, at
52e4bc7 (unpublished). The two rectangle assertions below are required
only on the first orientation. Neither uses a monomial order or a matching
orbit. They are proved as `rectangleDiagonal_holds`
(`HookRibbonInitialRectangleDiagonal`) and `rectangleComparison_holds`
(`HookRibbonInitialCornerComparison`).
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial

variable {p r s a b : ℕ} {pos : Bool} {S : Finset (LSite p)}

/-- The diagonal inclusion of §2 for the simultaneous upper bounds,
restricted to one support in its local indexing. -/
def RectangleDiagonal (S : Finset (LSite p)) : Prop :=
  sitePlane true S ⊆ weightLimit diagonalCost (lineUpper true S)

/-- The comparison with the family in (5). This asks for containment in
a Zariski closure of explicit matrix products before any endpoint
scaling, at the exact rectangle ranks. Proved for every face of a line as
`rectangleComparison_holds`. -/
def RectangleComparison (S : Finset (LSite p)) : Prop :=
  lineExact true S ⊆ zeroLocus ℂ (vanishingIdeal ℂ (endpointFamily true S))

/-- Diagonal inclusion for the explicit endpoint family in either
orientation follows from the two positive-line rectangle assertions. -/
theorem endpointFamily_diagonal (pos : Bool) (hd : RectangleDiagonal S)
    (hc : RectangleComparison S) :
    sitePlane pos S ⊆ weightLimit diagonalCost (endpointFamily pos S) := by
  have hp : sitePlane true S ⊆ weightLimit diagonalCost (endpointFamily true S) := by
    intro x hx f hf n hn
    exact lineExact_diagonal hd hx f (mem_vanishingIdeal_iff.mpr fun _ hy =>
      mem_zeroLocus_iff.mp (hc hy) f hf) n hn
  cases pos
  · have h := diagonal_inclusion_flip (pos := true) (S := S) hp
    rw [Bool.not_true] at h
    exact h
  · exact hp

/-- **One-line reduction.** For either orientation it suffices to
prove the simultaneous diagonal inclusion and the rank comparison
with (5) in the same local indexing. -/
theorem lineOrbitStandard_of_rectangles (pos : Bool)
    (hd : ∀ S ∈ supports p r s, RectangleDiagonal S)
    (hc : ∀ S ∈ supports p r s, RectangleComparison S) :
    LineOrbitStandard p r s pos := by
  apply lineOrbitStandard_of_limits
  intro S hs
  refine ⟨endpointFamily pos S,fun D => ?_,endpointFamily_diagonal pos (hd S hs) (hc S hs)⟩
  exact endpointFamily_subset_weightLimit (mem_filter.mp hs).2 (endpointScale_strictMono D)

/-- **Upper bound on the circular initial ideal.** It suffices to
check the two local rectangle assertions at the two rank pairs and
construct the signed path completion only for different sources. -/
theorem excludeFacetPowers_of_rectangles
    (hp : ∀ S ∈ supports (a+b+1) a b, ∀ T ∈ supports (a+b+1) b a,
      compatible (a+b+1) (label S) (label T) = true → ¬ CommonSources S T →
      PathCompletion (a+b+1) (label S) (label T))
    (hd : ∀ S ∈ supports (a+b+1) a b ∪ supports (a+b+1) b a, RectangleDiagonal S)
    (hc : ∀ S ∈ supports (a+b+1) a b ∪ supports (a+b+1) b a, RectangleComparison S) :
    ExcludeFacetPowers a b :=
  excludeFacetPowers_of_remaining_paths hp
    (lineOrbitStandard_of_rectangles true (fun S hs => hd S (mem_union_left _ hs))
      (fun S hs => hc S (mem_union_left _ hs)))
    (lineOrbitStandard_of_rectangles false (fun S hs => hd S (mem_union_right _ hs))
      (fun S hs => hc S (mem_union_right _ hs)))

/-- A direct special case without any rectangle assumption. Every
monomial supported on sites already allowed by the stack is standard
on the matching orbit. This includes arbitrary powers and mixtures
of these sites, for either orientation. -/
theorem standardAt_of_stackAllowed (hs : LineFace a b S) {d : NCoord p →₀ ℕ}
    (ha : ∀ e ∈ lineSupport pos d, StackAllowed S e.col e.src e.tgt) :
    StandardAt (chainOrder p) (matchingOrbit p pos (label S)) (linePart pos d) := by
  let T := lineSupport pos d
  have hp : sitePlane pos T ⊆ matchingClosure p pos (label S) := by
    intro x hx
    have hm : StackSparse S (localBlocks pos x) := by
      intro t i j he
      have hmem : lineEntry pos t i j ∈ T.image (lineCoord pos) := by
        by_contra hn
        exact he (hx _ hn)
      obtain ⟨e,he',heq⟩ := mem_image.mp hmem
      have hv : i.val+t.toNat ≤ j.val := by
        rw [← lineEntry_on_iff pos,← heq,lineCoord]
        have h (z : Site p) : coordSite (siteCoord z) = z := siteEquiv.left_inv _
        rw [h]
        cases pos <;> rfl
      have he'' : e = (⟨(t,i,j),hv⟩ : LSite p) := by
        apply lineCoord_injective pos
        rw [heq]
        exact lineEntry_site pos ⟨(t,i,j),hv⟩
      rw [he''] at he'
      exact ha _ he'
    obtain ⟨y,hy,hh⟩ := hm.inMatching pos hs
    rwa [← localBlocks_injective pos hh]
  intro f hf hn he
  apply (chainOrder p).coeff_degree_ne_zero_iff.mpr hn
  rw [he]
  have hc : f ∈ vanishingIdeal ℂ (matchingClosure p pos (label S)) :=
    mem_vanishingIdeal_iff.mpr fun _ hx => mem_zeroLocus_iff.mp hx _ hf
  refine coeff_eq_zero_on_plane (fun c => c ∈ T.image (lineCoord pos)) ?_ hc
    (fun _ h => linePart_support_subset (S := T) (Subset.refl _) h)
  intro z
  exact hp fun _ h => ite_eq_right h

end SymFun.HookRibbon.Circular
