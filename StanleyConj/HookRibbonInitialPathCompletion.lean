import StanleyConj.HookRibbonInitialPathRead
import StanleyConj.HookRibbonInitialLineCriterion

/-!
# Unconditional matching lifts for the circular complex

Codex, `bdd_circular_loops.md` §5 (6)–(8) and `bdd_circular_facets.md`
§§4–5, commit 52e4bc7 (unpublished). An algebraic filtered correction
constructs the signed differential. The second extra blank supplies its
unbalanced cut. This removes the coupled path input to the geometric
upper bound in every rank.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Tours Matrix

variable {a b : ℕ} {S T : Finset (LSite (a+b+1))}

/-- Reading an allowed differential on the ordered slots gives the
exact signs on both matchings, and strictly higher costs elsewhere. -/
theorem matchingEntries_of_overlay
    (hs : S ∈ supports (a+b+1) a b) (ht : T ∈ supports (a+b+1) b a)
    (P : PathSlots a b (label S) (label T)) (h : ℕ → ℤ)
    (hh : ∀ s x y, pathArc S T s x y →
      h (pathPos true x) - h (pathPos true y) = (pathPos s x : ℤ) - pathPos s y)
    {D : Matrix (Blank (a+b+1)) (Blank (a+b+1)) ℂ}
    (hd : (overlayDiagram hs ht P h hh).Allowed D) :
    MatchingEntries (label S) (label T) h (pathRead D) := by
  constructor
  · intro c hc
    have he := (matchedArrow_iff_pathArc c).mp hc
    constructor
    · rw [heightChange,← path_endpoints]
      exact (hh _ _ _ he).trans (path_length c)
    · rw [signedMatching_apply,ite_eq_left hc]
      exact hd.fixed he
  · intro c hc hne
    let s := sitePos (coordSite c)
    have hn := mt (matchedArrow_iff_pathArc (S := S) (T := T) c).mpr hc
    have hpos := hd.positive (i := pathTo c) (j := pathFrom c) hne s hn
    change 0 < h (pathPos true (pathTo c)) - h (pathPos true (pathFrom c)) -
      ((pathPos s (pathTo c) : ℤ) - pathPos s (pathFrom c)) at hpos
    rw [heightChange,← path_endpoints]
    exact (path_length c).symm.trans_lt (sub_pos.mp hpos)

/-- **The two-path completion, all ranks.** The compatibility test
and the ordinary support sizes suffice, including when the two
physical source sets are different. -/
theorem pathCompletion_holds
    (hs : S ∈ supports (a+b+1) a b) (ht : T ∈ supports (a+b+1) b a)
    (hc : compatible (a+b+1) (label S) (label T) = true) :
    PathCompletion (a+b+1) (label S) (label T) := by
  obtain ⟨P⟩ := pathSlots_nonempty hs ht hc
  obtain ⟨h,hh⟩ := pathArc_potential hc
  obtain ⟨D,hd,hz⟩ := (overlayDiagram hs ht P h hh).solve
  obtain ⟨h₁,h₂⟩ := pathRead_products (fun _ _ he => hd.odd he) hz
  exact ⟨h,pathRead D,matchingEntries_of_overlay hs ht P h hh hd,h₁,h₂,
    pathRead_unbalanced P hc fun _ _ he => hd.closed he⟩

/-- All compatible label pairs have polynomial least-distance lifts. -/
theorem matchingLifts_holds (a b : ℕ) : MatchingLifts a b :=
  fun _ hs _ ht hc => (pathCompletion_holds hs ht hc).lift hs

/-- The two independently scaled triangular orbits lie in the
least-distance degeneration for every compatible pair. -/
theorem compatible_orbits
    (hs : S ∈ supports (a+b+1) a b) (ht : T ∈ supports (a+b+1) b a)
    (hc : compatible (a+b+1) (label S) (label T) = true)
    (x) (hx : x ∈ matchingOrbit (a+b+1) true (label S))
    (y) (hy : y ∈ matchingOrbit (a+b+1) false (label T)) :
    DistanceLift a b (linePair x y) :=
  (matchingLifts_holds a b S hs T ht hc).matching_orbits hc x hx y hy

/-- **Facet exclusion from just the two rectangle inputs.** Neither
input couples the two supports. Both are stated in the original local
indexing and applied at both rank pairs. -/
theorem excludeFacetPowers_of_rectangle_tests
    (hd : ∀ S ∈ supports (a+b+1) a b ∪ supports (a+b+1) b a, RectangleDiagonal S)
    (hc : ∀ S ∈ supports (a+b+1) a b ∪ supports (a+b+1) b a, RectangleComparison S) :
    ExcludeFacetPowers a b :=
  excludeFacetPowers_of_rectangles (fun _ hs _ ht h _ => pathCompletion_holds hs ht h) hd hc

end SymFun.HookRibbon.Circular
