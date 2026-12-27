import StanleyConj.HookRibbonLargeLinkActive
import StanleyConj.HookRibbonTourShortestLinks

/-!
# The shortest-line interface on the two grids

The minimum test of `HookRibbonTourShortestLinks` implies the
two distinct changes and the active bound of GPT Astra 6.3, *Integral
mixed differences for every hook by a shelling of the circular complex*,
`mixed_hook_tours.md` at `6a9e64d`, §6. The argument also applies to
*A Boolean interval partition of the residual circular complex*,
`residual_tour.md` at `559f43b`, §5 (unpublished).
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset

variable {p a b d : ℕ} {T : Finset (Site p)} {s : Bool}

/-- The hypotheses of the actual shortest-link test imply the grid
hypotheses, with the two ranks exchanged on the second side. The
zero-size case has no vertex. -/
theorem shortGrid_of_shortest (pure : ∀ F ∈ pairedFacets p a b, F.card = d)
    (ht : T.card + 2 = d) (hi : Interior (pairedFacets p a b) T)
    (hv : 5 ≤ (vertices (pairedFacets p a b) T).card)
    (line : ∀ x ∈ vertices (pairedFacets p a b) T, side x = s)
    (short : shortestLine (lineSupport T s)) :
    ShortGrid (pairedFacets p a b) T s (if s then b else a) (if s then a else b) := by
  have ne := card_pos.mp (show 0 < (vertices (pairedFacets p a b) T).card by omega)
  cases p with
  | zero =>
    obtain ⟨x,_⟩ := ne
    have := entry_bound T x false
    omega
  | succ n => exact shortGrid_of_minimum short line pure ht hi ne

/-- **Two changes at the shortest-link endpoint.** In particular a
constant label on all completions of such a face is impossible, for
either convention on ranks. -/
theorem shortestLine_changes (pure : ∀ F ∈ pairedFacets p a b, F.card = d)
    (ht : T.card + 2 = d) (hi : Interior (pairedFacets p a b) T)
    (hv : 5 ≤ (vertices (pairedFacets p a b) T).card)
    (line : ∀ x ∈ vertices (pairedFacets p a b) T, side x = s)
    (short : shortestLine (lineSupport T s)) :
    ∃ x y, x ≠ y ∧ LabelChange (pairedFacets p a b) T s x ∧ LabelChange (pairedFacets p a b) T s y :=
  (shortGrid_of_shortest pure ht hi hv line short).changes

/-- In the ordinary shortest-line test four to six chords of the
original extended matching meet another chord. -/
theorem ordinary_active_bounds {R : Finset (Site (a+b+1))}
    (ht : R.card + 2 = (a+b+1)^2-1) (hi : Interior (circularFacets a b) R)
    (hv : 5 ≤ (vertices (circularFacets a b) R).card)
    (line : ∀ x ∈ vertices (circularFacets a b) R, side x = s)
    (short : shortestLine (lineSupport R s)) :
    4 ≤ (active R s (if s then b else a)).card ∧ (active R s (if s then b else a)).card ≤ 6 :=
  (shortGrid_of_shortest (a := a) (b := b) (fun _ h => card_facet h) ht hi hv line short).bounds

/-- In the residual shortest-line test the same bound holds, even
when the two extra positions are partners. -/
theorem residual_active_bounds {R : Finset (Site (a+b))}
    (ht : R.card + 2 = (a+b)^2) (hi : Interior (residualFacets a b) R)
    (hv : 5 ≤ (vertices (residualFacets a b) R).card)
    (line : ∀ x ∈ vertices (residualFacets a b) R, side x = s)
    (short : shortestLine (lineSupport R s)) :
    4 ≤ (active R s (if s then b else a)).card ∧ (active R s (if s then b else a)).card ≤ 6 :=
  (shortGrid_of_shortest (a := a) (b := b) (fun _ h => residual_card h) ht hi hv line short).bounds

end SymFun.HookRibbon.Circular.Tours.LargeLink
