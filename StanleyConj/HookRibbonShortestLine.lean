import StanleyConj.HookRibbonLargeLinkTriangles
import StanleyConj.HookRibbonSmallTest
import StanleyConj.HookRibbonPlanarRule

/-!
# Shortest one-line links in the two circular complexes

The sign test in GPT Astra 6.3, *Integral mixed differences for every
hook by a shelling of the circular complex*, §6, Theorem 7
(`mixed_hook_tours.md` at `6a9e64d`), and *A Boolean interval partition
of the residual circular complex*, §5 (`residual_tour.md` at `559f43b`).
Both notes are unpublished.

The full exterior is planar before restricting to the active inputs.
For a connected active graph the bounded alternating comparison test
applies. For two components the comparison test uses two triangles.
In both cases two positive completions must agree. The reduction from
general large links also treats split links and nonminimal lines.

The argument is outlined in `notes/hook_family/circular_complex.md`, §5.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

/-- At ordinary size, a large interior link two sites short of a facet
has at most one positive completion if all additions are on one line
and its word is shortest. This includes the two end ranks. -/
theorem ordinary_shortest_holds (a b : ℕ) :
    (grid a b).ShortestLineUnique (circularFacets a b) ((a+b+1)^2-1) :=
  ordinary_shortest_of_tests (ordinary_planarRule a b) smallTest_holds triangleTest_holds

/-- The residual shortest-line sign test holds in all ranks. Only
positive ranks need the planar return calculation, since at either
zero rank there are no large links. -/
theorem residual_shortest_holds (a b : ℕ) :
    (residualGrid a b).ShortestLineUnique (residualFacets a b) ((a+b)^2) :=
  residual_shortest_of_tests residual_planarRule smallTest_holds triangleTest_holds

end SymFun.HookRibbon.Circular.Tours.LargeLink

namespace SymFun.HookRibbon.Circular.Tours

/-- Among the ordinary completions of an interior face two sites
short with at least five link vertices, at most one has both new
contacts positive. The additions may lie on different lines. -/
theorem largeLinkSigns_holds (a b : ℕ) : LargeLinkSigns a b :=
  largeLinkSigns_of_shortest (LargeLink.ordinary_shortest_holds a b)

end SymFun.HookRibbon.Circular.Tours

namespace SymFun.HookRibbon.Circular.Tours.Residual

/-- The large interior link sign test for the residual tour, with
no condition on the ranks or on the lines of the two additions. -/
theorem largeLinkUnique_holds (a b : ℕ) :
    (residualGrid a b).LargeLinkUnique (residualFacets a b) ((a+b)^2) :=
  largeLinkUnique_of_shortest (LargeLink.residual_shortest_holds a b)

end SymFun.HookRibbon.Circular.Tours.Residual
