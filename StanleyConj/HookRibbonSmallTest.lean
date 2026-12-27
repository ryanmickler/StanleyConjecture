import StanleyConj.HookRibbonSmallTestSound
import StanleyConj.HookRibbonSmallTestTable

/-!
# Directed comparison overlap on four to six active chords

For the one-disk case in §6, Theorem 7, of GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the circular
complex* (unpublished `mixed_hook_tours.md` at `6a9e64d`), the finite test
uses a cut independent of both switches. It covers either initial colour
and every root. No assumption about the degrees of the link is needed.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

/-- For every diagram and planar exterior in `SmallTest`, two legal
patterns that win from the same root share an ordered comparison.
This proves the bounded input for the connected active disk in either
rank convention. -/
theorem smallTest_holds : SmallTest := by
  intro n h lo hi flag w r hw hr cross pl root cut
  exact Small.sound flag (Small.check_of_bounds lo hi flag) hw hr cross pl cut

end SymFun.HookRibbon.Circular.Tours.LargeLink
