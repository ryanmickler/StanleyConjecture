import StanleyConj.HookRibbonSmallTestCheck

/-!
# Kernel checks on four to six active names

In §6, Theorem 7, of *Integral mixed differences for every hook by a
shelling of the circular complex* (`mixed_hook_tours.md` at `6a9e64d`,
unpublished), the finite table uses connected diagrams and canonical
words. Here we check the directed comparison criterion directly, even
for disconnected diagrams with no isolates. The only filters are those
proved necessary in the reduction to this check.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink.Small

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- Checking a prefix and the remaining suffix covers the entire list.
This limits each six-name kernel reduction to sixty input permutations. -/
private theorem splitCheck {w : List (List ℕ)} {p : List ℕ → Bool}
    (left : (w.take 60).all p = true) (right : (w.drop 60).all p = true) :
    w.all p = true := by
  have eq := congrArg (fun l => l.all p) (List.take_append_drop 60 w)
  simpa only [List.all_append,left,right,Bool.true_and] using eq.symm

/-- Four names with X first. -/
private theorem check40 : check 4 0 = true := by decide +kernel

/-- Four names with Y first. -/
private theorem check41 : check 4 1 = true := by decide +kernel

/-- Five names with X first. -/
private theorem check50 : check 5 0 = true := by decide +kernel

/-- Five names with Y first. -/
private theorem check51 : check 5 1 = true := by decide +kernel

/-- Six names with X first. Each prefix has its own kernel proof. -/
private theorem check60 : check 6 0 = true := by
  unfold check
  iterate 11
    apply splitCheck
    · decide +kernel
  decide +kernel

/-- Six names with Y first. Each prefix has its own kernel proof. -/
private theorem check61 : check 6 1 = true := by
  unfold check
  iterate 11
    apply splitCheck
    · decide +kernel
  decide +kernel

/-- All sizes and both initial colours admitted by the active disk test
pass the directed comparison check. -/
theorem check_of_bounds {n h : ℕ} (lo : 4 ≤ n) (hi : n ≤ 6) (flag : h ≤ 1) :
    check n h = true := by
  rcases (show n = 4 ∨ n = 5 ∨ n = 6 by omega) with rfl | rfl | rfl <;>
    rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
  · exact check40
  · exact check41
  · exact check50
  · exact check51
  · exact check60
  · exact check61

end SymFun.HookRibbon.Circular.Tours.LargeLink.Small
