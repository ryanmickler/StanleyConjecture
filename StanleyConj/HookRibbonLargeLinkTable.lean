import StanleyConj.HookRibbonLargeLinkDisk

/-!
# The bounded one-disk check for both tours

In GPT Astra 6.3, *Integral mixed differences for every hook by a shelling of
the circular complex*, `mixed_hook_tours.md` at `6a9e64d`, §6, Theorem 7, the
last table counts positive pairs only when the resulting link is a cycle.
Here the kernel verifies **at most one** for every planar return and every
cut, with no cycle test. This suffices also for *A Boolean interval partition
of the residual circular complex*, `residual_tour.md` at `8709e14`, §5.

We first discard permutations by the necessary length of a planar target.
In particular no six-chord word passing the connectivity tests has the
required length. All finite proofs use kernel reduction.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink.Disk

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The planar length test and the rooted sign check for a given disk size
and colour order. -/
def verified (n h : ℕ) : Bool :=
  checkLengths n h && (inputs n h).all (checkWord n h)

/-- The bounded check on 4 arcs with X first. -/
private theorem check40 : verified 4 0 = true := by decide +kernel

/-- The bounded check on 4 arcs with Y first. -/
private theorem check41 : verified 4 1 = true := by decide +kernel

/-- The bounded check on 5 arcs with X first. -/
private theorem check50 : verified 5 0 = true := by decide +kernel

/-- The bounded check on 5 arcs with Y first. -/
private theorem check51 : verified 5 1 = true := by decide +kernel

/-- The bounded check on 6 arcs with X first. -/
private theorem check60 : verified 6 0 = true := by decide +kernel

/-- The bounded check on 6 arcs with Y first. -/
private theorem check61 : verified 6 1 = true := by decide +kernel

/-- Every size and colour order in the connected case of Theorem 7 passes
the finite test. The bound concerns active chords, with no bound on ranks. -/
theorem verified_of_bounds {n h : ℕ} (lo : 4 ≤ n) (hi : n ≤ 6) (hh : h ≤ 1) :
    verified n h = true := by
  rcases (show n = 4 ∨ n = 5 ∨ n = 6 by omega) with rfl | rfl | rfl <;>
    rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
  · exact check40
  · exact check41
  · exact check50
  · exact check51
  · exact check60
  · exact check61

end SymFun.HookRibbon.Circular.Tours.LargeLink.Disk
