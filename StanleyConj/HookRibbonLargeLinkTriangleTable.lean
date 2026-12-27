import StanleyConj.HookRibbonLargeLinkQuarter

/-!
# Two positive choices on a pair of directed triangles

The single-line argument uses the orientations in §6 of GPT Astra
6.3, *Integral mixed differences for every hook by a shelling of the
circular complex*, `mixed_hook_tours.md` at `6a9e64d` (unpublished).
Start each triangle at the first candidate's switch. A second
candidate with neither switch in common must fail either its
visit test or a cyclic order comparison. This version needs no
hypothesis that all repairs are available.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink.Hexagon

open Boundary

/-- The comparison of two successive outputs of the second
triangle and an output of the first triangle. -/
def MixedTurns (r : Input → Input) : Prop :=
  ∀ i j : Fin 3, (r (true,i)).1 = false → (r (true,Hexagon.next i)).1 = false →
    (r (false,j)).1 = true →
    turn (pout i) (pout (Hexagon.next i)) (pin (r (false,j)).2) =
      -turn (pin (r (true,i)).2) (pin (r (true,Hexagon.next i)).2) (pout j)

/-- Rooted acceptances with both switches different from the
initial pair. -/
private def clash (r : Input → Input) (root : Input) : Bool :=
  accepts r root (0,0) &&
    (accepts r root (1,1) || accepts r root (1,2) ||
      accepts r root (2,1) || accepts r root (2,2))

/-- List of the possible starting inputs. -/
private def starts : List Input := [(false,0),(false,1),(false,2),(true,0),(true,1),(true,2)]

/-- Return given by its six images in the order of `starts`. -/
private def table (a b c d e f : Input) (x : Input) : Input :=
  if x.1 then (if x.2 = 0 then d else if x.2 = 1 then e else f)
  else if x.2 = 0 then a else if x.2 = 1 then b else c

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Check injective tables only. The turn test is used just for
tables admitting a conflicting pair of rooted visit orders. -/
private theorem no_clash : ∀ a b : Input, a ≠ b →
    ∀ c : Input, a ≠ c → b ≠ c →
    ∀ d : Input, a ≠ d → b ≠ d → c ≠ d →
    ∀ e : Input, a ≠ e → b ≠ e → c ≠ e → d ≠ e →
    ∀ f : Input, a ≠ f → b ≠ f → c ≠ f → d ≠ f → e ≠ f →
      starts.any (clash (table a b c d e f)) = true → ¬ MixedTurns (table a b c d e f) := by
  unfold MixedTurns
  decide +kernel

/-- With each triangle numbered from the first winning switch,
a second winner must share at least one switch. -/
theorem winner_overlap {r : Input → Input} (inj : Function.Injective r) (h : MixedTurns r)
    {root : Input} {q : Choice} (one : accepts r root (0,0) = true)
    (two : accepts r root q = true) : q.1 = 0 ∨ q.2 = 0 := by
  have eq : table (r (false,0)) (r (false,1)) (r (false,2))
      (r (true,0)) (r (true,1)) (r (true,2)) = r := by
    funext x
    obtain ⟨s,i⟩ := x
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> cases s <;> rfl
  have n := no_clash (r (false,0)) (r (false,1)) (inj.ne (by decide))
    (r (false,2)) (inj.ne (by decide)) (inj.ne (by decide))
    (r (true,0)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (r (true,1)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (r (true,2)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide))
  rw [eq] at n
  by_contra! miss
  refine n (List.any_eq_true.mpr ⟨root,(show ∀ i : Input, i ∈ starts by decide +kernel) root,?_⟩) h
  rw [clash,one,Bool.true_and]
  obtain ⟨i,j⟩ := q
  dsimp only at miss
  rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl <;>
    rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl <;> simp [two]

end SymFun.HookRibbon.Circular.Tours.LargeLink.Hexagon
