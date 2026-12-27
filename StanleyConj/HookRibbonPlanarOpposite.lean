import StanleyConj.HookRibbonPlanarSlots
import StanleyConj.HookRibbonPlanarReflection
import StanleyConj.HookRibbonConnectedGridDouble

/-!
# Following the opposite matching in the full first return

In the planar closure of §6 of GPT Astra 6.3, `mixed_hook_tours.md`
at `6a9e64d`, an opposite path ending at the extra output continues
at the extra input of the opposite side. For §2 of `residual_tour.md`
at `559f43b` it goes straight to the selected side instead. Both
notes are unpublished. We read these transitions on actual slots.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv SymFun.HookRibbon.Circle

variable {p a b c e i : ℕ} {s o : Bool} {F : Finset (Site p)} {z : Slot p}
  {d : Bool → ℕ → Bool × ℕ} {σ : Perm (Slot p)} {ρ : Slot p → ℕ}

/-- The opposite grid has the two ranks in reverse order. -/
theorem other_support (hf : F ∈ pairedFacets p a b) (s : Bool) :
    lineSupport F (!s) ∈ supports p (if s then a else b) (if s then b else a) := by
  have h := paired_line hf (!s)
  cases s <;> exact h

/-- A physical output with position j goes to the opposite input
for the reflected vertex, of index j+1. -/
theorem reflected_input (c : ℕ) (hi : i < p) :
    gridInput p c (mirror p (p-i)) = p+i := by
  unfold gridInput mirror
  split_ifs <;> omega

/-- The first hit of a selected extended input is its own name. -/
theorem hit_grid (hc : c < p) (hit : Hits (extendedInputs p c) (selected z s) σ ρ)
    (hi : i ∈ range (p+1)) :
    ρ (selected z s (gridInput p c i)) = gridInput p c i := by
  apply hit.named
  rw [mem_extendedInputs]
  rw [mem_range] at hi
  unfold gridInput onLine
  split <;> omega

/-- Starting on the opposite line, the first hit is the selected X
at the reflected mate. Only the ordinary exit at Y₀ takes a further
path starting at X₀ on the opposite line. -/
theorem other_step (hf : F ∈ pairedFacets p a b)
    (rule : CircuitRule p a b d) (route : BlankRoute p a b o d)
    (read : ReadsSlots d F σ) (hc : (if s then b else a) < p)
    (he : (if s then a else b) < p)
    (hit : Hits (extendedInputs p (if s then b else a)) (selected z s) σ ρ)
    (hi : i ∈ range (p+1)) :
    let c := if s then b else a
    let e := if s then a else b
    let S := lineSupport F (!s)
    ρ (selected z (!s) (gridInput p e i)) =
      if o = true ∧ mate e S i = 0 then ρ (selected z (!s) e)
      else gridInput p c (mirror p (mate e S i)) := by
  intro c e S
  have m : mate e S i = p - exitPos S (gridInput p e i) :=
    ite_eq_right (fun h => he.not_ge h.2)
  have line := (grid_coords (a := e) S hi (fun h => he.not_ge h.2)).1
  rw [← full_skip read hit line.1 (t := !s) (by cases s <;> simp),m]
  change ρ (atPair z (d (!s) (exitPos S (gridInput p e i)))) = _
  by_cases lt : exitPos S (gridInput p e i) < p
  · rw [rule.1 _ _ lt,Bool.not_not,ite_eq_right (fun h => (Nat.sub_pos_of_lt lt).ne' h.2),
      reflected_input c lt]
    exact hit.named _ (mem_extendedInputs.mpr ⟨by omega,fun le => by omega⟩)
  have eq : exitPos S (gridInput p e i) = p+e :=
    output_onLine (other_support hf s) line (le_of_not_gt lt)
  have blank := full_blank hf route read hit (!s)
  rw [show (if !s then b else a) = e by cases s <;> rfl,
    show (if !s then a else b) = c by cases s <;> rfl,Bool.not_not] at blank
  have zero := hit_grid hc hit (i := 0) (by simp)
  rw [show gridInput p c 0 = c by simp [gridInput]] at zero
  rw [eq,blank,zero]
  simp [mirror,gridInput,selected,c]

end SymFun.HookRibbon.Circular.Tours.LargeLink
