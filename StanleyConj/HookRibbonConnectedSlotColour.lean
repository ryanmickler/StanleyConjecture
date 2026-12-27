import StanleyConj.HookRibbonConnectedGridRank
import StanleyConj.HookRibbonConnectedReflection
import StanleyConj.HookRibbonToursCompatibility

/-!
# Ordinary slot colours

We use `Circular.Tours.circuitRule` for the ordinary direction of
Proposition 8 of GPT Astra 6.3, unpublished `bdd_circular_intervals.md`
at `52e4bc7`, §6. Give each extra start the value of its own zero block.
The first extra returns to itself after a blank exit. All the remaining
blanks have the value of the second extra. Thus a common physical block
colouring is constant on the entire slot circuit.
-/

namespace SymFun.HookRibbon.Circle

open Finset Circular Circular.Tours Equiv Equiv.Perm

variable {a b p i j : ℕ} {C : Bool → ℕ → Prop} {s : Bool}
  {L R : Finset (LSite p)}

/-- Physical starts use their local colour. All blanks except the
first extra belong to the blank segment of the second extra. -/
def slotColour (p a : ℕ) (C : Bool → ℕ → Prop) (w : Bool × ℕ) : Prop :=
  if w.2 < p then C (decide (w ≠ (false,a))) 0 else C w.1 (w.2+1-p)

/-- The colour on an extended input is its point colour, including
the extra input of either grid. -/
theorem colour_line (hp : p = a+b+1)
    (hi : onLine p (if s then b else a) i) :
    slotColour p a C (s,i) ↔ C s (i+1-p) := by
  by_cases low : i < p
  · rw [hi.2 low]
    cases s <;> simp [slotColour,show a < p by omega,show b < p by omega,
      show a+1-p = 0 by omega,show b+1-p = 0 by omega]
  · simp [slotColour,low]

/-- In the ordinary connection rule a blank output has the colour
of its corresponding blank input. Only the first extra is separate. -/
theorem colour_blank (hp : p = a+b+1) (hi : i < p) :
    slotColour p a C (connect a b s (p+i)) ↔ slotColour p a C (s,i) := by
  subst p
  have other (w : Bool × ℕ) (lt : w.2 < a+b+1) (ne : w ≠ (false,a)) :
      slotColour (a+b+1) a C w ↔ C true 0 := by simp [slotColour,lt,ne]
  have next (t : Bool) (k : ℕ) (hk : k < a+b+1) (ne : (t,k) ≠ (true,b)) :
      slotColour (a+b+1) a C (nextBlank a b t k) ↔ C true 0 := by
    apply other
    · cases t <;> simp [nextBlank,firstBlank] <;> split_ifs <;> simp <;> omega
    · cases t <;> simp [nextBlank,firstBlank] at ne ⊢ <;>
        split_ifs <;> simp <;> omega
  simp only [connect,Nat.add_sub_cancel_left,ite_eq_right (by omega : ¬a+b+1+i < a+b+1)]
  by_cases e : (s,i) = (false,a)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp [nextBlank]
  rw [other _ hi e]
  by_cases h : i = (if s then b else a)
  · rw [ite_eq_left h]
    apply next
    · cases s <;> simp
    · cases s <;> simp_all
  · rw [ite_eq_right h]
    apply next _ _ hi
    cases s <;> simp_all

/-- If local colours agree under reflection on the physical points,
the colour after a nonfixed word is the colour of its local Y point. -/
theorem colour_exit (hp : p = a+b+1)
    (agree : ∀ s i, i ∈ range (p+1) → i ≠ 0 → (C s i ↔ C (!s) (mirror p i)))
    (hj : j < p ∨ j = p+(if s then b else a)) :
    slotColour p a C (connect a b s j) ↔ C s (p-j) := by
  rcases hj with h|rfl
  · have eq : connect a b s j = (!s,p+j) := by subst p; simp [connect,h]
    rw [eq,agree s (p-j) (mem_range.mpr (by omega)) (by omega)]
    have e : mirror p (p-j) = j+1 := by unfold mirror; split <;> omega
    simp [slotColour,e,show p+j+1-p = j+1 by omega]
  · have h : (if s then b else a) < p := by split <;> omega
    rw [colour_blank hp h,colour_line hp (show onLine p (if s then b else a)
      (if s then b else a) from ⟨by omega,fun _ => rfl⟩)]
    rw [show (if s then b else a)+1-p = 0 by omega,Nat.sub_eq_zero_of_le (by omega)]

/-- Every transition of a grid word preserves a colour constant on
its blocks and agreeing with the opposite physical colours. -/
theorem colour_transition (hp : p = a+b+1)
    (agree : ∀ s i, i ∈ range (p+1) → i ≠ 0 → (C s i ↔ C (!s) (mirror p i)))
    {S : Finset (LSite p)} (hs : S ∈ supports p (if s then b else a) (if s then a else b))
    (inv : Invariant (range (p+1)) (gridBlocks (if s then b else a) S) (C s))
    (hi : i < 2*p) :
    slotColour p a C (connect a b s (exitPos S i)) ↔ slotColour p a C (s,i) := by
  by_cases fixed : i < p ∧ i ≠ (if s then b else a)
  · rw [fixed_blank_exits_general hs fixed.1 fixed.2]
    exact colour_blank hp fixed.1
  have line : onLine p (if s then b else a) i := ⟨hi,by omega⟩
  have out : exitPos S i < p ∨ exitPos S i = p+(if s then b else a) :=
    or_iff_not_imp_left.mpr (fun e => output_onLine hs line (le_of_not_gt e))
  rw [colour_line hp line,colour_exit hp agree out]
  let k := i+1-p
  have hk : k ∈ range (p+1) := mem_range.mpr (by unfold k; omega)
  have e : gridInput p (if s then b else a) k = i := by
    unfold gridInput k
    split <;> omega
  have hm : mate (if s then b else a) S k = p - exitPos S i := by
    rw [mate,ite_eq_right (by split_ifs <;> omega : ¬ (k = 0 ∧ p ≤ (if s then b else a))),e]
  have h := grid_pred hs hk
  rw [← hm]
  exact (inv hk h.1 h.2.1).symm

end SymFun.HookRibbon.Circle
