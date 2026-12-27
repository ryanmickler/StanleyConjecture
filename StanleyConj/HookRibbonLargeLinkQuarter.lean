import StanleyConj.HookRibbonLargeLinkReflection

/-!
# Cyclic order of the ends of three diameters

In the two-disk proof of GPT Astra 6.3, *Integral mixed differences for
every hook by a shelling of the circular complex*, `mixed_hook_tours.md`
at `6a9e64d`, §6, each directed switch determines the order of the
four ends it uses. We derive the order needed in the annulus argument
from the three such orders.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink.Boundary

open Hexagon

/-- Four distinct positions in positive cyclic order. -/
def Quarter (x y u v : ℕ) : Prop :=
  (x < y ∧ y < u ∧ u < v) ∨ (y < u ∧ u < v ∧ v < x) ∨
  (u < v ∧ v < x ∧ x < y) ∨ (v < x ∧ x < y ∧ y < u)

/-- The two block orders and the join inequality force a positive
cyclic order, whether the switch is before or after the join. -/
theorem quarter_of_join {x y u v : ℕ} {early : Prop}
    (xv : x ≠ v) (_yu : y ≠ u) (block : x < v → y < u)
    (first : early ∨ (x < v ↔ y < u) → x < y)
    (last : ¬ early ∨ (x < v ↔ y < u) → u < v) : Quarter x y u v := by
  unfold Quarter
  grind

/-- Starting each pair at the output instead of the input makes
the same comparison. -/
theorem Quarter.rotate {x y u v : ℕ} (q : Quarter x y u v) : Quarter u v x y := by
  unfold Quarter at *
  tauto

/-- Consecutive inputs have the outputs of their own pair on one
side, and the remaining output on the other. -/
theorem quarter_turns {x y z u v w : ℕ}
    (h : Quarter x y u v) (j : Quarter y z v w) (k : Quarter z x w u) :
    turn x y u = 1 ∧ turn x y v = 1 ∧ turn x y w = -1 := by
  unfold Quarter at *
  unfold turn cmp
  constructor
  · clear j k
    split_ifs <;> omega
  constructor
  · clear j k
    split_ifs <;> omega
  · split_ifs <;> omega

/-- Reversing a pair reverses its turn with any third end. -/
theorem turn_flip (x y z : ℕ) : turn x y z = -turn y x z := by
  unfold turn
  rw [skew x y,skew y z,skew z x]
  omega

/-- The mixed triples of positions are determined by the three
consecutive comparisons. -/
theorem turns_eq {X Y X' Y' : Fin 3 → ℕ}
    (q : ∀ i, Quarter (X i) (X (Hexagon.next i)) (Y i) (Y (Hexagon.next i)))
    (q' : ∀ i, Quarter (X' i) (X' (Hexagon.next i)) (Y' i) (Y' (Hexagon.next i)))
    (i j k : Fin 3) : turn (X i) (X j) (Y k) = turn (X' i) (X' j) (Y' k) := by
  have consec (l : Fin 3) : turn (X l) (X (Hexagon.next l)) (Y k) =
      turn (X' l) (X' (Hexagon.next l)) (Y' k) := by
    have cycle : ∀ m, Hexagon.next (Hexagon.next (Hexagon.next m)) = m := by decide +kernel
    have turns {A B : Fin 3 → ℕ}
        (h : ∀ i, Quarter (A i) (A (Hexagon.next i)) (B i) (B (Hexagon.next i))) :=
      quarter_turns (h l) (h (Hexagon.next l)) (by
        have := h (Hexagon.next (Hexagon.next l))
        rwa [cycle] at this)
    have cases3 : ∀ m n : Fin 3, n = m ∨ n = Hexagon.next m ∨
        n = Hexagon.next (Hexagon.next m) := by decide +kernel
    rcases cases3 l k with rfl|rfl|rfl
    · exact (turns q).1.trans (turns q').1.symm
    · exact (turns q).2.1.trans (turns q').2.1.symm
    · exact (turns q).2.2.trans (turns q').2.2.symm
  have pairs : ∀ m n : Fin 3, n = m ∨ n = Hexagon.next m ∨ m = Hexagon.next n := by decide +kernel
  rcases pairs i j with rfl|rfl|rfl
  · have := turn_flip (X j) (X j) (Y k)
    have := turn_flip (X' j) (X' j) (Y' k)
    omega
  · exact consec i
  · rw [turn_flip,turn_flip (X' _)]; exact congrArg Neg.neg (consec j)

/-- On each disk the local orders agree with the six positions of
the diameter model. -/
theorem diameters {R : Rim} {r : Input → Input} {s : Bool}
    (q : ∀ i, Quarter (R.pos (s,i)) (R.pos (s,Hexagon.next i))
      (R.pos (r (s,i))) (R.pos (r (s,Hexagon.next i)))) : Diameters R r s := by
  have model : ∀ i, Quarter (pin i) (pin (Hexagon.next i)) (pout i) (pout (Hexagon.next i)) := by
    unfold Quarter
    decide +kernel
  exact ⟨turns_eq (X := fun i => R.pos (s,i)) (Y := fun i => R.pos (r (s,i))) q model,
    turns_eq (X := fun i => R.pos (r (s,i))) (Y := fun i => R.pos (s,i))
      (X' := pout) (Y' := pin) (fun i => (q i).rotate) (fun i => (model i).rotate)⟩

end SymFun.HookRibbon.Circular.Tours.LargeLink.Boundary
