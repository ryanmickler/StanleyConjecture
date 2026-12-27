import StanleyConj.HookRibbonToursCompatibility
import StanleyConj.HookRibbonToursSwapCycles

/-!
# The switch induced on all slots by a one-line repair

In the notation of `residual_tour.md` at `3424741`, §3, Lemma 3,
put a contact back into a ridge. The change to the permutation of
slots is precomposition with the transposition of the two incoming
paths on that line. The connection rule is arbitrary.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv Equiv.Perm

variable {p i j : ℕ} {F R : Finset (Site p)} {x : Site p} {s : Bool}
  {v w : Slot p} {σ : Perm (Slot p)} {d : Bool → ℕ → Bool × ℕ}

/-- A deletion has no effect on the opposite line. -/
theorem line_erase_other (F : Finset (Site p)) (h : s ≠ side x) :
    lineSupport (F.erase x) s = lineSupport F s := by
  ext e
  cases x <;> cases s <;> simp [lineSupport,lineSite,side] at *

/-- The exit from a repaired word is the exit from the ridge after
exchanging its two incoming paths on the line of the deletion. -/
theorem repair_position (hx : x ∈ F) (hr : F.erase x = R) (hs : side x = s)
    (he : changeAt R x = swap i j) (t : Bool) (u : ℕ) :
    pos F t (length p) u = pos R t (length p) (if t = s then swap i j u else u) := by
  by_cases ht : t = s
  · subst t
    rw [ite_eq_left rfl,pos_support F s]
    have h := repair_exit hx hs u
    rw [hr,he] at h
    exact h
  · rw [ite_eq_right ht,pos_support F t,pos_support R t,← hr,
      line_erase_other F (show t ≠ side x by rwa [hs])]

/-- Reading a transposition of two slots on one line exchanges the
corresponding numbers on that line only. -/
theorem readSlot_swap (hi : readSlot v = (s,i)) (hj : readSlot w = (s,j)) (z : Slot p) :
    readSlot (swap v w z) =
      ((readSlot z).1, if (readSlot z).1 = s then swap i j (readSlot z).2 else (readSlot z).2) := by
  by_cases hv : z = v
  · subst z
    simp [hi,hj]
  by_cases hw : z = w
  · subst z
    simp [hi,hj]
  rw [swap_apply_of_ne_of_ne hv hw]
  split
  next h =>
    have hn : (readSlot z).2 ≠ i := fun e =>
      hv (read_injective ((Prod.ext h e).trans hi.symm))
    have hm : (readSlot z).2 ≠ j := fun e =>
      hw (read_injective ((Prod.ext h e).trans hj.symm))
    rw [swap_apply_of_ne_of_ne hn hm]
  next => rfl

/-- A permutation reads a repair exactly when undoing its switch
gives a permutation reading the ridge. -/
theorem readsSlots_repair_iff (hx : x ∈ F) (hr : F.erase x = R) (hs : side x = s)
    (he : changeAt R x = swap i j) (hi : readSlot v = (s,i)) (hj : readSlot w = (s,j)) :
    ReadsSlots d F σ ↔ ReadsSlots d R (σ * swap v w) := by
  have step (z : Slot p) :
      d (readSlot z).1 (pos F (readSlot z).1 (length p) (readSlot z).2) =
      d (readSlot (swap v w z)).1
        (pos R (readSlot (swap v w z)).1 (length p) (readSlot (swap v w z)).2) := by
    rw [readSlot_swap hi hj,repair_position hx hr hs he]
  constructor
  · intro h z
    rw [mul_apply,h,step]
    simp
  · intro h z
    rw [step,← h,mul_apply]
    simp

end SymFun.HookRibbon.Circular.Tours
