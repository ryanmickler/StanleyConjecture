import StanleyConj.HookRibbonConnectedPredecessor
import StanleyConj.HookRibbonConnectedGridS1

/-!
# Prescribing the circle partition by physical grid exits

The inverse test for Proposition 7 of GPT Astra 6.3, unpublished
`bdd_circular_intervals.md` at `52e4bc7`, §6, with the convention of
`residual_tour.md` at `2253b1a`, §1, Lemma 1. All checks use the
physical inputs. The remaining pair is forced even in the perfect
physical case.
-/

namespace SymFun.HookRibbon.Circle

open Finset Circular Circular.Tours

variable {p a b : ℕ} {x f : ℕ → ℕ} {P L : Finset (LSite p)}

/-- For a doubled matching, the physical predecessor equations
already determine the partition. The value at 0 is forced by
bijectivity on the finite circle. -/
theorem Double.same_iff_physical (h : Double (range (p+1)) f) :
    Same (range (p+1)) (blockName (range (p+1)) f) x ↔
      ∀ i < p, f (i+1) = previous (range (p+1)) x (i+1) := by
  rw [h.same_iff]
  refine ⟨fun e i hi => e _ (mem_range.mpr (by omega)),fun e i hi => ?_⟩
  cases i with
  | succ i => exact e i (by have := mem_range.mp hi; omega)
  | zero =>
    have sur := surjOn_of_injOn_of_card_le f (fun _ hu => h.maps hu) h.inj le_rfl
    obtain ⟨j,hj,eq⟩ := sur (previous_spec x hi).1
    cases j with
    | zero => exact eq
    | succ j =>
      have mem : j+1 ∈ range (p+1) := hj
      rw [e j (by have := mem_range.mp mem; omega)] at eq
      exact (Nat.succ_ne_zero j (previous_inj _ _ mem hi eq)).elim

/-- **Realization test for an arbitrary named partition.** After
testing membership and the prescribed sites, compare each physical
exit directly with its predecessor in x. A zero predecessor means
the extra blank. No condition at a virtual input is needed. -/
theorem represents_iff_exits :
    Represents a b P L x ↔ L ∈ supports p a b ∧ P ⊆ L ∧
      ∀ i < p, exitPos L (p+i) =
        let j := previous (range (p+1)) x (i+1)
        if j = 0 then p+a else p-j := by
  unfold Represents
  apply and_congr_right
  intro h
  rw [gridBlocks,(grid_double h).same_iff_physical]
  apply and_congr_right
  intro _
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [mate_succ]
  have he := exitPos_extra_general h hi
  have le := mem_range.mp (previous_spec x (mem_range.mpr (show i+1 < p+1 by omega))).1
  dsimp
  split <;> omega

/-- The same test written with the physical label only. In the
physical positions i and j of the joined word the arc condition
is exactly that the predecessor of i+1 equals p-j. -/
theorem represents_iff_arcs :
    Represents a b P L x ↔ L ∈ supports p a b ∧ P ⊆ L ∧
      ∀ i < p, ∀ j < p, arcAt p (label L) i j ↔
        previous (range (p+1)) x (i+1) = p-j := by
  rw [represents_iff_exits]
  apply and_congr_right
  intro h
  apply and_congr_right
  intro _
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have le := mem_range.mp (previous_spec x (mem_range.mpr (show i+1 < p+1 by omega))).1
  have he := exitPos_extra_general h hi
  have test (j : ℕ) (hj : j < p) := (exitPos_iff_arcAt_general h hi hj).symm
  rw [show (∀ j < p, arcAt p (label L) i j ↔ previous (range (p+1)) x (i+1) = p-j) ↔
      (∀ j < p, exitPos L (p+i) = j ↔ previous (range (p+1)) x (i+1) = p-j) from
    forall_congr' fun j => forall_congr' fun hj => by rw [test j hj]]
  let k := previous (range (p+1)) x (i+1)
  change k < p+1 at le
  change (exitPos L (p+i) = if k = 0 then p+a else p-k) ↔
    ∀ j < p, exitPos L (p+i) = j ↔ k = p-j
  constructor
  · intro e j hj
    split at e <;> omega
  · intro all
    by_cases hk : k = 0
    · rw [ite_eq_left hk]
      apply he
      exact le_of_not_gt fun lt => (by have := (all _ lt).mp rfl; omega)
    · rw [ite_eq_right hk]
      exact (all _ (by omega)).mpr (by omega)

end SymFun.HookRibbon.Circle
