import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.Monotone.Basic

/-!
# Reflection on coordinate flags

Source: `notes/skew_flag_lr/reflection.md`, §§3–4 (29 December 2026).
At two consecutive strips the intermediate row boundary lies in an
interval. Its two ends account for the double columns forced by vertical
multiplication. Complement the unread single columns in reversed order,
i.e. take the orthogonal complement in the row block for the anti-diagonal
form. This is the fixed-point calculation, with no Chow or Euler hypotheses.
-/

namespace UnionCorr.Horizontal.Ballot
open Finset

/-- Row lengths of the remaining diagram, indexed by row then strip boundary. -/
abbrev Grid := ℕ → ℕ → ℤ

/-- Nested diagrams interlacing at every successive strip. -/
structure Interlaces (A : Grid) : Prop where
  /-- Nested rows. -/
  step : ∀ p i, A p i ≤ A p (i+1)
  /-- Horizontal strip condition. -/
  cross : ∀ p i, A (p+1) (i+1) ≤ A p i

/-- Number of letters i in rows strictly before p. -/
def mass (A : Grid) (i p : ℕ) := ∑ t ∈ range p, (A t (i+1) - A t i)

/-- Add the next row to a prefix. -/
theorem mass_succ (A : Grid) (i p : ℕ) :
    mass A i (p+1) = mass A i p + (A p (i+1) - A p i) := sum_range_succ _ _

/-- Excess of the larger letter at the worst prefix in row p. -/
def excess (A : Grid) (p i : ℕ) := mass A (i+1) (p+1) - mass A i p

/-- Earliest offending row, breaking ties by the larger letter read first. -/
structure First (A : Grid) (n r i : ℕ) : Prop where
  /-- Row bound. -/
  row : r < n
  /-- Both letters exist. -/
  letter : i+1 < n
  /-- This pair violates ballotness. -/
  bad : 0 < excess A r i
  /-- No earlier row violates ballotness. -/
  before : ∀ p < r, ∀ j, j+1 < n → excess A p j ≤ 0
  /-- No larger offending pair in this row. -/
  larger : ∀ j, i < j → j+1 < n → excess A r j ≤ 0

/-- Left endpoint of the interval of single columns. -/
def lo (A : Grid) (i p : ℕ) := max (A p i) (A (p+1) (i+1+1))

/-- Right endpoint of the interval of single columns. -/
def hi (A : Grid) (i : ℕ) : ℕ → ℤ
  | 0 => A 0 (i+1+1)
  | p+1 => min (A (p+1) (i+1+1)) (A p i)

/-- Reflected intermediate row length. On the offending row retain
the prefix through the first offending letter. -/
def middle (A : Grid) (r i p : ℕ) :=
  if p < r then A p (i+1) else if p = r then lo A i p + excess A r i - 1
  else lo A i p + hi A i p - A p (i+1)

/-- Change only the forgotten stage. -/
def reflect (A : Grid) (r i : ℕ) : Grid :=
  fun p j => if j = i+1 then middle A r i p else A p j

variable {A : Grid} {n r i : ℕ}

/-- Forced double columns bound the original stage. -/
theorem bounds (h : Interlaces A) (i p : ℕ) :
    lo A i p ≤ A p (i+1) ∧ A p (i+1) ≤ hi A i p := by
  refine ⟨max_le (h.step p i) (h.cross p (i+1)), ?_⟩
  cases p with
  | zero => exact h.step 0 (i+1)
  | succ p => exact le_min (h.step _ _) (h.cross p i)

/-- The offending letter is single. The preceding row supplies at
least as many smaller letters as there are incoming double columns. -/
theorem single (h : Interlaces A) (f : First A n r i) :
    excess A r i + A r (i+1) ≤ hi A i r := by
  unfold excess
  rw [mass_succ]
  cases r with
  | zero => simp [mass,hi]
  | succ p =>
    have hp := f.before p (by omega) i f.letter
    unfold excess at hp
    rw [mass_succ A i]
    rw [hi]
    have := h.step p i
    have := h.cross p (i+1)
    omega

/-- Complementation respects both forced boundaries. -/
theorem middle_bounds (h : Interlaces A) (f : First A n r i) (p : ℕ) :
    lo A i p ≤ middle A r i p ∧ middle A r i p ≤ hi A i p := by
  have := bounds h i p
  have := single h f
  have := f.bad
  unfold middle
  split_ifs <;> subst_vars <;> omega

/-- The reflected rows are again a horizontal flag. -/
theorem interlaces_reflect (h : Interlaces A) (f : First A n r i) :
    Interlaces (reflect A r i) := by
  constructor
  · intro p j
    have hb := middle_bounds h f p
    have hu : hi A i p ≤ A p (i+1+1) := by cases p <;> simp [hi]
    unfold lo at hb
    unfold reflect
    split_ifs <;> first | exact h.step _ _ | simp only [Nat.succ.injEq] at *; subst_vars; omega
  · intro p j
    have hb := middle_bounds h f p
    have hc := middle_bounds h f (p+1)
    rw [hi] at hc
    unfold lo at hb
    unfold reflect
    split_ifs <;> first | exact h.cross _ _ | simp only [Nat.succ.injEq] at *; subst_vars; omega

/-- Reflection fixes all prefix counts through the preceding row. -/
theorem mass_before (A : Grid) (r i j p : ℕ) (hp : p ≤ r) :
    mass (reflect A r i) j p = mass A j p := by
  apply sum_congr rfl
  intro t ht
  have ht' := (mem_range.mp ht).trans_le hp
  simp [reflect, middle, ht']
  split_ifs <;> subst_vars <;> first | rfl | omega

/-- The reflected excess at the offending row counts the original
unread smaller letters plus one. -/
theorem excess_reflect (A : Grid) (r i : ℕ) :
    excess (reflect A r i) r i = A r (i+1) - lo A i r + 1 := by
  unfold excess
  rw [mass_succ, mass_before _ _ _ _ _ le_rfl, mass_before _ _ _ _ _ le_rfl]
  simp [reflect, middle, excess, mass_succ]
  omega

/-- The same pair and row are selected in both directions. -/
theorem first_reflect (h : Interlaces A) (f : First A n r i) :
    First (reflect A r i) n r i := by
  refine ⟨f.row, f.letter, ?_, ?_, ?_⟩
  · rw [excess_reflect]
    have := (bounds h i r).1
    omega
  · intro p hp j hj
    rw [excess, mass_before _ _ _ _ _ hp, mass_before _ _ _ _ _ hp.le]
    exact f.before p hp j hj
  · intro j hj hj'
    have hb := f.larger j hj hj'
    unfold excess at hb ⊢
    rw [mass_succ] at hb ⊢
    rw [mass_before _ _ _ _ _ le_rfl, mass_before _ _ _ _ _ le_rfl]
    simpa only [reflect, ite_eq_right (show j+1+1 ≠ i+1 by omega),
      ite_eq_right (show j+1 ≠ i+1 by omega)] using hb

/-- Orthogonal complementation twice recovers the original coordinate flag. -/
theorem reflect_twice (A : Grid) (r i : ℕ) :
    reflect (reflect A r i) r i = A := by
  have hl (p : ℕ) : lo (reflect A r i) i p = lo A i p := by simp [lo, reflect]
  have hu (p : ℕ) : hi (reflect A r i) i p = hi A i p := by cases p <;> simp [hi, reflect]
  funext p j
  by_cases hj : j = i+1
  · subst j
    rw [reflect, ite_eq_left rfl, middle, hl, excess_reflect, hu]
    simp only [reflect, ite_true, middle]
    split_ifs <;> subst_vars <;> omega
  · simp [reflect,hj]

/-- The reflected prefix differs from the opposite count by the
one offending letter and the forced columns crossing its final boundary. -/
theorem exchange_prefix (A : Grid) (r i p : ℕ) (hp : r ≤ p) :
    mass (reflect A r i) i (p+1) =
      mass A (i+1) (p+1) - 1 + (lo A i p - A p i) := by
  induction p, hp using Nat.le_induction with
  | base =>
    rw [mass_succ, mass_before _ _ _ _ _ le_rfl]
    simp [reflect, middle, excess]
    omega
  | succ p hp ih =>
    rw [mass_succ, ih, mass_succ A (i+1) (p+1)]
    simp only [reflect, ite_true, show i ≠ i+1 by omega, ite_false,
      middle, show ¬ p+1 < r by omega, show p+1 ≠ r by omega, hi, lo]
    omega

/-- Complementation preserves the combined size of the two strips. -/
theorem mass_pair (A : Grid) (r i p : ℕ) :
    mass (reflect A r i) i p + mass (reflect A r i) (i+1) p =
      mass A i p + mass A (i+1) p := by
  unfold mass
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  simp [reflect]

/-- At the top there is no crossing correction. -/
theorem exchange (h : Interlaces A) (f : First A n r i) (ht : ∀ j, A n j = 0) :
    mass (reflect A r i) i n = mass A (i+1) n - 1 ∧
    mass (reflect A r i) (i+1) n = mass A i n + 1 := by
  have hb := f.row
  cases n with
  | zero => omega
  | succ p =>
    have he := exchange_prefix A r i p (by omega)
    have hz := h.cross p i
    rw [ht] at hz
    rw [lo, ht, max_eq_left hz, sub_self, add_zero] at he
    have := mass_pair A r i (p+1)
    omega

end UnionCorr.Horizontal.Ballot
