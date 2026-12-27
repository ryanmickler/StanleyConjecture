import StanleyConj.HookRibbonToursLabels

/-!
# Arbitrary square-grid words and the triangular site condition

GPT Astra 6.3, *Connectivity for a fixed matching in the hook degeneration*,
unpublished `bdd_circular_subwords.md` at `52e4bc7`, §3, Lemma 4, and
*A Boolean interval partition of the residual circular complex*,
`residual_tour.md` at `d4c3a3e`, §§1 and 4,
Lemmas 1 and 5. A flagging initially permits contacts anywhere in either
square. We prove the triangular restriction directly from the two exit
lists, even before proving reducedness. The argument bounds the prefix
counts by those of decreasing sort and tracks the cut at a contact to
the right boundary of its row.
-/

namespace SymFun.HookRibbon.Circular.Connected

open Tours Finset Equiv

variable {p a b s i j t n : ℕ} {c : Bool} {S : Finset (LSite p)}

/-- Contact decisions in both full squares, indexed by colour and forward time.
Only times below `p*p` will be read. -/
abbrev Decisions := Bool → ℕ → Bool

/-- Actual positions of the inputs, allowing contacts even outside the triangles. -/
def run (p : ℕ) (C : Decisions) (c : Bool) : ℕ → Perm ℕ
  | 0 => Equiv.refl _
  | t+1 => if C c t then run p C c t else
      (run p C c t).trans (swap (lower p t) (lower p t+1))

/-- The permutations from inputs to forward terminal positions. -/
def finish (p : ℕ) (C : Decisions) (c : Bool) := run p C c (p*p)

variable {C : Decisions}

/-- The square word specialized to the contacts of a support is the forward grid. -/
theorem run_contactAt (S : Finset (LSite p)) (c : Bool) (t : ℕ) :
    run p (contactAt S) c t = forward S c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, forward, forwardMove, ih]
    cases contactAt S c t <;> rfl

/-- A terminal input outside the square's `2*p` positions is fixed. -/
theorem finish_fixed (C : Decisions) (c : Bool) (hi : 2*p ≤ i) : finish p C c i = i := by
  suffices ∀ t ≤ p*p, run p C c t i = i from this _ le_rfl
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have hk := lower_bound (p := p) (t := t) (by unfold Tours.length; omega)
    rw [run]
    split
    · exact ih (by omega)
    rw [trans_apply, ih (by omega), swap_apply_of_ne_of_ne] <;> omega

/-- An input at a terminal position inside the square also belongs to the square. -/
theorem finish_input_lt (C : Decisions) (c : Bool) (hi : i < 2*p) :
    (finish p C c).symm i < 2*p := by
  by_contra! h
  have e := finish_fixed C c h
  rw [apply_symm_apply] at e
  omega

/-- A prefix whose end is not between the two positions compared is unchanged. -/
theorem run_stable (C : Decisions) (c : Bool) (s : ℕ) (hne : n ≠ lower p t + 1) :
    countGE (run p C c (t+1)) s n = countGE (run p C c t) s n := by
  rw [run]
  split
  · rfl
  · exact countGE_swap _ _ _ hne

/-- At every time the arbitrary grid is dominated by decreasing sort with any
subset of its contacts, for each physical source threshold. -/
theorem run_le_sorted (h : ∀ t < p*p, contactAt S c t → C c t)
    (ht : t ≤ p*p) (s n : ℕ) :
    countGE (run p C c t) (p+s) n ≤ countGE (sorted S c t) (p+s) n := by
  induction t generalizing n with
  | zero => exact le_rfl
  | succ t ih =>
    by_cases hn : n = lower p t + 1
    · subst n
      cases he : contactAt S c t
      · rw [sorted_empty he (by omega)]
        apply (countGE_bound _ _ _).trans
        rw [run_stable _ _ _ (by omega), run_stable _ _ _ (by omega)]
        exact min_le_min (Nat.add_le_add_right (ih (by omega) _) _) (ih (by omega) _)
      · rw [sorted, run, ite_eq_left (h t ht he), ite_eq_left he]
        exact ih (by omega) _
    rw [run_stable _ _ _ hn, sorted_stable _ _ _ _ hn]
    exact ih (by omega) _

/-- A physical input can only exit at a top position at least its original column.
This is the corresponding upper bound on every top prefix count. -/
theorem top_bound (C : Decisions) (c : Bool) (s : ℕ) (hi : i ≤ p) :
    countGE (finish p C c) (p+s) i ≤ i-s := by
  have h := run_le_sorted (S := (∅ : Finset (LSite p))) (C := C) (c := c)
    (by simp [contactAt]) (le_refl _) s i
  exact h.trans ((Nat.le_add_right _ _).trans_eq (top_count _ _ _ hi))

/-- In the rest of a row after column `i`, no comparison touches the prefix
ending between the two positions of the comparison at `i`. -/
theorem row_stable (C : Decisions) (c : Bool) (s : ℕ) (hi : i < p) (hj : j < p) :
    countGE (run p C c (p*(j+1))) s (p+i-j) =
      countGE (run p C c (p*j+i+1)) s (p+i-j) := by
  rw [Nat.mul_succ]
  suffices ∀ k, i+1 ≤ k → k ≤ p →
      countGE (run p C c (p*j+k)) s (p+i-j) =
        countGE (run p C c (p*j+i+1)) s (p+i-j) from this p hi le_rfl
  intro k hk hkp
  induction k, hk using Nat.le_induction with
  | base => rw [Nat.add_assoc]
  | succ k hk ih =>
    rw [← Nat.add_assoc, run_stable _ _ _ (by rw [lower_cell hkp hj]; omega)]
    exact ih (by omega)

/-- The prefix complementary to the first `j` right exits is unchanged after
these rows have been processed. -/
theorem right_stable (C : Decisions) (c : Bool) (s : ℕ) (hj : j ≤ p) :
    countGE (finish p C c) s (2*p-j) = countGE (run p C c (p*j)) s (2*p-j) := by
  suffices ∀ t, p*j ≤ t → t ≤ p*p →
      countGE (run p C c t) s (2*p-j) = countGE (run p C c (p*j)) s (2*p-j) from
    this _ (Nat.mul_le_mul_left _ hj) le_rfl
  intro t ht ht'
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    have hp : 0 < p := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ht'
    have hi := Nat.mod_lt t hp
    have hk := (Nat.div_lt_iff_lt_mul hp).mpr (show t < p*p from ht')
    have hlo : j ≤ t/p := (Nat.le_div_iff_mul_le hp).mpr (by rwa [Nat.mul_comm])
    have e : lower p t + 1 = p + t%p - t/p := by
      simpa only [Nat.div_add_mod] using lower_cell hi hk
    rw [run_stable _ _ _ (by omega)]
    exact ih (by omega)

/-- At a contact in column `i` and row `j`, at least one physical input from
column `i` or later must exit in the first `j+1` right positions. -/
theorem contact_right (hi : i < p) (hj : j < p) (hc : C c (p*j+i)) :
    countGE (finish p C c) (p+i) (2*p-(j+1)) < p-i := by
  let E : Finset (LSite p) := ∅
  have cut₀ := (cells (rows E c i hj.le) hj hi.le).base i le_rfl hi.le
  unfold cut at cut₀
  have le := run_le_sorted (S := E) (C := C) (c := c) (by simp [E, contactAt])
    (show p*j+i ≤ p*p by have := Nat.mul_le_mul_left p hj; rw [Nat.mul_succ] at this; omega)
    i (p+i-j)
  have hl := countGE_lipschitz (run p C c (p*(j+1))) (p+i)
    (show p+i-j ≤ 2*p-(j+1) by omega)
  rw [row_stable C c _ hi hj, run, ite_eq_left hc] at hl
  rw [right_stable C c _ (show j+1 ≤ p from hj)]
  omega

end SymFun.HookRibbon.Circular.Connected
