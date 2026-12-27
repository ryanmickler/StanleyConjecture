import StanleyConj.HookRibbonToursExitCounts

/-!
# A telescoping proof of the comparison of two lists

This is a direct counting argument for the comparison in Lemma 3 of
Codex's unpublished `bdd_circular_ridges.md`, §2 at `52e4bc7`. Read
sources from right to left. Write `D t` for the number of outgoing top
exits below threshold `t`, and `L t` for the corresponding number of
incoming right exits. At each still unused target `t` of the top list,
count `D t - L t`. The change in the sum accounts for both kinds of
inversion charges. The residual term at a new top exit is the excess
just before its target. At a right exit it is the excess just after it.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset

variable {p z : ℕ} {D L D' L' : ℕ → ℕ}

/-- A target is free when the top count does not increase there. -/
def freeAt (D : ℕ → ℕ) (t : ℕ) := if D (t+1) = D t then 1 else 0

/-- Sum of the excess of top over right exits at the free targets. -/
def balance (p : ℕ) (D L : ℕ → ℕ) :=
  ∑ t ∈ range p, freeAt D t * (D t - L t)

/-- Unit increments describe a list without repeated targets. -/
def UnitSteps (p : ℕ) (D : ℕ → ℕ) :=
  ∀ t < p, D (t+1) = D t ∨ D (t+1) = D t + 1

/-- The free targets strictly above `z` are the complement of the
increase in the top count on that interval. -/
theorem free_sum (h : UnitSteps p D) (hz : z < p) :
    (∑ t ∈ range p, if z < t then freeAt D t else 0) + D p + (z+1) =
      p + D (z+1) := by
  induction p with
  | zero => omega
  | succ p ih =>
    rcases (Nat.lt_succ_iff.mp hz).eq_or_lt with rfl | lt
    · have e : (∑ t ∈ range (z+1), if z < t then freeAt D t else 0) = 0 := by
        apply sum_eq_zero
        intro t ht
        exact ite_eq_right (by have := mem_range.mp ht; omega)
      rw [e]
      omega
    · have prev := ih (fun t ht => h t (by omega)) lt
      rw [sum_range_succ,ite_eq_left lt]
      have := h p (by omega)
      unfold freeAt at *
      split <;> omega

/-- On adding an unused target to the top list, the excess at that
target disappears and every later free target gains one. -/
theorem balance_top (hz : z < p) (hd : UnitSteps p D)
    (hl : ∀ t ≤ p, L t ≤ D t) (free : D (z+1) = D z)
    (step : ∀ t ≤ p, D' t = D t + if z < t then 1 else 0) :
    balance p D' L + (D z - L z) + D p + (z+1) = balance p D L + p + D z := by
  have e : balance p D' L + (D z - L z) =
      balance p D L + ∑ t ∈ range p, if z < t then freeAt D t else 0 := by
    have single : D z - L z = ∑ t ∈ range p, if z = t then D z - L z else 0 := by
      simp [hz]
    unfold balance
    rw [single,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    have lt := mem_range.mp ht
    have := hl t (by omega)
    have := hd t lt
    simp only [freeAt,step (t+1) lt,step t (by omega)]
    by_cases eq : z = t
    · subst t
      simp [free]
    · split_ifs <;> omega
  have := free_sum hd hz
  omega

/-- On adding a right exit at `z`, the count at every later free
target decreases by one. The mixed inequality precludes truncation. -/
theorem balance_right (hz : z < p) (hd : UnitSteps p D)
    (hl : ∀ t ≤ p, L' t ≤ D t)
    (step : ∀ t ≤ p, L' t = L t + if z < t then 1 else 0) :
    balance p D L' + p + D (z+1) = balance p D L + D p + (z+1) := by
  have e : balance p D L' + (∑ t ∈ range p, if z < t then freeAt D t else 0) =
      balance p D L := by
    unfold balance
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    have lt := mem_range.mp ht
    have hle := hl t (by omega)
    rw [step t (by omega)] at hle ⊢
    unfold freeAt
    split_ifs at hle ⊢ <;> simp only [one_mul,zero_mul] <;> omega
  have := free_sum hd hz
  omega

end SymFun.HookRibbon.Circular.Tours
