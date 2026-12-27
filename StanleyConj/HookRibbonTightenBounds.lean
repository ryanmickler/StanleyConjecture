import StanleyConj.HookRibbonTightenCyclic
import StanleyConj.HookRibbonExchange
import StanleyConj.HookRibbonCommonTight
import StanleyConj.HookRibbonConnectedCapRank

/-!
# Tightening the intervals containing K but missing j

This is the combinatorial construction of the second finite rank change
in §5 of *A common complement from two rank tests*, unpublished
`common_complement.md` at `91c3699`. We impose all cyclic interval
bounds at once. The rank argument below uses the exchange of §4 in place
of a linear representation.
-/

namespace SymFun.HookRibbon.Circle.Tighten

open Finset

variable {A I J K : Finset ℕ} {R : Finset ℕ → ℕ} {i j k : ℕ}

/-- On every interval containing K and missing j, use the old rank
after deleting i. Keep the old bound on all other intervals. -/
def bound (R : Finset ℕ → ℕ) (i j : ℕ) (K I : Finset ℕ) :=
  if K ⊆ I ∧ j ∉ I then R (I.erase i) else R I

/-- The upper bounds in the signed format used by interval systems. -/
def bounds (A : Finset ℕ) (R : Finset ℕ → ℕ) (i j : ℕ) (K I : Finset ℕ) (b : ℤ) : Prop :=
  Cyclic A I ∧ b = (bound R i j K I : ℤ)

/-- The proposed rank is the maximum intersection size with a
k-element subset satisfying the new interval bounds. -/
noncomputable def rank (A : Finset ℕ) (k : ℕ) (R : Finset ℕ → ℕ) (i j : ℕ) (K : Finset ℕ) :=
  capRank A k (bounds A R i j K)

/-- No new bound exceeds the corresponding old rank. -/
theorem bound_le (r : Rank R) (i j : ℕ) (K I : Finset ℕ) : bound R i j K I ≤ R I := by
  unfold bound
  split
  · exact r.mono (erase_subset ..)
  exact le_rfl

/-- Even a tightened bound allows the full rank after deletion of i. -/
theorem erase_le_bound (r : Rank R) (i j : ℕ) (K I : Finset ℕ) :
    R (I.erase i) ≤ bound R i j K I := by
  unfold bound
  split
  · exact le_rfl
  exact r.mono (erase_subset ..)

/-- A strict change of bound identifies the required interval and
makes i a coloop of its restriction. -/
theorem lowered (lt : bound R i j K I < R I) :
    K ⊆ I ∧ j ∉ I ∧ R (I.erase i) < R I := by
  unfold bound at lt
  split at lt
  · rename_i sub
    exact ⟨sub.1,sub.2,lt⟩
  exact (lt_irrefl _ lt).elim

/-- At a strict change, the old rank of I is one above its new bound. -/
theorem lowered_eq (h : ShortDependence A R j i K) (unit : UnitRank R)
    (lt : bound R i j K I < R I) : bound R i j K I + 1 = R I := by
  obtain ⟨ki,jout,_⟩ := lowered lt
  have le := unit.insert_le (I.erase i) i
  rw [insert_erase (ki h.first)] at le
  exact le_antisymm lt (by rwa [bound,ite_eq_left ⟨ki,jout⟩])

/-- Let I have a strict change of bound. On every cyclic prefix W
of I starting at i, the new bound is strictly below the old rank
after adjoining j. A proper prefix of K stays independent with j.
On a prefix containing K, deletion of i lowers rank by heredity. -/
theorem prefix_strict (h : ShortDependence A R j i K) (r : Rank R)
    (lt : bound R i j K I < R I) (c : Cyclic A J) (sub : J ⊆ I) (hi : i ∈ J) :
    bound R i j K J < R (insert j J) := by
  obtain ⟨ki,jout,strict⟩ := lowered lt
  have hj : j ∉ J := fun a => jout (sub a)
  by_cases kj : K ⊆ J
  · rw [bound,ite_eq_left ⟨kj,hj⟩,(h.span_iff r c hi hj).mpr kj]
    have e := r.insert_strict_of_subset (i := i) (erase_subset_erase _ sub)
      (by rwa [insert_erase (ki h.first)])
    rwa [insert_erase hi] at e
  rw [h.proper_prefix c hi hj kj]
  exact Nat.lt_succ_of_le ((bound_le r _ _ _ _).trans
    (h.shorter J c (card_le_card ((h.nested c hi hj).resolve_right kj))).le)

end SymFun.HookRibbon.Circle.Tighten
