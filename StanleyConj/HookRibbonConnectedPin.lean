import StanleyConj.HookRibbonConnectedSingleton

/-!
# Contracting an adjacent pair in the circle model

We adapt Case 2 of Theorem B in §2 of the unpublished `shelling.md` at
`787214f` to the interval ranks of Theorem S1. This direct rank
construction is ours. Cut between the adjacent points z and 0. When they
have joint rank two, replace their two blocks by one and delete z. The
new rank at I is the smaller of the old rank and the rank after
adjoining both points minus one.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A B I J : Finset ℕ} {k z i : ℕ} {R : Finset ℕ → ℕ}

/-- The first point is 0, and the point z to be removed is last. -/
structure Ends (A : Finset ℕ) (z : ℕ) : Prop where
  /-- The point retained. -/
  first : 0 ∈ A
  /-- The point removed follows every retained point. -/
  last : ∀ i ∈ A, i < z

/-- The old endpoints differ. -/
theorem Ends.pos (h : Ends A z) : 0 < z := h.last _ h.first

/-- The last point is absent from the smaller set. -/
theorem Ends.fresh (h : Ends A z) : z ∉ A := fun hz => lt_irrefl _ (h.last z hz)

/-- Every original index is at most z. -/
theorem Ends.le (h : Ends A z) (hi : i ∈ insert z A) : i ≤ z :=
  (mem_insert.mp hi).elim (fun e => e.le) (fun e => (h.last _ e).le)

/-- The first point is present before deletion. -/
theorem Ends.zero (h : Ends A z) : 0 ∈ insert z A := mem_insert_of_mem h.first

/-- Adjoin both adjacent points to a set. -/
def both (z : ℕ) (I : Finset ℕ) := insert 0 (insert z I)

/-- Adjoining the pair is monotone. -/
theorem both_mono (z : ℕ) (h : I ⊆ J) : both z I ⊆ both z J :=
  insert_subset_insert _ (insert_subset_insert _ h)

/-- The set with both endpoints includes the pair. -/
theorem pair_sub_both (z : ℕ) (I : Finset ℕ) : ({0,z} : Finset ℕ) ⊆ both z I :=
  insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem
    (mem_insert_self _ _)))

/-- The new rank used to identify the adjacent pair. -/
def pin (z : ℕ) (R : Finset ℕ → ℕ) (I : Finset ℕ) : ℕ :=
  min (R I) (R (both z I) - 1)

/-- With a nonloop among the pair, the second term of the minimum has
positive rank before the subtraction. -/
theorem Rank.both_pos (hr : Rank R) (hp : 0 < R {0,z}) (I : Finset ℕ) :
    0 < R (both z I) := hp.trans_le (hr.mono (pair_sub_both z I))

/-- The rank construction preserves monotonicity and submodularity.
In the mixed case use the old inequality on I and J with both points
adjoined to J. Their intersection contains the old intersection. -/
theorem Rank.pin_rank (hr : Rank R) (hp : 0 < R {0,z}) : Rank (pin z R) := by
  refine ⟨fun _ _ h => min_le_min (hr.mono h) (Nat.sub_le_sub_right
    (hr.mono (both_mono z h)) _), ?_⟩
  intro I J
  have same := hr.sub I J
  have enlarged := hr.sub (both z I) (both z J)
  have left := hr.sub (both z I) J
  have right := hr.sub I (both z J)
  have e : both z I ∪ both z J = both z (I ∪ J) := by ext; simp [both]
  have f : both z I ∩ both z J = both z (I ∩ J) := by ext; simp [both]; tauto
  have g : both z I ∪ J = both z (I ∪ J) := by ext; simp [both]
  have h : I ∪ both z J = both z (I ∪ J) := by ext; simp [both]
  rw [e,f] at enlarged
  rw [g] at left
  rw [h] at right
  have := hr.mono (show I ∩ J ⊆ both z I ∩ J by
    intro i hi
    exact mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp hi).1),
      (mem_inter.mp hi).2⟩)
  have := hr.mono (show I ∩ J ⊆ I ∩ both z J by
    intro i hi
    exact mem_inter.mpr ⟨(mem_inter.mp hi).1,
      mem_insert_of_mem (mem_insert_of_mem (mem_inter.mp hi).2)⟩)
  have := hr.both_pos hp (I ∪ J)
  have := hr.both_pos hp (I ∩ J)
  unfold pin
  omega

/-- The unit bound on rank increments is preserved. -/
theorem UnitRank.pin_unit (h : UnitRank R) (z : ℕ) : UnitRank (pin z R) := by
  intro I J
  have hs : both z J \ both z I ⊆ J \ I := by
    intro i hi
    simp [both] at hi
    simp
    tauto
  have := card_le_card hs
  have := h I J
  have := h (both z I) (both z J)
  unfold pin
  omega

/-- Adjoining a point increases rank by at most one. -/
theorem UnitRank.insert_le (h : UnitRank R) (I : Finset ℕ) (i : ℕ) :
    R (insert i I) ≤ R I + 1 := by
  have hs : insert i I \ I ⊆ {i} := by
    intro j hj
    exact mem_singleton.mpr ((mem_insert.mp (mem_sdiff.mp hj).1).resolve_right
      (mem_sdiff.mp hj).2)
  exact (h _ _).trans (Nat.add_le_add_left (by simpa using card_le_card hs) _)

/-- For an old set meeting both endpoints, the new rank of the set after
removing z is the old rank minus one. -/
theorem pin_of_zero (h : UnitRank R) (hi : 0 ∈ I) (z : ℕ) :
    pin z R I = R (insert z I) - 1 := by
  rw [pin,both,insert_eq_of_mem (mem_insert_of_mem hi)]
  exact min_eq_right (by have := h.insert_le I z; omega)

/-- The identified ground set has rank one lower. -/
theorem Positroid.pin_full (hr : Positroid (insert z A) (k+1) R) (h : Ends A z) :
    pin z R A = k := by rw [pin_of_zero hr.unit h.first,hr.full,Nat.add_sub_cancel]

end SymFun.HookRibbon.Circle
