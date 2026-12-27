import StanleyConj.HookRibbonCommonThree
import StanleyConj.HookRibbonExchange

/-!
# Duplicating the predecessor in a shortest dependent interval

This is change P of `rank_descent.md` at `ded2ba2`. The new rank is the old rank
of an image, so the construction makes sense without choosing a representation. A
set losing rank must span the preceding point even after removing the modified
point.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A B K : Finset ℕ} {R : Finset ℕ → ℕ} {k i j : ℕ}

/-- The rank axioms of monotonicity and submodularity hold after
mapping the points of every set by the same function. -/
theorem Rank.image_rank (h : Rank R) (f : ℕ → ℕ) :
    Rank (fun X => R (X.image f)) := by
  refine ⟨fun _ _ sub => h.mono (image_mono f sub),?_⟩
  intro X Y
  rw [image_union]
  exact (Nat.add_le_add_left (h.mono (image_inter_subset f X Y)) _).trans (h.sub _ _)

/-- Moving the points by any map preserves the unit bound. -/
theorem UnitRank.image_rank (h : UnitRank R) (f : ℕ → ℕ) :
    UnitRank (fun X => R (X.image f)) := by
  intro X Y
  have sub : Y.image f \ X.image f ⊆ (Y \ X).image f := by
    intro w hw
    obtain ⟨m,n⟩ := mem_sdiff.mp hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp m
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hz,fun e => n (mem_image_of_mem f e)⟩)
  exact (h _ _).trans (Nat.add_le_add_left ((card_le_card sub).trans card_image_le) _)

/-- Replace i by a parallel copy of j. The new rank counts both
copies through the same original point. -/
def duplicateRank (i j : ℕ) (R : Finset ℕ → ℕ) (X : Finset ℕ) : ℕ :=
  R (X.image fun z => if z = i then j else z)

/-- Sets omitting i are unchanged by duplication. -/
theorem duplicate_image (j : ℕ) (m : i ∉ B) :
    B.image (fun z => if z = i then j else z) = B := by
  calc
    _ = B.image id := image_congr fun z hz => by
      simp [show z ≠ i from fun a => m (a ▸ hz)]
    _ = B := image_id

/-- The rank is unchanged on sets omitting i. -/
theorem duplicateRank_of_notMem (R : Finset ℕ → ℕ) (j : ℕ) (m : i ∉ B) :
    duplicateRank i j R B = R B :=
  congrArg R (duplicate_image j m)

/-- The rank on a set containing i is obtained by replacing i by j. -/
theorem duplicateRank_of_mem (R : Finset ℕ → ℕ) (j : ℕ) (m : i ∈ B) :
    duplicateRank i j R B = R (insert j (B.erase i)) := by
  have e : (B.erase i).image (fun z => if z = i then j else z) = B.erase i :=
    duplicate_image j (notMem_erase _ _)
  unfold duplicateRank
  conv => lhs; rw [← insert_erase m,image_insert,e]
  simp

/-- The loss condition for P. Rank falls by exactly one, i is a
coloop on the set, and the remaining set spans j. -/
theorem Positroid.duplicate_loss (h : Positroid A k R) (i j : ℕ) :
    LossBound A R (duplicateRank i j R) fun X =>
      FiniteLoss R i j X ∧ R (insert j (X.erase i)) = R (X.erase i) := by
  intro X _ drop
  have m : i ∈ X := by
    by_contra n
    exact drop.ne (duplicateRank_of_notMem R j n)
  rw [duplicateRank_of_mem R j m] at drop ⊢
  have l := h.mono (subset_insert j (X.erase i))
  have u := h.unit.insert_le (X.erase i) i
  rw [insert_erase m] at u
  have span : R (insert j (X.erase i)) = R (X.erase i) := by omega
  exact ⟨by omega,⟨m,by omega,h.toRank.span_mono (erase_subset ..) span⟩,span⟩

/-- The cyclic rank bounds hold for P. Only intervals starting
at i and omitting j need the shortest-interval exchange. -/
theorem ShortDependence.duplicate_le (d : ShortDependence A R j i K)
    (h : Positroid A k R) (c : Cyclic A B) : duplicateRank i j R B ≤ R B := by
  by_cases m : i ∈ B
  · rw [duplicateRank_of_mem R j m]
    by_cases n : j ∈ B
    · exact h.mono (insert_subset n (erase_subset ..))
    exact (d.replace_interval h c m n).le
  exact (duplicateRank_of_notMem R j m).le

/-- Duplication preserves the full rank, since i is not a coloop. -/
theorem ShortDependence.duplicate_full (d : ShortDependence A R j i K) :
    duplicateRank i j R A = R A := by
  rw [duplicateRank_of_mem R j d.step.right,
    insert_eq_of_mem (mem_erase.mpr ⟨d.step.ne,d.step.left⟩),d.erase_rank]

/-- Duplication lowers the rank of the first pair of the interval. -/
theorem ShortDependence.duplicate_drop (d : ShortDependence A R j i K)
    (h : Positroid A k R) : duplicateRank i j R {j,i} < R {j,i} := by
  rw [duplicateRank_of_mem R j (by simp : i ∈ ({j,i} : Finset ℕ)),d.pair_rank]
  have le := h.unit.le_card h.empty {j}
  simp [d.step.ne,erase_insert_of_ne] at le ⊢
  exact Nat.lt_succ_of_le le

end SymFun.HookRibbon.Circle
