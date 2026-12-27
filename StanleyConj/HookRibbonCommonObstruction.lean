import StanleyConj.HookRibbonCommonTight

/-!
# A partition excludes at most one of three rank changes

The three changes correspond to the two finite parameters and the point
at infinity in §5 of `common_complement.md` at `91c3699` (unpublished).
The argument here is entirely in terms of ranks. A failure at a finite
parameter requires a tight set X with i a coloop in X, and with j
spanned by X. The two possibilities differ according as j is or is not
spanned after removing i. At infinity, a failure requires a tight set
avoiding i but spanning both i and j.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A X Y : Finset ℕ} {R : Finset ℕ → ℕ} {t : ℕ → ℕ} {i j : ℕ}

/-- Necessary properties of a set losing rank at a finite parameter.
The point i contributes one unit to the rank of X and j contributes
nothing further. -/
structure FiniteLoss (R : Finset ℕ → ℕ) (i j : ℕ) (X : Finset ℕ) : Prop where
  /-- Only sets containing the modified point can lose rank. -/
  mem : i ∈ X
  /-- Removing the point strictly lowers rank. -/
  strict : R (X.erase i) < R X
  /-- The preceding point is already spanned. -/
  span : R (insert j X) = R X

/-- A set losing rank at infinity must avoid i and span the two
points defining the line. -/
def InfinityLoss (R : Finset ℕ → ℕ) (i j : ℕ) (Y : Finset ℕ) : Prop :=
  i ∉ Y ∧ R (insert i (insert j Y)) = R Y

/-- **The two finite obstructions are incompatible.** The sets meet
at i, so they are modular. In the first set j is already spanned after
removing i. In the second it would raise rank after the removal.
Applying submodularity to those two sets with j adjoined contradicts
modularity. -/
theorem RankTight.finite_exclusive (hx : RankTight A R t X) (hy : RankTight A R t Y)
    (test : RankTest A R t) (r : Rank R) (u : UnitRank R)
    (x : FiniteLoss R i j X) (y : FiniteLoss R i j Y)
    (px : R (insert j (X.erase i)) = R (X.erase i))
    (cy : R (Y.erase i) < R (insert j (Y.erase i))) : False := by
  have h := hx.modular_bound hy test ⟨i,mem_inter.mpr ⟨x.mem,y.mem⟩⟩
  have small : (X ∩ Y).erase i ⊆ Y.erase i := erase_subset_erase _ inter_subset_right
  have inc := r.insert_strict_of_subset small cy
  have unit := u.insert_le ((X ∩ Y).erase i) i
  rw [insert_erase (mem_inter.mpr ⟨x.mem,y.mem⟩)] at unit
  have bd : R (X ∪ Y) + R (insert j ((X ∩ Y).erase i)) ≤
      R (insert j (X.erase i)) + R (insert j Y) := by
    apply r.subsets_bound
    · intro z hz
      by_cases e : z = i
      · exact mem_union_right _ (mem_insert_of_mem (e.symm ▸ y.mem))
      rcases mem_union.mp hz with l|m
      · exact mem_union_left _ (mem_insert_of_mem (mem_erase.mpr ⟨e,l⟩))
      · exact mem_union_right _ (mem_insert_of_mem m)
    · exact subset_inter (insert_subset_insert j (erase_subset_erase _ inter_subset_left))
        (insert_subset_insert j (small.trans (erase_subset ..)))
  rw [px,y.span] at bd
  have := x.strict
  omega

/-- **The obstruction at infinity is incompatible with either finite
obstruction.** Both sets span the independent pair i,j. This costs
two units of rank for disjoint sets. For intersecting sets modularity
already fails because i raises rank on their intersection. -/
theorem RankTight.infinity_exclusive (hx : RankTight A R t X) (hy : RankTight A R t Y)
    (test : RankTest A R t) (r : Rank R) (pair : R {i,j} = 2)
    (x : FiniteLoss R i j X) (y : InfinityLoss R i j Y) : False := by
  have u : X ∪ Y ⊆ insert j X ∪ insert i (insert j Y) :=
    union_subset_union (subset_insert ..) ((subset_insert ..).trans (subset_insert ..))
  rcases eq_empty_or_nonempty (X ∩ Y) with e|ne
  · have both : {i,j} ⊆ insert j X ∩ insert i (insert j Y) := by
      simp [insert_subset_iff,x.mem]
    have bd := r.subsets_bound u both
    rw [pair,x.span,y.2] at bd
    have := hx.disjoint_bound hy test e
    omega
  · have sub : X ∩ Y ⊆ X.erase i := by
      intro z hz
      exact mem_erase.mpr ⟨fun e => y.1 (e ▸ (mem_inter.mp hz).2),(mem_inter.mp hz).1⟩
    have inc := r.insert_strict_of_subset (i := i) sub (by rw [insert_erase x.mem]; exact x.strict)
    have both : insert i (X ∩ Y) ⊆ insert j X ∩ insert i (insert j Y) := by
      apply insert_subset
      · exact mem_inter.mpr ⟨mem_insert_of_mem x.mem,mem_insert_self ..⟩
      exact subset_inter (inter_subset_left.trans (subset_insert ..))
        (inter_subset_right.trans ((subset_insert ..).trans (subset_insert ..)))
    have bd := r.subsets_bound u both
    rw [x.span,y.2] at bd
    have := hx.modular_bound hy test ne
    omega

end SymFun.HookRibbon.Circle
