import StanleyConj.HookRibbonTightenViolation
import StanleyConj.HookRibbonCommonThree

/-!
# Loss of one rank at the second finite parameter

The interval obstruction in `ThreeLossBounds`. We work entirely with
ranks and bases for the second finite change of *A common complement
from two rank tests*, unpublished `common_complement.md` at `91c3699`,
§5. The conclusion concerns arbitrary subsets of A, including those
which are not cyclic intervals.
-/

namespace SymFun.HookRibbon.Circle.Tighten

open Finset

variable {A X T B K : Finset ℕ} {R : Finset ℕ → ℕ} {i j k : ℕ}

/-- On a set losing rank, every old basis extending a basis of X
is excluded. In particular it omits j and its deletion of i does
not span j. -/
theorem loss_basis (h : ShortDependence A R j i K) (r : Positroid A k R)
    (lt : rank A k R i j K X < R X) (tx : T ⊆ X) (ts : T.card = R X)
    (tb : T ⊆ B) (ba : B ⊆ A) (ind : R B = B.card) (size : B.card = R A) :
    j ∉ B ∧ R (B.erase i) < R (insert j (B.erase i)) := by
  have bad : ¬ Feasible A k (bounds A R i j K) B :=
    fun f => lt.not_ge (ts.symm.trans_le (lower_of_subset f tb tx))
  exact (excluded_basis h r ba ind (size.trans r.full) bad).2

/-- Loss implies that X spans j. Otherwise a basis of X could be
extended first by j and then to a whole basis containing j. -/
theorem loss_span (h : ShortDependence A R j i K) (r : Positroid A k R)
    (xa : X ⊆ A) (lt : rank A k R i j K X < R X)
    (tx : T ⊆ X) (ind : R T = T.card) (ts : T.card = R X) : R (insert j X) = R X := by
  refine le_antisymm (le_of_not_gt fun inc => ?_) (r.mono (subset_insert ..))
  have up := r.toRank.insert_strict_of_subset tx inc
  have out : j ∉ T := fun e => up.ne (by rw [insert_eq_of_mem e])
  have ind' : R (insert j T) = (insert j T).card := by
    refine le_antisymm (r.unit.le_card r.empty _) ?_
    rw [card_insert_of_notMem out,← ind]
    exact up
  obtain ⟨B,tb,ba,bi,bs⟩ := r.toRank.extend_basis r.unit
    (insert_subset h.step.left (tx.trans xa)) ind'
  exact (loss_basis h r lt tx ts ((subset_insert ..).trans tb) ba bi bs).1
    (tb (mem_insert_self ..))

/-- Removing i from a basis of X gives full rank on the deletion
when X loses rank. The exchange for an excluded extending basis
then forces j to increase the rank of the deletion of X itself. -/
theorem loss_erase (h : ShortDependence A R j i K) (r : Positroid A k R)
    (xa : X ⊆ A) (lt : rank A k R i j K X < R X)
    (tx : T ⊆ X) (ind : R T = T.card) (ts : T.card = R X) :
    R (X.erase i) < R (insert j (X.erase i)) := by
  obtain ⟨B,tb,ba,bi,bs⟩ := r.toRank.extend_basis r.unit (tx.trans xa) ind
  have inc := (loss_basis h r lt tx ts tb ba bi bs).2
  have up := r.toRank.insert_strict_of_subset (erase_subset_erase i tb) inc
  have lower : R (X.erase i) ≤ R (T.erase i) := by
    have := erase_le_rank h r xa
    have := r.unit.indep_subset r.empty ind (erase_subset i T)
    by_cases e : i ∈ T
    · have := card_erase_add_one e
      omega
    rw [erase_eq_of_notMem e,ind]
    omega
  exact (lower.trans_lt up).trans_le (r.mono (insert_subset_insert j (erase_subset_erase i tx)))

/-- **The interval loss bound.** Loss on X is exactly one. It
requires i to be a coloop of X and j to be spanned by X but
not by X with i removed. -/
theorem lossBound (h : ShortDependence A R j i K) (r : Positroid A k R) :
    LossBound A R (rank A k R i j K) (fun X =>
      FiniteLoss R i j X ∧ R (X.erase i) < R (insert j (X.erase i))) := by
  intro X xa lt
  have lower := erase_le_rank h r xa
  have strict := lower.trans_lt lt
  have ix : i ∈ X := by
    by_contra out
    rw [erase_eq_of_notMem out] at strict
    exact (lt_irrefl _ strict)
  have one := r.unit.insert_le (X.erase i) i
  rw [insert_erase ix] at one
  obtain ⟨T,_,tx,ind,ts⟩ := r.toRank.extend_basis r.unit (empty_subset X) (by simp [r.empty])
  exact ⟨by omega,⟨ix,strict,loss_span h r xa lt tx ind ts⟩,loss_erase h r xa lt tx ind ts⟩

end SymFun.HookRibbon.Circle.Tighten
