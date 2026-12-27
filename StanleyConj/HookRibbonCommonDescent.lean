import StanleyConj.HookRibbonCommonDuplicate
import StanleyConj.HookRibbonEnvelope
import StanleyConj.HookRibbonTruncate

/-!
# Strict decrease of the cyclic ranks

For `rank_descent.md` at `ded2ba2`, replace each proposed rank by the
positroid of its interval bounds after the two tests have been checked.
The test inequalities can only improve. The new sum of cyclic ranks is
strictly smaller and a solution for the new positroid still solves the
old problem.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A K : Finset ℕ} {R S : Finset ℕ → ℕ} {k i j : ℕ} {t u x : ℕ → ℕ}

/-- Sum of the ranks over all cyclic intervals of A. We count
each subset once, even when it has several descriptions. -/
noncomputable def cyclicSum (A : Finset ℕ) (R : Finset ℕ → ℕ) : ℕ := by
  classical
  exact ∑ I ∈ A.powerset with Cyclic A I, R I

/-- A new rank S on the same points that respects every previous
interval bound and strictly lowers at least one. The basis test for
S is not required at this stage. -/
structure RankDecrease (A : Finset ℕ) (k : ℕ) (R S : Finset ℕ → ℕ) : Prop where
  /-- The new function is monotone and submodular. -/
  rank : Rank S
  /-- Each point adds at most one unit. -/
  unit : UnitRank S
  /-- Normalization at the empty set. -/
  zero : S ∅ = 0
  /-- The rank of the full circle is unchanged. -/
  full : S A = k
  /-- No cyclic rank increases. -/
  le : ∀ I, Cyclic A I → S I ≤ R I
  /-- Some cyclic rank falls. -/
  drop : ∃ I, Cyclic A I ∧ S I < R I

/-- Taking the positroid of the new cyclic bounds preserves the
strict decrease and both rank tests. -/
theorem RankDecrease.positroid (d : RankDecrease A k R S)
    (tst : RankTest A S t) (ust : RankTest A S u) :
    ∃ Q, Positroid A k Q ∧ cyclicSum A Q < cyclicSum A R ∧
      (∀ I, Cyclic A I → Q I ≤ R I) ∧ RankTest A Q t ∧ RankTest A Q u := by
  classical
  obtain ⟨Q,hq,weak,eq⟩ := d.rank.exists_positroid (A := A) d.unit d.zero
  rw [d.full] at hq
  have le (I) (c : Cyclic A I) := (eq I c).le.trans (d.le I c)
  refine ⟨Q,hq,?_,le,tst.mono weak,ust.mono weak⟩
  unfold cyclicSum
  apply sum_lt_sum
  · intro I hi
    exact le I (mem_filter.mp hi).2
  obtain ⟨I,c,lt⟩ := d.drop
  exact ⟨I,mem_filter.mpr ⟨mem_powerset.mpr c.1,c⟩,(eq I c).trans_lt lt⟩

/-- Returning to the original family needs only its basis test and
the new interval bounds. The connected incidence graph is unchanged. -/
theorem Vertex.of_cyclic_le (v : Vertex A k S t x) (h : Positroid A k R)
    (le : ∀ I, Cyclic A I → S I ≤ R I) : Vertex A k R t x :=
  ⟨(family_iff_intervals h.unit h.test).mpr
    ⟨v.1.1,v.1.2.1,fun I c => (v.1.2.2 I c.1).trans (le I c)⟩,v.2⟩

/-- Duplicating the predecessor decreases the rank of the adjacent
pair and respects all other cyclic bounds. -/
theorem ShortDependence.duplicate_decrease (d : ShortDependence A R j i K)
    (h : Positroid A k R) : RankDecrease A k R (duplicateRank i j R) :=
  ⟨h.toRank.image_rank _,h.unit.image_rank _,by simp [duplicateRank,h.empty],
    d.duplicate_full.trans h.full,fun _ c => d.duplicate_le h c,
    {j,i},d.step.pair,d.duplicate_drop h⟩

/-- The point at infinity makes i a coloop. The rank falls on
the interval consisting of all other points. -/
theorem ShortDependence.truncate_decrease (d : ShortDependence A R j i K)
    (h : Positroid A k R) : RankDecrease A k R (truncateRank i j R) := by
  have pair : R {i,j} = 2 := by rw [pair_comm]; exact d.pair_rank
  have del := d.erase_rank.trans h.full
  exact ⟨h.toRank.truncate_rank pair,h.truncate_unit pair,h.truncate_empty i j,
    h.truncate_full d.step.right d.step.left pair del,
    fun _ c => h.truncate_cyclic_le pair (fun _ => d.independent_or_spans h.toRank) c,
    A.erase i,cyclic_erase d.step.right,h.truncate_drop d.step.right d.step.left pair del⟩

/-- **Strict descent for two prescribed partitions.** Given the
tightened rank C and its loss bound, one of C, duplication and
truncation yields a smaller positroid meeting both tests. -/
theorem ShortDependence.descend (d : ShortDependence A R j i K)
    (h : Positroid A k R) {C : Finset ℕ → ℕ} (dec : RankDecrease A k R C)
    (loss : LossBound A R C fun X =>
      FiniteLoss R i j X ∧ R (X.erase i) < R (insert j (X.erase i)))
    (ht : RankTest A R t) (hu : RankTest A R u) :
    ∃ Q, Positroid A k Q ∧ cyclicSum A Q < cyclicSum A R ∧
      (∀ I, Cyclic A I → Q I ≤ R I) ∧ RankTest A Q t ∧ RankTest A Q u := by
  have pair : R {i,j} = 2 := by rw [pair_comm]; exact d.pair_rank
  have bounds : ThreeLossBounds A R i j (duplicateRank i j R) C (truncateRank i j R) := by
    refine ⟨h.duplicate_loss i j,loss,?_⟩
    intro X _ lt
    obtain ⟨m,e,l⟩ := h.truncate_loss pair lt
    exact ⟨l,m,e⟩
  rcases bounds.choose h.toRank h.unit pair ht hu with p|c|z
  · exact (d.duplicate_decrease h).positroid p.1 p.2
  · exact dec.positroid c.1 c.2
  · exact (d.truncate_decrease h).positroid z.1 z.2

end SymFun.HookRibbon.Circle
