import StanleyConj.HookRibbonCommonRank
import StanleyConj.HookRibbonConnectedPin

/-!
# Tight sets for the common-complement rank test

The rank inequalities in §1 of `common_complement.md` at `91c3699` have
a useful consequence for a direct proof by matroid operations.
Intersecting tight sets are modular for the column rank. Disjoint tight
sets have rank defect at most one. These two bounds will take the place
of linearity of the two determinants in §5.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A X Y : Finset ℕ} {R S : Finset ℕ → ℕ} {t : ℕ → ℕ} {i j : ℕ}

/-- A tight set is a nonempty subset on which the two ranks
exceed the number of points by exactly one. -/
structure RankTight (A : Finset ℕ) (R : Finset ℕ → ℕ) (t : ℕ → ℕ)
    (X : Finset ℕ) : Prop where
  /-- All points lie on the circle. -/
  sub : X ⊆ A
  /-- The empty set is excluded from the test. -/
  ne : X.Nonempty
  /-- Equality in the test with the integer lower bound. -/
  eq : R X + count t X = X.card + 1

/-- A rank change that loses at most one unit on each set can
violate a previously valid test only on a tight set losing a unit. -/
theorem RankTest.exists_tight_of_failure (test : RankTest A R t)
    (loss : ∀ X ⊆ A, R X ≤ S X + 1) (bad : ¬ RankTest A S t) :
    ∃ X, RankTight A R t X ∧ S X < R X := by
  unfold RankTest at bad
  push Not at bad
  obtain ⟨X,sub,ne,fail⟩ := bad
  have := test X sub ne
  have := loss X sub
  exact ⟨X,⟨sub,ne,by omega⟩,by omega⟩

/-- Block counts are submodular, since a block meeting the
intersection meets each set separately. -/
theorem count_submodular (t : ℕ → ℕ) (X Y : Finset ℕ) :
    count t (X ∪ Y) + count t (X ∩ Y) ≤ count t X + count t Y := by
  unfold count
  rw [image_union, ← card_union_add_card_inter (X.image t) (Y.image t)]
  exact Nat.add_le_add_left (card_le_card (image_inter_subset t X Y)) _

/-- For any two tight sets the rank of their union is at least
the sum of their ranks minus one if they are disjoint. -/
theorem RankTight.disjoint_bound (hx : RankTight A R t X) (hy : RankTight A R t Y)
    (test : RankTest A R t) (e : X ∩ Y = ∅) :
    R X + R Y ≤ R (X ∪ Y) + 1 := by
  have a := test _ (union_subset hx.sub hy.sub) (hx.ne.mono subset_union_left)
  have b := count_submodular t X Y
  have c := card_union_add_card_inter X Y
  rw [e,card_empty] at c
  have := hx.eq
  have := hy.eq
  omega

/-- Overlapping tight sets must give equality in submodularity.
This is the inequality in the direction supplied by the rank test. -/
theorem RankTight.modular_bound (hx : RankTight A R t X) (hy : RankTight A R t Y)
    (test : RankTest A R t) (ne : (X ∩ Y).Nonempty) :
    R X + R Y ≤ R (X ∪ Y) + R (X ∩ Y) := by
  have a := test _ (union_subset hx.sub hy.sub) (hx.ne.mono subset_union_left)
  have b := test _ (Subset.trans inter_subset_left hx.sub) ne
  have c := count_submodular t X Y
  have d := card_union_add_card_inter X Y
  have := hx.eq
  have := hy.eq
  omega

/-- Adding a point that raises rank on Y also raises rank on
every smaller set X. -/
theorem Rank.insert_strict_of_subset (r : Rank R) (s : X ⊆ Y)
    (e : R Y < R (insert i Y)) : R X < R (insert i X) := by
  have a := r.sub (insert i X) Y
  rw [insert_union,union_eq_right.mpr s] at a
  have b := r.mono (show X ⊆ insert i X ∩ Y from subset_inter (subset_insert ..) s)
  omega

/-- Submodularity with lower bounds on the union and intersection
given by arbitrary subsets. This lets us add already spanned points
to either side without having to compute the entire intersection. -/
theorem Rank.subsets_bound (r : Rank R) {U V : Finset ℕ}
    (u : U ⊆ X ∪ Y) (v : V ⊆ X ∩ Y) : R U + R V ≤ R X + R Y :=
  (Nat.add_le_add (r.mono u) (r.mono v)).trans (r.sub X Y)

end SymFun.HookRibbon.Circle
