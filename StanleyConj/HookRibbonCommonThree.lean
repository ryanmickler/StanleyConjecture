import StanleyConj.HookRibbonCommonObstruction

/-!
# Choosing a rank change for two prescribed partitions

A combinatorial version of the parameter choice in §5 of
`common_complement.md` at `91c3699`. For each of three proposed ranks it
suffices to locate the sets losing rank, and to show that the loss on
each such set is one. The choice itself needs neither realizability nor
interval bounds.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A : Finset ℕ} {R P C D : Finset ℕ → ℕ} {t u : ℕ → ℕ} {i j : ℕ}

/-- Bounds on the losses for one rank change. We specify only the
necessary condition W on sets losing rank. -/
def LossBound (A : Finset ℕ) (R S : Finset ℕ → ℕ) (W : Finset ℕ → Prop) : Prop :=
  ∀ X ⊆ A, S X < R X → S X + 1 = R X ∧ W X

/-- If a change breaks the rank test, a tight set witnesses the
specified kind of loss. -/
theorem LossBound.witness {W : Finset ℕ → Prop} (loss : LossBound A R P W)
    (test : RankTest A R t) (bad : ¬ RankTest A P t) :
    ∃ X, RankTight A R t X ∧ W X := by
  have bound : ∀ X ⊆ A, R X ≤ P X + 1 := by
    intro X sub
    by_cases h : P X < R X
    · exact (loss X sub h).1.ge
    omega
  obtain ⟨X,hx,e⟩ := test.exists_tight_of_failure bound bad
  exact ⟨X,hx,(loss X hx.sub e).2⟩

/-- The loss conditions for duplicating the preceding point P,
tightening a dependent interval C, and truncating along the pair D.
The letters denote the three new rank functions. -/
structure ThreeLossBounds (A : Finset ℕ) (R : Finset ℕ → ℕ) (i j : ℕ)
    (P C D : Finset ℕ → ℕ) : Prop where
  /-- Duplicating j can lose rank only where j is already
  spanned without i. -/
  parallel : LossBound A R P fun X =>
    FiniteLoss R i j X ∧ R (insert j (X.erase i)) = R (X.erase i)
  /-- The interval change can lose rank only where j requires i. -/
  interval : LossBound A R C fun X =>
    FiniteLoss R i j X ∧ R (X.erase i) < R (insert j (X.erase i))
  /-- The truncation can lose rank only away from i on a set
  spanning both points. -/
  infinity : LossBound A R D (InfinityLoss R i j)

/-- A single partition passes at least two of the three tests. -/
theorem ThreeLossBounds.two (h : ThreeLossBounds A R i j P C D)
    (r : Rank R) (unit : UnitRank R) (pair : R {i,j} = 2) (test : RankTest A R t) :
    (RankTest A P t ∧ RankTest A C t) ∨ (RankTest A P t ∧ RankTest A D t) ∨
      (RankTest A C t ∧ RankTest A D t) := by
  by_cases d : RankTest A D t
  · by_cases p : RankTest A P t
    · exact .inr (.inl ⟨p,d⟩)
    refine .inr (.inr ⟨?_,d⟩)
    by_contra c
    obtain ⟨X,hx,x,px⟩ := h.parallel.witness test p
    obtain ⟨Y,hy,y,cy⟩ := h.interval.witness test c
    exact hx.finite_exclusive hy test r unit x y px cy
  obtain ⟨Y,hy,y⟩ := h.infinity.witness test d
  refine .inl ⟨?_,?_⟩
  · by_contra p
    obtain ⟨X,hx,x,_⟩ := h.parallel.witness test p
    exact hx.infinity_exclusive hy test r pair x y
  · by_contra c
    obtain ⟨X,hx,x,_⟩ := h.interval.witness test c
    exact hx.infinity_exclusive hy test r pair x y

/-- **Simultaneous choice for two partitions.** At least one of
the three rank changes preserves both rank tests. Neither partition
has to be noncrossing. -/
theorem ThreeLossBounds.choose (h : ThreeLossBounds A R i j P C D)
    (r : Rank R) (unit : UnitRank R) (pair : R {i,j} = 2)
    (ht : RankTest A R t) (hu : RankTest A R u) :
    (RankTest A P t ∧ RankTest A P u) ∨ (RankTest A C t ∧ RankTest A C u) ∨
      (RankTest A D t ∧ RankTest A D u) := by
  have a := h.two r unit pair ht
  have b := h.two r unit pair hu
  rcases a with ⟨p,c⟩|⟨p,d⟩|⟨c,d⟩ <;> rcases b with ⟨p',c'⟩|⟨p',d'⟩|⟨c',d'⟩
  · exact .inl ⟨p,p'⟩
  · exact .inl ⟨p,p'⟩
  · exact .inr (.inl ⟨c,c'⟩)
  · exact .inl ⟨p,p'⟩
  · exact .inl ⟨p,p'⟩
  · exact .inr (.inr ⟨d,d'⟩)
  · exact .inr (.inl ⟨c,c'⟩)
  · exact .inr (.inr ⟨d,d'⟩)
  · exact .inr (.inl ⟨c,c'⟩)

end SymFun.HookRibbon.Circle
