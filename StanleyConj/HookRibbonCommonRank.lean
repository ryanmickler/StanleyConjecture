import StanleyConj.HookRibbonConnectedForest

/-!
# Rank tests for two partitions to have a common complement

The common-complement proof at `common_complement.md` at `91c3699`, §1,
asks for a strict rank inequality on every nonempty subset. We prove
necessity and identify the test at the block rank of a partition with
the incidence tree condition. The sufficiency of the two tests for a
general positroid is given a separate statement.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A B : Finset ℕ} {k : ℕ} {R : Finset ℕ → ℕ} {t u x : ℕ → ℕ}

/-- Condition (1) of the common-complement proof. The column rank R
plus the number of blocks meeting B must exceed the size of B.
Test every nonempty subset of the circle, including the full set. -/
def RankTest (A : Finset ℕ) (R : Finset ℕ → ℕ) (t : ℕ → ℕ) : Prop :=
  ∀ B ⊆ A, B.Nonempty → B.card < R B + count t B

/-- The rank test is preserved on replacing a column matroid by
one of weakly greater rank on each subset. -/
theorem RankTest.mono {S : Finset ℕ → ℕ} (h : RankTest A R t)
    (le : ∀ B ⊆ A, R B ≤ S B) : RankTest A S t :=
  fun B sub ne => lt_of_lt_of_le (h B sub ne) (Nat.add_le_add_right (le B sub) _)

/-- A complement in the family gives the rank inequality on every
nonempty subset, since those edges form a forest. -/
theorem Vertex.rankTest (h : Vertex A k R t x) : RankTest A R t := by
  have tree : Complementary A t x := ⟨by rw [h.1.2.1]; exact h.2.1,h.2.2⟩
  exact RankTest.mono (R := count x) (fun _ sub ne => tree.forest sub ne) h.1.2.2

/-- Counting blocks across two disjoint unions of whole blocks loses
no block. This applies to both partitions on a union of components. -/
theorem count_split_invariant {P : ℕ → Prop} [DecidablePred P] (h : Invariant A x P) :
    count x (A.filter P) + count x (A.filter fun i => ¬ P i) = count x A := by
  unfold count
  have sep : Disjoint ((A.filter P).image x) ((A.filter fun i => ¬ P i).image x) := by
    rw [disjoint_left]
    intro b hb hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    obtain ⟨j,hj,eq⟩ := mem_image.mp hc
    obtain ⟨ai,pi⟩ := mem_filter.mp hi
    obtain ⟨aj,pj⟩ := mem_filter.mp hj
    exact pj ((h ai aj eq.symm).mp pi)
  rw [← card_union_of_disjoint sep,← image_union,filter_union_filter_not_eq]

/-- When the block counts add to one more than the number of
points, the strict inequalities for the two block ranks are
equivalent to complementarity. A proper union of components
would make the sum of two of the inequalities impossible. -/
theorem complementary_iff_rankTest (size : count x A + count t A = A.card + 1) :
    Complementary A t x ↔ RankTest A (count x) t := by
  classical
  refine ⟨fun h _ sub ne => h.forest sub ne,fun test => ⟨size,?_⟩⟩
  intro P ht hx i hi j hj
  have same (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) (pi : P i) (nj : ¬ P j) : False := by
    have l := test _ (filter_subset P A) ⟨i,mem_filter.mpr ⟨hi,pi⟩⟩
    have r := test _ (filter_subset (fun v => ¬ P v) A) ⟨j,mem_filter.mpr ⟨hj,nj⟩⟩
    have := count_split_invariant ht
    have := count_split_invariant hx
    have := card_filter_add_card_filter_not (s := A) P
    omega
  exact ⟨fun pi => Classical.byContradiction fun nj => same i j hi hj pi nj,
    fun pj => Classical.byContradiction fun ni => same j i hj hi pj ni⟩

/-- The sufficiency direction of the rank criterion of §1 for a
specified rank function. The two given partitions need not be
noncrossing. The requested common complement must belong to the
noncrossing family. -/
def CommonRankSuffices (A : Finset ℕ) (k : ℕ) (R : Finset ℕ → ℕ) : Prop :=
  ∀ t u, k + count t A = A.card + 1 → k + count u A = A.card + 1 →
    RankTest A R t → RankTest A R u →
    ∃ x, Vertex A k R t x ∧ Vertex A k R u x

/-- The common partner assertion (CP) of `shelling.md`, §2 at
`97ba2b1`, for one family. The existence of the two individual
complements includes the required counts of blocks. -/
def CommonPartner (A : Finset ℕ) (k : ℕ) (R : Finset ℕ → ℕ) : Prop :=
  ∀ t u, (∃ x, Vertex A k R t x) → (∃ y, Vertex A k R u y) →
    ∃ z, Vertex A k R t z ∧ Vertex A k R u z

/-- Under sufficiency, the two rank tests characterize existence
of a common complement. -/
theorem CommonRankSuffices.iff (h : CommonRankSuffices A k R)
    (ht : k + count t A = A.card + 1) (hu : k + count u A = A.card + 1) :
    (∃ x, Vertex A k R t x ∧ Vertex A k R u x) ↔ RankTest A R t ∧ RankTest A R u := by
  constructor
  · rintro ⟨_,v,w⟩
    exact ⟨v.rankTest,w.rankTest⟩
  · exact fun e => h t u ht hu e.1 e.2

/-- Sufficiency implies (CP) by applying necessity to the two
given witnesses separately. -/
theorem CommonRankSuffices.partner (h : CommonRankSuffices A k R) :
    CommonPartner A k R := by
  rintro t u ⟨x,v⟩ ⟨y,w⟩
  exact h t u v.2.1 w.2.1 v.rankTest w.rankTest

/-- The common-complement theorem of §1 over all finite circles
and positroid ranks, stated separately from its proof. -/
def CommonRankCriterion : Prop :=
  ∀ (A : Finset ℕ) (k : ℕ) (R : Finset ℕ → ℕ),
    Positroid A k R → CommonRankSuffices A k R

end SymFun.HookRibbon.Circle
