import StanleyConj.HookRibbonCommonDelete
import StanleyConj.HookRibbonCommonDescent
import StanleyConj.HookRibbonParallel
import StanleyConj.HookRibbonTighten

/-!
# The common-complement theorem for two arbitrary partitions

Proof of (CP) and of the rank criterion in `rank_descent.md` at
`ded2ba2`. A deletion reduces the size of the circle. If no deletion
applies, a shortest cyclic dependence gives three changes of rank, each
strictly decreasing the sum of the cyclic ranks. Each prescribed
partition excludes at most one change. The common change retains the two
tests, and the solution found after it respects the old interval bounds.
No linear representation is required.

The argument is outlined in `notes/hook_family/circular_complex.md`, §4.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A : Finset ℕ} {k : ℕ} {R : Finset ℕ → ℕ} {t u : ℕ → ℕ}

/-- In the absence of a coloop or adjacent parallel pair, a shortest
dependent interval gives a strict decrease preserving both tests. -/
theorem Positroid.common_descent (h : Positroid A k R) (ne : A.Nonempty)
    (del : ∀ i ∈ A, R (A.erase i) = k)
    (pairs : ∀ ⦃j i⦄, Consecutive A j i → R {j,i} = 2)
    (ht : RankTest A R t) (hu : RankTest A R u) :
    ∃ Q, Positroid A k Q ∧ cyclicSum A Q < cyclicSum A R ∧
      (∀ I, Cyclic A I → Q I ≤ R I) ∧ RankTest A Q t ∧ RankTest A Q u := by
  have loops (i) (hi : i ∈ A) : 0 < R {i} := by rw [ht.singleton_rank h hi]; decide
  obtain ⟨j,i,K,d,_⟩ := h.exists_short_exchange ne loops del pairs
  obtain ⟨C,hc,le,drop,loss⟩ := d.exists_tightening h
  have dec : RankDecrease A k R C :=
    ⟨hc.toRank,hc.unit,hc.empty,hc.full,le,K,d.cyclic,drop⟩
  exact d.descend h dec loss ht hu

/-- With a nonempty rank test, a consecutive pair has rank one
or two. In the rank-one case delete the second point and merge
two blocks in each prescribed partition. -/
theorem commonRank_step (h : Positroid A k R)
    (small : ∀ B : Finset ℕ, B.card < A.card → ∀ b, Positroid B b R → CommonRankSuffices B b R)
    (lower : ∀ Q, cyclicSum A Q < cyclicSum A R → Positroid A k Q → CommonRankSuffices A k Q) :
    CommonRankSuffices A k R := by
  by_cases size : A.card ≤ 1
  · exact commonRank_of_small h size
  by_cases del : ∀ i ∈ A, R (A.erase i) = k
  case neg =>
    push Not at del
    obtain ⟨i,hi,n⟩ := del
    have le := h.mono (erase_subset i A)
    rw [h.full] at le
    have drop := lt_of_le_of_ne le n
    have := card_erase_add_one hi
    exact commonRank_of_coloop h hi (card_pos.mp (by omega)) drop
      (small _ (by omega) _ (h.erase_coloop hi drop))
  intro t u st su ht hu
  by_cases pairs : ∀ ⦃j i⦄, Consecutive A j i → R {j,i} = 2
  case neg =>
    push Not at pairs
    obtain ⟨j,i,c,n⟩ := pairs
    have s := ht.singleton_rank h c.left
    have l := h.mono (show ({j} : Finset ℕ) ⊆ {j,i} by simp)
    have e := h.unit.insert_le {i} j
    rw [ht.singleton_rank h c.right] at e
    have p : R {j,i} = 1 := by omega
    have smaller := small (A.erase i) (card_erase_lt_of_mem c.right) k
      (h.restrict (erase_subset ..) (del i c.right))
    exact CommonRankSuffices.of_parallel h c p s smaller t u st su ht hu
  obtain ⟨Q,q,lt,le,vt,vu⟩ := h.common_descent (card_pos.mp (by omega)) del pairs ht hu
  obtain ⟨x,v,w⟩ := lower Q lt q t u st su vt vu
  exact ⟨x,v.of_cyclic_le h le,w.of_cyclic_le h le⟩

/-- **Common-complement rank criterion, sufficiency.** For each
finite circle and positroid, two partitions with the complementary
block count and the strict rank inequalities admit a single common
complement in the noncrossing family. The two given partitions
may cross and may coincide. -/
theorem commonRankCriterion_holds : CommonRankCriterion := by
  intro A k R
  generalize card : A.card = n
  induction n using Nat.strong_induction_on generalizing A k R with
  | h n ih =>
    generalize sum : cyclicSum A R = m
    induction m using Nat.strong_induction_on generalizing R with
    | h m lower =>
      intro h
      apply commonRank_step h
      · intro B lt b hb
        exact ih B.card (by omega) B b R rfl hb
      · intro Q lt q
        exact lower (cyclicSum A Q) (by omega) Q rfl q

/-- **Common-complement theorem, both directions.** For each
prescribed partition and each nonempty subset, its block count
plus the rank must exceed the subset size. Testing the two
partitions separately suffices for a simultaneous complement. -/
theorem Positroid.common_complement_iff (h : Positroid A k R)
    (st : k + count t A = A.card + 1) (su : k + count u A = A.card + 1) :
    (∃ x, Vertex A k R t x ∧ Vertex A k R u x) ↔ RankTest A R t ∧ RankTest A R u :=
  (commonRankCriterion_holds A k R h).iff st su

/-- **Common partner (CP)** of `shelling.md` at `97ba2b1`, §2. If the two
prescribed partitions each admit a complement in the same positroid family, then
they admit a common one there. -/
theorem Positroid.commonPartner (h : Positroid A k R) : CommonPartner A k R :=
  (commonRankCriterion_holds A k R h).partner

end SymFun.HookRibbon.Circle
