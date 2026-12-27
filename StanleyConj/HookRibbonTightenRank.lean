import StanleyConj.HookRibbonTightenUncross

/-!
# The positroid of the tightened bounds

Rank construction for the second finite parameter in §5 of
*A common complement from two rank tests*, unpublished
`common_complement.md` at `91c3699`.
The bases of the deletion of i supply witnesses. On every subset
the new rank lies between its old rank after deleting i and its
old rank. The upper bound uses the old cyclic basis test.
-/

namespace SymFun.HookRibbon.Circle.Tighten

open Finset

variable {A B X I K T : Finset ℕ} {R : Finset ℕ → ℕ} {i j k : ℕ}

/-- Every independent set avoiding i extends to an old basis
avoiding i. Such a basis meets all tightened bounds. -/
theorem extend_omitting (h : ShortDependence A R j i K) (r : Positroid A k R)
    (sub : T ⊆ A.erase i) (ind : R T = T.card) :
    ∃ B, T ⊆ B ∧ Feasible A k (bounds A R i j K) B := by
  obtain ⟨B,tb,ba,bi,size⟩ := r.toRank.extend_basis r.unit sub ind
  refine ⟨B,tb,ba.trans (erase_subset ..),size.trans (h.erase_rank.trans r.full),?_⟩
  rintro I _ ⟨_,rfl⟩
  have le := r.unit.inter_le bi (I.erase i)
  have out : i ∉ B ∩ I := fun e => (subset_erase.mp ba).2 (mem_inter.mp e).1
  rw [inter_erase,erase_eq_of_notMem out] at le
  exact Int.ofNat_le.mpr (le.trans (erase_le_bound r.toRank i j K I))

/-- The cyclic constraints form a nonempty interval system.
The no-coloop condition is `h.erase_rank`. -/
theorem system (h : ShortDependence A R j i K) (r : Positroid A k R) :
    IntervalSystem A k (bounds A R i j K) := by
  obtain ⟨B,_,f⟩ := extend_omitting h r (empty_subset _) (by simp [r.empty])
  exact ⟨⟨B,f⟩,fun _ _ e => e.1,uncross h r⟩

/-- The maximum-intersection rank of the tightened bases is a
positroid of the original rank k. -/
theorem positroid (h : ShortDependence A R j i K) (r : Positroid A k R) :
    Positroid A k (rank A k R i j K) :=
  (system h r).positroid

/-- A feasible basis gives the expected lower bound for every subset
of its intersection with X. -/
theorem lower_of_subset (f : Feasible A k (bounds A R i j K) B)
    (tb : T ⊆ B) (tx : T ⊆ X) : T.card ≤ rank A k R i j K X :=
  (card_le_card (subset_inter tb tx)).trans (f.le_rank X)

/-- On all subsets, the new rank is at least the old rank after
deletion of i. This also controls loss on noninterval sets. -/
theorem erase_le_rank (h : ShortDependence A R j i K) (r : Positroid A k R)
    (sub : X ⊆ A) : R (X.erase i) ≤ rank A k R i j K X := by
  obtain ⟨T,_,tx,ind,size⟩ := r.toRank.extend_basis r.unit (empty_subset (X.erase i))
    (by simp [r.empty])
  obtain ⟨B,tb,f⟩ := extend_omitting h r (tx.trans (erase_subset_erase i sub)) ind
  exact size ▸ lower_of_subset f tb (tx.trans (erase_subset ..))

/-- Each cyclic interval satisfies its specified new upper bound. -/
theorem rank_le_bound (h : ShortDependence A R j i K) (r : Positroid A k R)
    (c : Cyclic A I) : rank A k R i j K I ≤ bound R i j K I :=
  Int.ofNat_le.mp ((system h r).bound ⟨c,rfl⟩)

/-- The new bases all pass the old basis test, so rank is weakly
smaller on arbitrary sets. -/
theorem rank_le (h : ShortDependence A R j i K) (r : Positroid A k R) (X : Finset ℕ) :
    rank A k R i j K X ≤ R X := by
  obtain ⟨B,f,eq⟩ := (system h r).max_base X
  have ind : R B = B.card := by
    refine le_antisymm (r.unit.le_card r.empty _) ?_
    rw [f.2.1]
    apply r.test B f.1 f.2.1
    intro I c
    have le : (B ∩ I).card ≤ bound R i j K I := Int.ofNat_le.mp (f.2.2 I _ ⟨c,rfl⟩)
    exact le.trans (bound_le r.toRank _ _ _ _)
  exact eq.trans_le (r.unit.inter_le ind X)

/-- The chosen tail K loses exactly one unit of rank. -/
theorem drop (h : ShortDependence A R j i K) (r : Positroid A k R) :
    rank A k R i j K K + 1 = R K := by
  have le := rank_le_bound h r h.cyclic
  rw [bound,ite_eq_left ⟨Subset.refl _,h.out⟩] at le
  rw [le_antisymm le (erase_le_rank h r h.cyclic.1),
    r.unit.indep_subset r.empty h.indep (erase_subset ..),card_erase_add_one h.first,h.indep]

end SymFun.HookRibbon.Circle.Tighten
