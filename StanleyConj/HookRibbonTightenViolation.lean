import StanleyConj.HookRibbonTightenRank

/-!
# Old bases violating a tightened interval bound

In the rank construction corresponding to the second finite change in §5
of *A common complement from two rank tests*, unpublished
`common_complement.md` at `91c3699`, a violating old basis contains i
and can replace i by j. This is proved with the rank on the entire
basis, even though the witness to failure is a single cyclic interval.
-/

namespace SymFun.HookRibbon.Circle.Tighten

open Finset

variable {A B I K : Finset ℕ} {R : Finset ℕ → ℕ} {i j k : ℕ}

/-- An old basis excluded from the new system violates an actual
cyclic bound. -/
theorem violation (ba : B ⊆ A) (size : B.card = k)
    (bad : ¬ Feasible A k (bounds A R i j K) B) :
    ∃ I, Cyclic A I ∧ bound R i j K I < (B ∩ I).card := by
  by_contra! ok
  apply bad
  refine ⟨ba,size,?_⟩
  rintro I _ ⟨c,rfl⟩
  exact Int.ofNat_le.mpr (ok I c)

/-- Failure on I forces the independent set to saturate the old
bound and to use i. Its representatives in I can exchange i for j
without losing rank, since j raises the rank of I with i removed. -/
theorem violation_local (h : ShortDependence A R j i K) (r : Positroid A k R)
    (ind : R B = B.card) (lt : bound R i j K I < (B ∩ I).card) :
    i ∈ B ∧ (B ∩ I).card = R I ∧ R (insert j I) = R I ∧
      R I ≤ R (insert j ((B ∩ I).erase i)) := by
  have le := r.unit.inter_le ind I
  have change := lt.trans_le le
  obtain ⟨ki,_,strict⟩ := lowered change
  have tight : (B ∩ I).card = R I := by
    have := lowered_eq h r.unit change
    omega
  have ib : i ∈ B := by
    by_contra out
    have cut := r.unit.inter_le ind (I.erase i)
    rw [inter_erase,erase_eq_of_notMem (fun e => out (mem_inter.mp e).1)] at cut
    omega
  refine ⟨ib,tight,r.toRank.span_mono ki (h.span.trans h.indep.symm),?_⟩
  have inc := r.toRank.insert_strict_of_subset (i := j) (erase_subset_erase i
    (show B ∩ I ⊆ I from inter_subset_right)) (by rwa [h.replace_of_subset r ki])
  have := r.unit.indep_subset r.empty ind
    ((erase_subset i (B ∩ I)).trans inter_subset_left)
  have := card_erase_add_one (mem_inter.mpr ⟨ib,ki h.first⟩)
  omega

/-- An independent set violating an interval bound admits the same
exchange globally. Apply submodularity to the exchanged set and
the interval with j adjoined. Their union contains B and their
intersection contains the local exchange. -/
theorem violation_exchange (h : ShortDependence A R j i K) (r : Positroid A k R)
    (ind : R B = B.card) (lt : bound R i j K I < (B ∩ I).card) :
    i ∈ B ∧ R (B.erase i) < R (insert j (B.erase i)) := by
  obtain ⟨ib,_,span,le⟩ := violation_local h r ind lt
  have ii := (lowered (lt.trans_le (r.unit.inter_le ind I))).1 h.first
  have sub : B ⊆ insert j (B.erase i) ∪ insert j I := by
    intro x hx
    by_cases eq : x = i
    · exact mem_union_right _ (mem_insert_of_mem (eq.symm ▸ ii))
    exact mem_union_left _ (mem_insert_of_mem (mem_erase.mpr ⟨eq,hx⟩))
  have both : insert j ((B ∩ I).erase i) ⊆ insert j (B.erase i) ∩ insert j I :=
    subset_inter (insert_subset_insert _ (erase_subset_erase _ inter_subset_left))
      (insert_subset_insert _ ((erase_subset ..).trans inter_subset_right))
  have := r.toRank.subsets_bound sub both
  have := r.unit.le_card r.empty (B.erase i)
  have := card_erase_add_one ib
  exact ⟨ib,by omega⟩

/-- A basis disallowed by the tightened system contains i, omits j,
and its deletion of i does not span j. -/
theorem excluded_basis (h : ShortDependence A R j i K) (r : Positroid A k R)
    (ba : B ⊆ A) (ind : R B = B.card) (size : B.card = k)
    (bad : ¬ Feasible A k (bounds A R i j K) B) :
    i ∈ B ∧ j ∉ B ∧ R (B.erase i) < R (insert j (B.erase i)) := by
  obtain ⟨I,_,lt⟩ := violation ba size bad
  obtain ⟨ib,inc⟩ := violation_exchange h r ind lt
  refine ⟨ib,fun jb => ?_,inc⟩
  rw [insert_eq_of_mem (mem_erase.mpr ⟨h.step.ne,jb⟩)] at inc
  exact (lt_irrefl _ inc)

end SymFun.HookRibbon.Circle.Tighten
