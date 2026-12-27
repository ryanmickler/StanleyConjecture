import StanleyConj.HookRibbonTightenBounds

/-!
# Uncrossing the tightened bounds

For the second finite rank change of *A common complement from two rank tests*, §5
(`common_complement.md` at `91c3699`), we prove local submodularity directly. This is
the hypothesis of `IntervalSystem.positroid` in the rank construction.
-/

namespace SymFun.HookRibbon.Circle.Tighten

open Finset

variable {A I J K : Finset ℕ} {R : Finset ℕ → ℕ} {i j k u : ℕ}

/-- When J misses both endpoints, deletion of i commutes with
forming the union and does not change the intersection. -/
theorem sub_omit (h : ShortDependence A R j i K) (r : Rank R)
    (lt : bound R i j K I < R I) (ni : i ∉ J) (nj : j ∉ J) :
    bound R i j K (I ∪ J) + bound R i j K (I ∩ J) ≤
      bound R i j K I + bound R i j K J := by
  obtain ⟨ki,jout,_⟩ := lowered lt
  have ku : K ⊆ I ∪ J := ki.trans subset_union_left
  have ju : j ∉ I ∪ J := by simp [jout,nj]
  have kj : ¬ (K ⊆ J ∧ j ∉ J) := fun e => ni (e.1 h.first)
  have sm := r.sub (I.erase i) J
  rw [erase_inter,erase_eq_of_notMem (show i ∉ I ∩ J from fun e => ni (mem_inter.mp e).2)] at sm
  refine (Nat.add_le_add_left (bound_le r i j K (I ∩ J)) _).trans ?_
  rwa [bound,ite_eq_left ⟨ku,ju⟩,erase_union_distrib,erase_eq_of_notMem ni,
    bound,ite_eq_left ⟨ki,jout⟩,bound,ite_eq_right kj]

/-- When J contains both endpoints, apply submodularity with j
adjoined to I. The intersection supplies the missing unit of rank. -/
theorem sub_both (h : ShortDependence A R j i K) (r : Positroid A k R)
    (lt : bound R i j K I < R I) (w : Cyclic A (I ∩ J)) (hi : i ∈ J) (hj : j ∈ J) :
    bound R i j K (I ∪ J) + bound R i j K (I ∩ J) ≤
      bound R i j K I + bound R i j K J := by
  obtain ⟨ki,_,_⟩ := lowered lt
  have strict := prefix_strict h r.toRank lt w inter_subset_left (mem_inter.mpr ⟨ki h.first,hi⟩)
  have sm := r.sub (insert j I) J
  rw [insert_union,insert_eq_of_mem (mem_union_right _ hj),insert_inter_of_mem hj,
    r.toRank.span_mono ki (h.span.trans h.indep.symm)] at sm
  have := lowered_eq h r.unit lt
  have := bound_le r.toRank i j K (I ∪ J)
  have b : bound R i j K J = R J := ite_eq_right (fun e => e.2 hj)
  omega

/-- For intersecting intervals with a common omitted point, if I
has been strictly lowered, a second interval separating the two
endpoints must be nested with I in the same orientation. -/
theorem sub_lowered (h : ShortDependence A R j i K) (r : Positroid A k R)
    (c : Cyclic A I) (d : Cyclic A J) (hu : u ∈ A) (ui : u ∉ I) (uj : u ∉ J)
    (ne : (I ∩ J).Nonempty) (lt : bound R i j K I < R I) :
    bound R i j K (I ∪ J) + bound R i j K (I ∩ J) ≤
      bound R i j K I + bound R i j K J := by
  obtain ⟨ki,jout,_⟩ := lowered lt
  by_cases hi : i ∈ J
  · by_cases hj : j ∈ J
    · exact sub_both h r lt (cyclic_inter c d hu ui uj) hi hj
    rcases h.step.nested c d (ki h.first) jout hi hj with ij | ji
    · rw [union_eq_right.mpr ij,inter_eq_left.mpr ij,add_comm]
    rw [union_eq_left.mpr ji,inter_eq_right.mpr ji]
  by_cases hj : j ∈ J
  · rcases h.step.nested c d.compl (ki h.first) jout
        (mem_sdiff.mpr ⟨h.step.right,hi⟩) (fun e => (mem_sdiff.mp e).2 hj) with sub | sub
    · obtain ⟨x,hx⟩ := ne
      exact ((mem_sdiff.mp (sub (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2).elim
    exact (ui (sub (mem_sdiff.mpr ⟨hu,uj⟩))).elim
  exact sub_omit h r.toRank lt hi hj

/-- The tightened upper bounds obey local uncrossing. If neither
input bound changed, ordinary submodularity already suffices. -/
theorem uncross (h : ShortDependence A R j i K) (r : Positroid A k R) :
    Uncross A (bounds A R i j K) := by
  rintro I J _ _ u ⟨c,rfl⟩ ⟨d,rfl⟩ hu ui uj ne
  refine ⟨_,_,⟨cyclic_union c d ne,rfl⟩,⟨cyclic_inter c d hu ui uj,rfl⟩,?_⟩
  suffices le : bound R i j K (I ∪ J) + bound R i j K (I ∩ J) ≤
      bound R i j K I + bound R i j K J by omega
  by_cases li : bound R i j K I < R I
  · exact sub_lowered h r c d hu ui uj ne li
  by_cases lj : bound R i j K J < R J
  · rw [union_comm,inter_comm,add_comm (bound R i j K I)]
    exact sub_lowered h r d c hu uj ui (by rwa [inter_comm]) lj
  exact (Nat.add_le_add (bound_le r.toRank _ _ _ _) (bound_le r.toRank _ _ _ _)).trans
    ((r.sub I J).trans (Nat.add_le_add (le_of_not_gt li) (le_of_not_gt lj)))

end SymFun.HookRibbon.Circle.Tighten
