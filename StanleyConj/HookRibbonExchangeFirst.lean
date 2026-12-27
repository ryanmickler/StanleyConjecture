import StanleyConj.HookRibbonExchangeConsecutive

/-!
# Removing the first point of a cyclic interval

The choice of j and i in §4 of *A common complement from two rank tests*, unpublished
`common_complement.md` at `91c3699`. The interval may be the entire circle.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A D : Finset ℕ} {j i v : ℕ}

/-- In a linear gap, removing its least point leaves a gap.
The first two points are consecutive on the whole circle. -/
theorem Gap.first_two (g : Gap A D) (two : 1 < D.card) :
    ∃ j i, Consecutive A j i ∧ j ∈ D ∧ i ∈ D.erase j ∧ Cyclic A (D.erase j) := by
  obtain ⟨j,hj,least⟩ := exists_min_image D id (card_pos.mp (by omega))
  have pos := card_erase_of_mem hj
  obtain ⟨i,hi,next⟩ := exists_min_image (D.erase j) id (card_pos.mp (by omega))
  simp only [id_eq] at least next
  obtain ⟨ne,di⟩ := mem_erase.mp hi
  have ji := (least _ di).lt_of_ne (Ne.symm ne)
  have sub := (erase_subset j D).trans g.1
  refine ⟨j,i,⟨g.1 di,ji.ne,g.1 hj,rfl,?_⟩,hj,hi,sub,.inl ⟨sub,?_⟩⟩
  · intro z hz _
    refine ⟨fun _ lt => le_of_not_gt fun l => ?_,fun le => (ji.not_ge le).elim⟩
    exact lt.not_ge (next z (mem_erase.mpr ⟨l.ne',g.2 hj di hz l.le lt.le⟩))
  intro a b c ha hb hc l r
  obtain ⟨ne,da⟩ := mem_erase.mp ha
  have := least _ da
  exact mem_erase.mpr ⟨by omega,g.2 da (mem_erase.mp hb).2 hc l r⟩

/-- When the interval wraps across the linear cut, j is the first
point after the complementary gap. Adding it to that gap keeps it
convex. Every later point of A lies in the interval. -/
theorem Gap.add_next (g : Gap A (A \ D)) (hv : v ∈ A \ D) (hj : j ∈ D) (ja : j ∈ A)
    (vj : v < j) (next : ∀ z ∈ D, v < z → j ≤ z) :
    Gap A (insert j (A \ D)) ∧ (∀ z ∈ A, j ≤ z → z ∈ D) := by
  have after (z : ℕ) (hz : z ∈ A) (l : j ≤ z) : z ∈ D := by
    by_contra nz
    exact (mem_sdiff.mp (g.2 hv (mem_sdiff.mpr ⟨hz,nz⟩) ja vj.le l)).2 hj
  refine ⟨⟨insert_subset ja g.1,?_⟩,after⟩
  intro a b c ha hb hc l r
  rcases mem_insert.mp ha with rfl | ha'
  · rcases mem_insert.mp hb with rfl | hb'
    · exact mem_insert.mpr (.inl (by omega))
    exact ((mem_sdiff.mp hb').2 (after b (mem_sdiff.mp hb').1 (l.trans r))).elim
  rcases mem_insert.mp hb with rfl | hb'
  · by_cases dc : c ∈ D
    · have vc : v < c := lt_of_not_ge fun le => (mem_sdiff.mp (g.2 ha' hv hc l le)).2 dc
      exact mem_insert.mpr (.inl (le_antisymm r (next c dc vc)))
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨hc,dc⟩)
  exact mem_insert_of_mem (g.2 ha' hb' hc l r)

/-- Every cyclic interval with at least two points starts with a
consecutive pair j,i. The tail obtained by removing j is cyclic. -/
theorem Cyclic.first_two (c : Cyclic A D) (two : 1 < D.card) :
    ∃ j i, Consecutive A j i ∧ j ∈ D ∧ i ∈ D.erase j ∧ Cyclic A (D.erase j) := by
  by_cases linear : Gap A D
  · exact linear.first_two two
  have g := c.2.resolve_left linear
  have split : ∃ u ∈ D, ∃ w ∈ D, ∃ v ∈ A \ D, u ≤ v ∧ v ≤ w := by
    by_contra! no
    apply linear
    refine ⟨c.1,?_⟩
    intro u w v hu hw hv l r
    by_contra out
    exact r.not_gt (no u hu w hw v (mem_sdiff.mpr ⟨hv,out⟩) l)
  obtain ⟨u,hu,w,hw,v,hv,l,r⟩ := split
  have vw := r.lt_of_ne (fun e => (mem_sdiff.mp hv).2 (e.symm ▸ hw))
  obtain ⟨j,hj,next⟩ := exists_min_image (D.filter (v < ·)) id
    ⟨w,mem_filter.mpr ⟨hw,vw⟩⟩
  obtain ⟨dj,vj⟩ := mem_filter.mp hj
  have ja := c.1 dj
  obtain ⟨add,after⟩ := g.add_next hv dj ja vj (fun z hz vz => next z (mem_filter.mpr ⟨hz,vz⟩))
  have tail : Cyclic A (D.erase j) :=
    ⟨(erase_subset j D).trans c.1,.inr (by rwa [sdiff_erase ja])⟩
  by_cases ex : ∃ z ∈ A, j < z
  · obtain ⟨z,hz,lz⟩ := ex
    obtain ⟨i,hi,best⟩ := exists_min_image (A.filter (j < ·)) id
      ⟨z,mem_filter.mpr ⟨hz,lz⟩⟩
    obtain ⟨ia,ji⟩ := mem_filter.mp hi
    refine ⟨j,i,⟨ia,ji.ne,ja,rfl,?_⟩,dj,mem_erase.mpr ⟨ji.ne',after i ia ji.le⟩,tail⟩
    intro y hy _
    exact ⟨fun _ yi => le_of_not_gt fun jy => yi.not_ge (best _ (mem_filter.mpr ⟨hy,jy⟩)),
      fun ij => (ji.not_ge ij).elim⟩
  obtain ⟨i,ia,least⟩ := exists_min_image A id ⟨j,ja⟩
  have iu : i ≤ u := least _ (c.1 hu)
  have ij := (iu.trans l).trans_lt vj
  have di : i ∈ D := by
    by_contra out
    exact (mem_sdiff.mp (g.2 (mem_sdiff.mpr ⟨ia,out⟩) hv (c.1 hu) iu l)).2 hu
  refine ⟨j,i,⟨ia,ij.ne',ja,rfl,?_⟩,dj,mem_erase.mpr ⟨ij.ne,di⟩,tail⟩
  intro y hy _
  exact ⟨fun ji => (ij.not_ge ji.le).elim,fun _ =>
    ⟨least y hy,le_of_not_gt fun jy => ex ⟨y,hy,jy⟩⟩⟩

end SymFun.HookRibbon.Circle
