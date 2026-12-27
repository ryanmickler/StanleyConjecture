import StanleyConj.HookRibbonExchangeShortest

/-!
# The proper prefixes of a shortest dependence

In *A common complement from two rank tests*, unpublished
`common_complement.md` at `91c3699`, §§4–5, the rank bound for a cyclic
interval starting at i uses independence when it ends before K does. We
include the stronger independence after adjoining j, for the purely rank
argument.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A I K : Finset ℕ} {R : Finset ℕ → ℕ} {j i : ℕ}

/-- Adjoining the immediate predecessor of a point in a cyclic
interval preserves cyclicity on the original sparse circle. -/
theorem Consecutive.insert_cyclic (h : Consecutive A j i)
    (c : Cyclic A I) (hi : i ∈ I) : Cyclic A (insert j I) := by
  by_cases hj : j ∈ I
  · rwa [insert_eq_of_mem hj]
  refine ⟨insert_subset h.left c.1,?_⟩
  by_cases g : Gap A (A \ I)
  · right
    rw [sdiff_insert]
    refine ⟨(erase_subset _ _).trans sdiff_subset,?_⟩
    intro a b z ha hb hz l r
    obtain ⟨ne,bg⟩ := mem_erase.mp hb
    have last : b < j := by
      by_contra! jb
      have := h.cut (mem_sdiff.mp bg).1
      have ji : j < i := by omega
      have ib : i ≤ b := by omega
      exact (mem_sdiff.mp (g.2 (mem_sdiff.mpr ⟨h.left,hj⟩) bg h.right ji.le ib)).2 hi
    exact mem_erase.mpr ⟨by omega,g.2 (mem_erase.mp ha).2 bg hz l r⟩
  have d := c.2.resolve_right g
  have ji : j < i := by
    by_contra! ij
    apply g
    refine ⟨sdiff_subset,?_⟩
    intro a b z ha _ hz l _
    exact mem_sdiff.mpr ⟨hz,fun zi => (mem_sdiff.mp ha).2
      (d.2 hi zi (mem_sdiff.mp ha).1 ((h.cut (mem_sdiff.mp ha).1).2 ij).1 l)⟩
  refine .inl ⟨insert_subset h.left c.1,?_⟩
  intro a b z ha hb hz l r
  rcases mem_insert.mp ha with rfl | da
  · rcases mem_insert.mp hb with rfl | db
    · exact mem_insert.mpr (.inl (by omega))
    rcases l.eq_or_lt with e | lt
    · exact mem_insert.mpr (.inl e.symm)
    have iz : i ≤ z := le_of_not_gt fun zi => lt.not_ge ((h.cut hz).1 ji zi)
    exact mem_insert_of_mem (d.2 hi db hz iz r)
  rcases mem_insert.mp hb with rfl | db
  · exact (hj (d.2 da hi h.left (l.trans r) ji.le)).elim
  exact mem_insert_of_mem (d.2 da db hz l r)

/-- If a cyclic interval starting at i misses some point of K, even
after adjoining j it is shorter than the chosen dependence and is
therefore independent. -/
theorem ShortDependence.proper_prefix (h : ShortDependence A R j i K)
    (c : Cyclic A I) (hi : i ∈ I) (hj : j ∉ I) (miss : ¬ K ⊆ I) :
    R (insert j I) = I.card + 1 := by
  have lt := card_lt_card (show I ⊂ K from ⟨(h.nested c hi hj).resolve_right miss,miss⟩)
  rw [h.shorter (insert j I) (h.step.insert_cyclic c hi) (by
    rw [card_insert_of_notMem hj]
    exact lt),card_insert_of_notMem hj]

/-- For a cyclic interval containing i but missing j, adjoining j
preserves rank exactly for the intervals containing all of K. -/
theorem ShortDependence.span_iff (h : ShortDependence A R j i K) (r : Rank R)
    (c : Cyclic A I) (hi : i ∈ I) (hj : j ∉ I) :
    R (insert j I) = R I ↔ K ⊆ I := by
  refine ⟨fun e => ?_,fun sub => r.span_mono sub (h.span.trans h.indep.symm)⟩
  by_contra miss
  have sub := (h.nested c hi hj).resolve_right miss
  have := h.shorter I c (card_le_card sub)
  have := h.proper_prefix c hi hj miss
  omega

end SymFun.HookRibbon.Circle
