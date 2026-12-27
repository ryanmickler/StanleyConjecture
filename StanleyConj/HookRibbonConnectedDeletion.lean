import StanleyConj.HookRibbonConnectedInsert

/-!
# The deletion image of a positroid family

Lemma D1 in §2 of the unpublished `shelling.md` at `787214f`. The ground
set is `insert 0 A`, with 0 the distinguished point. We use the interval
basis test as the definition of the positroid condition on the rank data.
Restriction to A means using the same rank function on its subsets.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A I : Finset ℕ} {k j : ℕ} {R : Finset ℕ → ℕ} {x : ℕ → ℕ}

/-- The combinatorial rank hypotheses used in the circle argument. The
ground set and the rank parameter are explicit, so this applies to the
restriction to a subset still containing a basis. -/
structure Positroid (A : Finset ℕ) (k : ℕ) (R : Finset ℕ → ℕ) : Prop extends Rank R where
  /-- The ground set has rank k. -/
  full : R A = k
  /-- A set gains at most one unit of rank per new point. -/
  unit : UnitRank R
  /-- The rank is zero at the empty set. -/
  empty : R ∅ = 0
  /-- Full-rank k-sets are detected by cyclic intervals. -/
  test : BasisTest A k R

/-- Intersecting a cyclic interval with a smaller circle gives a cyclic interval. -/
theorem Cyclic.restrict {D : Finset ℕ} (hi : Cyclic D I) (ha : A ⊆ D) :
    Cyclic A (I ∩ A) := by
  refine ⟨inter_subset_right, ?_⟩
  rcases hi.2 with h | h
  · exact .inl ⟨inter_subset_right, fun _ _ _ hu hw hz l r =>
      mem_inter.mpr ⟨h.2 (mem_inter.mp hu).1 (mem_inter.mp hw).1 (ha hz) l r,hz⟩⟩
  right
  have sub : A \ (I ∩ A) ⊆ D \ I := by
    intro i he
    obtain ⟨hs,hn⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨ha hs, fun e => hn (mem_inter.mpr ⟨e,hs⟩)⟩
  exact ⟨sdiff_subset, fun _ _ _ hu hw hz l r => mem_sdiff.mpr ⟨hz, fun e =>
    (mem_sdiff.mp (h.2 (sub hu) (sub hw) (ha hz) l r)).2 (mem_inter.mp e).1⟩⟩

/-- Restriction without rank loss preserves the interval basis test. -/
theorem Positroid.restrict {D : Finset ℕ} (h : Positroid D k R) (ha : A ⊆ D) (hk : R A = k) :
    Positroid A k R := by
  refine ⟨h.toRank,hk,h.unit,h.empty,?_⟩
  intro B hb hc ht
  apply h.test B (hb.trans ha) hc
  intro I hi
  have e : B ∩ I = B ∩ (I ∩ A) := by
    ext z
    simp only [mem_inter]
    exact ⟨fun g => ⟨g.1,g.2,hb g.1⟩,fun g => ⟨g.1,g.2.1⟩⟩
  rw [e]
  exact (ht _ (hi.restrict ha)).trans (h.mono inter_subset_left)

/-- If 0 is a loop, there is no partition in the family. -/
theorem no_family_of_loop (h : R {0} = 0) : ¬ Family (insert 0 A) k R x := by
  intro hx
  have := hx.2.2 {0} (singleton_subset_iff.mpr (mem_insert_self _ _))
  simp [count,h] at this

/-- Deleting a nonsingleton point preserves membership and block count. -/
theorem Family.delete (h : Family (insert 0 A) k R x)
    (hj : x 0 ∈ A.image x) : Family A k R x := by
  have sub := subset_insert 0 A
  refine ⟨fun _ _ _ _ a b c d => h.1 (sub a) (sub b) (sub c) (sub d), ?_,
    fun I hi => h.2.2 I (hi.trans sub)⟩
  simpa only [count,image_insert,insert_eq_of_mem hj] using h.2.1

/-- If deletion lowers rank, every member has singleton 0. -/
theorem Family.singleton_of_coloop (h : Family (insert 0 A) k R x) (hl : R A < k) :
    x 0 ∉ A.image x := by
  intro he
  have hd := h.delete he
  exact hl.not_ge (hd.2.1 ▸ hd.2.2 A (Subset.refl _))

/-- An allowed choice lifts a partition of the deletion into the family. -/
theorem Choice.family (h : Choice A (atGap A R) x j) (hx : Family A k R x)
    (hr : Positroid (insert 0 A) k R) (ha : 0 ∉ A) :
    Family (insert 0 A) k R (attach x j) :=
  (family_iff_intervals hr.unit hr.test).mpr (h.intervals hx hr.toRank ha)

/-- **Lemma D1.** If 0 is a nonloop and A is nonempty, deleting 0 where
it belongs to a nonsingleton block gives exactly the old family on A at
rank k. If rank drops, both sides here are empty. When rank is preserved,
`Positroid.restrict` gives the positroid on A. -/
theorem deletion_iff (hr : Positroid (insert 0 A) k R) (hp : 0 < R {0})
    (ha : 0 ∉ A) (hne : A.Nonempty) :
    Family A k R x ↔ ∃ j ∈ A, Family (insert 0 A) k R (attach x j) := by
  constructor
  · intro hx
    obtain ⟨j,h⟩ := visible_choice hne (hr.gaps hp A) hx.1 (hx.bounded hr.toRank)
    exact ⟨j,h.1,h.family hx hr ha⟩
  · rintro ⟨j,hj,h⟩
    refine ⟨?_, (count_attach ha hj).symm.trans h.2.1, ?_⟩
    · intro a b c d u v w z
      have e := h.1 (mem_insert_of_mem u) (mem_insert_of_mem v)
        (mem_insert_of_mem w) (mem_insert_of_mem z)
      rwa [attach_old ha u, attach_old ha v, attach_old ha w, attach_old ha z] at e
    · intro I hi
      have e := h.2.2 I (hi.trans (subset_insert _ _))
      rwa [count, image_attach ha hi] at e

end SymFun.HookRibbon.Circle
