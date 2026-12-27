import StanleyConj.HookRibbonConnectedCapRank
import StanleyConj.HookRibbonExchangeBasis
import StanleyConj.HookRibbonExchangeConsecutive

/-!
# The positroid envelope of a rank on a finite circle

*A common complement from two rank tests*, unpublished
§2, (2), at `common_complement.md` at `91c3699`.
We prove the combinatorial assertion by imposing the original ranks as
upper bounds on all cyclic intervals. Submodularity gives uncrossing.
Basis extension shows that the resulting rank dominates the original
rank on the ground set. The interval bounds then force equality on
cyclic intervals. The proof uses no representability theorem.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A I J X : Finset ℕ} {R : Finset ℕ → ℕ} {u : ℕ}

namespace Envelope

/-- If a linear interval omits a point of the complementary gap of
a cyclic interval, their intersection is linear. The omitted point
prevents the complementary gap from splitting the linear interval. -/
theorem mixed_inter (hi : Gap A I) (hj : Gap A (A \ J))
    (hu : u ∈ A \ J) (ui : u ∉ I) : Gap A (I ∩ J) := by
  refine ⟨inter_subset_left.trans hi.1, ?_⟩
  intro x y z hx hy hz xz zy
  obtain ⟨xi, xj⟩ := mem_inter.mp hx
  obtain ⟨yi, yj⟩ := mem_inter.mp hy
  refine mem_inter.mpr ⟨hi.2 xi yi hz xz zy, ?_⟩
  by_contra zn
  have zg := mem_sdiff.mpr ⟨hz, zn⟩
  by_cases ux : u ≤ x
  · exact (mem_sdiff.mp (hj.2 hu zg (hi.1 xi) ux xz)).2 xj
  have yu : y ≤ u := le_of_not_gt fun uy =>
    ui (hi.2 xi yi (mem_sdiff.mp hu).1 (le_of_not_ge ux) uy.le)
  exact (mem_sdiff.mp (hj.2 zg hu (hi.1 yi) zy yu)).2 yj

/-- The intersection of two cyclic intervals missing the same point
is cyclic, even when they are disjoint. -/
theorem cyclic_inter (hi : Cyclic A I) (hj : Cyclic A J)
    (hu : u ∈ A) (ui : u ∉ I) (uj : u ∉ J) : Cyclic A (I ∩ J) := by
  have sub : I ∩ J ⊆ A := inter_subset_left.trans hi.1
  refine ⟨sub, ?_⟩
  rcases hi.2 with gi | gi <;> rcases hj.2 with gj | gj
  · refine .inl ⟨sub, ?_⟩
    intro x y z hx hy hz xz zy
    exact mem_inter.mpr ⟨gi.2 (mem_inter.mp hx).1 (mem_inter.mp hy).1 hz xz zy,
      gj.2 (mem_inter.mp hx).2 (mem_inter.mp hy).2 hz xz zy⟩
  · exact .inl (mixed_inter gi gj (mem_sdiff.mpr ⟨hu, uj⟩) ui)
  · rw [inter_comm]
    exact .inl (mixed_inter gj gi (mem_sdiff.mpr ⟨hu, ui⟩) uj)
  · right
    rw [sdiff_inter_distrib_right]
    exact gi.union gj (mem_sdiff.mpr ⟨hu, uj⟩)
      (by rwa [insert_eq_of_mem (mem_sdiff.mpr ⟨hu, ui⟩)])

/-- The union of two intersecting cyclic intervals is cyclic.
Apply the intersection lemma to the complements, which both omit
any point in the intersection. -/
theorem cyclic_union (hi : Cyclic A I) (hj : Cyclic A J)
    (meet : (I ∩ J).Nonempty) : Cyclic A (I ∪ J) := by
  obtain ⟨x, hx⟩ := meet
  obtain ⟨xi, xj⟩ := mem_inter.mp hx
  have h := cyclic_inter hi.compl hj.compl (hi.1 xi)
    (fun e => (mem_sdiff.mp e).2 xi) (fun e => (mem_sdiff.mp e).2 xj)
  rw [← sdiff_union_distrib] at h
  simpa only [Finset.sdiff_sdiff_eq_self (union_subset hi.1 hj.1)] using h.compl

/-- Give each cyclic interval its original rank as an upper bound. -/
def bounds (A : Finset ℕ) (R : Finset ℕ → ℕ) (I : Finset ℕ) (s : ℤ) : Prop :=
  Cyclic A I ∧ s = (R I : ℤ)

/-- Submodularity uncrosses two bounds on intersecting intervals
that omit a common point. -/
theorem uncross (A : Finset ℕ) (r : Rank R) : Uncross A (bounds A R) := by
  intro I J s t x hi hj hx xi xj meet
  obtain ⟨ci, rfl⟩ := hi
  obtain ⟨cj, rfl⟩ := hj
  refine ⟨R (I ∪ J), R (I ∩ J), ⟨cyclic_union ci cj meet, rfl⟩,
    ⟨cyclic_inter ci cj hx xi xj, rfl⟩, ?_⟩
  exact_mod_cast r.sub I J

/-- For any subset X of the ground set, some basis of the original
rank meets X in exactly its rank and satisfies every interval bound.
This also applies to the empty subset and to rank zero. -/
theorem feasible_basis (r : Rank R) (unit : UnitRank R) (zero : R ∅ = 0) (sub : X ⊆ A) :
    ∃ B, Feasible A (R A) (bounds A R) B ∧ (B ∩ X).card = R X := by
  obtain ⟨K, _, kx, ind, size⟩ :=
    r.extend_basis unit (empty_subset X) (by simpa using zero)
  obtain ⟨B, kb, ba, bi, full⟩ := r.extend_basis unit (kx.trans sub) ind
  refine ⟨B, ⟨ba, full, ?_⟩, le_antisymm (unit.inter_le bi X) ?_⟩
  · rintro I s ⟨_, rfl⟩
    exact_mod_cast unit.inter_le bi I
  · rw [← size]
    exact card_le_card (subset_inter kb kx)

/-- The upper bounds from a normalized rank with unit increments
form a nonempty interval system at its ground-set rank. -/
theorem system (A : Finset ℕ) (r : Rank R) (unit : UnitRank R) (zero : R ∅ = 0) :
    IntervalSystem A (R A) (bounds A R) := by
  obtain ⟨B, f, _⟩ := feasible_basis r unit zero (Subset.refl A)
  exact ⟨⟨B, f⟩, fun _ _ h => h.1, uncross A r⟩

/-- The rank defined by the interval constraints dominates the
original rank on every subset of the ground set. -/
theorem le_capRank (r : Rank R) (unit : UnitRank R) (zero : R ∅ = 0) (sub : X ⊆ A) :
    R X ≤ capRank A (R A) (bounds A R) X := by
  obtain ⟨B, f, e⟩ := feasible_basis r unit zero sub
  exact e.ge.trans (f.le_rank X)

end Envelope

/-- Every normalized submodular rank with unit increments on a
finite circle has a combinatorial positroid of the same total rank
dominating it on all subsets and agreeing on every cyclic interval.
No representation or positive-rank assumption is required. -/
theorem Rank.exists_positroid (r : Rank R) (unit : UnitRank R) (zero : R ∅ = 0) :
    ∃ S, Positroid A (R A) S ∧ (∀ X ⊆ A, R X ≤ S X) ∧ ∀ I, Cyclic A I → S I = R I := by
  have h := Envelope.system A r unit zero
  refine ⟨capRank A (R A) (Envelope.bounds A R), h.positroid,
    fun _ sub => Envelope.le_capRank r unit zero sub, fun I hi => ?_⟩
  apply le_antisymm _ (Envelope.le_capRank r unit zero hi.1)
  exact_mod_cast h.bound (I := I) (r := (R I : ℤ)) ⟨hi, rfl⟩

end SymFun.HookRibbon.Circle
