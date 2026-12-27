import StanleyConj.HookRibbonConnectedLine
import StanleyConj.HookRibbonConnectedPredecessor

/-!
# Cyclic cuts of a circle line

The definitions in `shelling.md` at `787214f`, §2, describe the three
arcs by the cuts before their first points. Here we recover these cuts
from the nonalternation form of `Line`. We take predecessors in the
moving set, skipping all fixed blocks.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A U B : Finset ℕ} {x y : ℕ → ℕ} {i j : ℕ}

/-- The cyclic predecessor ignoring all block names on the moving set U. -/
noncomputable def back (U : Finset ℕ) := previous U (fun _ => 0)

/-- The preceding moving point is in the moving set. -/
theorem back_mem (hi : i ∈ U) : back U i ∈ U :=
  (previous_spec (fun _ => 0) hi).1

/-- The predecessor is the last point below i or the maximum when i
is the minimum. -/
theorem back_order (hi : i ∈ U) (hj : j ∈ U) :
    (back U i < i → j < i → j ≤ back U i) ∧
    (i ≤ back U i → i ≤ j ∧ j ≤ back U i) :=
  (previous_spec (fun _ => 0) hi).2.2 j hj rfl

/-- Any subset closed under the preceding point is mapped onto itself. -/
theorem back_image (sub : B ⊆ U) (step : ∀ i ∈ B, back U i ∈ B) :
    B.image (back U) = B := by
  apply eq_of_subset_of_card_le (image_subset_iff.mpr step)
  exact le_of_eq (card_image_of_injOn
    (show Set.InjOn (back U) B from fun _ hi _ hj =>
      previous_inj U (fun _ => 0) (sub hi) (sub hj))).symm

variable {α : Type*} [DecidableEq α] {f : ℕ → α}

/-- The first points of maximal constant runs on the circle U. -/
noncomputable def cuts (U : Finset ℕ) (f : ℕ → α) :=
  U.filter fun i => f (back U i) ≠ f i

/-- Every class has a first point when there is more than one class.
Otherwise it is closed under the full cyclic predecessor. -/
theorem image_cuts (many : 1 < (U.image f).card) : (cuts U f).image f = U.image f := by
  refine Subset.antisymm (image_mono f (show cuts U f ⊆ U from filter_subset _ _)) ?_
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  by_contra bad
  let B := U.filter fun k => f k = f i
  have step (k : ℕ) (hk : k ∈ B) : back U k ∈ B := by
    obtain ⟨hu,eq⟩ := mem_filter.mp hk
    have e : f (back U k) = f k :=
      Classical.byContradiction fun ne => bad (mem_image.mpr ⟨k,mem_filter.mpr ⟨hu,ne⟩,eq⟩)
    exact mem_filter.mpr ⟨back_mem hu,e.trans eq⟩
  have im := back_image (show B ⊆ U from filter_subset _ _) step
  have inv : Invariant U (fun _ => 0) (fun k => k ∈ B) := by
    apply invariant_previous (f := back U) (fun _ hk => previous_spec _ hk)
    intro k hk
    refine ⟨step k,fun h => ?_⟩
    rw [← im] at h
    obtain ⟨j,hj,e⟩ := mem_image.mp h
    have eq : j = k := previous_inj U (fun _ => 0) (mem_filter.mp hj).1 hk e
    exact eq ▸ hj
  have sub : U.image f ⊆ {f i} := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact mem_singleton.mpr (mem_filter.mp ((inv hi hj rfl).mp
      (mem_filter.mpr ⟨hi,rfl⟩))).2
  exact many.not_ge ((card_le_card sub).trans_eq (card_singleton _))

/-- Two different first points of the same class would give a forbidden
alternation with their predecessors. This includes the wrap at the cut. -/
theorem Arcs.inj_cuts (h : Arcs U f) : Set.InjOn f (cuts U f) := by
  have aux {i j : ℕ} (ci : i ∈ cuts U f) (cj : j ∈ cuts U f)
      (lt : i < j) (eq : f i = f j) : False := by
    obtain ⟨hi,ni⟩ := mem_filter.mp ci
    obtain ⟨hj,nj⟩ := mem_filter.mp cj
    have ni' : back U i ≠ j := fun e => ni ((congrArg f e).trans eq.symm)
    have nj' : back U j ≠ i := fun e => nj ((congrArg f e).trans eq)
    obtain ⟨a,b⟩ := back_order hj hi
    have l : i < back U j := by omega
    have r : back U j < j := by omega
    have no : f (back U j) ≠ f i := fun e => nj (e.trans eq)
    rcases lt_or_ge (back U i) i with left | wrap
    · exact ((h (back_mem hi) hi (back_mem hj) hj left l r).2 eq).elim ni no
    · have := (back_order hi hj).2 wrap
      exact ((h hi (back_mem hj) hj (back_mem hi) l r (by omega)).1 eq).elim no ni
  intro i hi j hj e
  exact le_antisymm (le_of_not_gt fun h => aux hj hi h e.symm)
    (le_of_not_gt fun h => aux hi hj h e)

/-- On a partition into at least two arcs each class contributes one cut. -/
theorem Arcs.card_cuts (h : Arcs U f) (many : 1 < (U.image f).card) :
    (cuts U f).card = (U.image f).card := by
  exact (card_image_of_injOn h.inj_cuts).symm.trans (congrArg card (image_cuts many))

/-- The common refinement changes name exactly at the union of the
cuts of the two partitions. -/
theorem cuts_joint (U : Finset ℕ) (x y : ℕ → ℕ) :
    cuts U (joint x y) = cuts U x ∪ cuts U y := by
  ext i
  unfold cuts
  rw [mem_filter,mem_union,mem_filter,mem_filter]
  simp only [joint,Ne,Prod.mk.injEq]
  tauto

/-- Two blocks of a noncrossing partition split their union into arcs. -/
theorem NC.two_arcs (h : NC A x) (sub : U ⊆ A) (two : count x U = 2) : Arcs U x := by
  intro a b c d ha hb hc hd ab bc cd
  have n := h (sub ha) (sub hb) (sub hc) (sub hd) ab bc cd
  constructor
  · intro ac
    by_cases e : x a = x b
    · exact Or.inl e.symm
    rcases two_cases two ha hb e hd with da | db
    · exact Or.inr da
    exact (e (n ac db.symm)).elim
  · intro bd
    by_cases e : x a = x b
    · exact Or.inl e
    rcases two_cases two ha hb e hc with ca | cb
    · exact (e (n ca.symm bd)).elim
    exact Or.inr cb

end SymFun.HookRibbon.Circle
