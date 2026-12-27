import StanleyConj.HookRibbonConnectedDouble

/-!
# Consecutive points and cyclic prefixes

For §§4–5 of *A common complement from two rank tests*, unpublished
`common_complement.md` at `91c3699`, the circle may be any finite subset
of the natural numbers. We use the predecessor of the one-block partition
to specify its directed edges.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A I J : Finset ℕ} {j i u v : ℕ}

/-- The point j immediately precedes i around A. The pair is distinct,
including when j is the largest point and i is the smallest. -/
structure Consecutive (A : Finset ℕ) (j i : ℕ) : Prop where
  /-- The second point is on the circle. -/
  right : i ∈ A
  /-- A singleton circle has no such edge. -/
  ne : j ≠ i
  /-- The predecessor is taken among all points of A. -/
  pred : Predecessor A (fun _ => 0) i j

/-- The predecessor belongs to the circle. -/
theorem Consecutive.left (h : Consecutive A j i) : j ∈ A := h.pred.1

/-- There is no point strictly between j and i in the indicated direction. -/
theorem Consecutive.cut (h : Consecutive A j i) (hu : u ∈ A) :
    (j < i → u < i → u ≤ j) ∧ (i ≤ j → i ≤ u ∧ u ≤ j) :=
  h.pred.2.2 u hu rfl

/-- The complement of a cyclic interval is cyclic. -/
theorem Cyclic.compl (h : Cyclic A I) : Cyclic A (A \ I) := by
  refine ⟨sdiff_subset,?_⟩
  rw [Finset.sdiff_sdiff_eq_self h.1]
  exact h.2.symm

/-- Deleting any one point gives a cyclic interval of A. -/
theorem cyclic_erase (hi : i ∈ A) : Cyclic A (A.erase i) := by
  have sub := singleton_subset_iff.mpr hi
  rw [erase_eq]
  apply Cyclic.compl
  refine ⟨sub,.inl ⟨sub,?_⟩⟩
  intro a b c ha hb _ l r
  simp at ha hb ⊢
  omega

/-- The pair of endpoints is cyclic, including across the cut. -/
theorem Consecutive.pair (h : Consecutive A j i) : Cyclic A {j,i} := by
  have sub : ({j,i} : Finset ℕ) ⊆ A := insert_subset h.left (singleton_subset_iff.mpr h.right)
  refine ⟨sub,?_⟩
  rcases lt_or_gt_of_ne h.ne with lt | lt
  · refine .inl ⟨sub,?_⟩
    intro a b c ha hb hc l r
    have := h.cut hc
    simp at ha hb ⊢
    omega
  refine .inr ⟨sdiff_subset,?_⟩
  intro a b c ha hb hc l r
  have := h.cut (mem_sdiff.mp ha).1
  have := h.cut (mem_sdiff.mp hb).1
  refine mem_sdiff.mpr ⟨hc,?_⟩
  simp at ha hb ⊢
  omega

/-- An interval containing i but missing j is a prefix in the order
starting at i. The two alternatives put u before v without or with
the wrap around the end of the linear order. -/
theorem Consecutive.prefix (h : Consecutive A j i) (c : Cyclic A I)
    (hi : i ∈ I) (hj : j ∉ I) (hu : u ∈ A) (hv : v ∈ I)
    (le : (i ≤ u ∧ (u ≤ v ∨ v < i)) ∨ (u ≤ v ∧ v < i)) : u ∈ I := by
  by_contra out
  have := h.cut hu
  have := h.cut (c.1 hv)
  rcases c.2 with g | g
  · have a : ¬ (i ≤ u ∧ u ≤ v) := fun e => out (g.2 hi hv hu e.1 e.2)
    have b : ¬ (v ≤ j ∧ j ≤ i) := fun e => hj (g.2 hv hi h.left e.1 e.2)
    omega
  have ju := mem_sdiff.mpr ⟨h.left,hj⟩
  have uu := mem_sdiff.mpr ⟨hu,out⟩
  have a : ¬ (u ≤ v ∧ v ≤ j) := fun e =>
    (mem_sdiff.mp (g.2 uu ju (c.1 hv) e.1 e.2)).2 hv
  have b : ¬ (j ≤ i ∧ i ≤ u) := fun e =>
    (mem_sdiff.mp (g.2 ju uu h.right e.1 e.2)).2 hi
  omega

/-- The cyclic intervals containing i and omitting its predecessor
form a chain under inclusion. -/
theorem Consecutive.nested (h : Consecutive A j i) (c : Cyclic A I) (d : Cyclic A J)
    (hi : i ∈ I) (hj : j ∉ I) (hi' : i ∈ J) (hj' : j ∉ J) :
    I ⊆ J ∨ J ⊆ I := by
  by_contra! bad
  obtain ⟨u,hu,nu⟩ := not_subset.mp bad.1
  obtain ⟨v,hv,nv⟩ := not_subset.mp bad.2
  have := mt (h.prefix d hi' hj' (c.1 hu) hv) nu
  have := mt (h.prefix c hi hj (d.1 hv) hu) nv
  omega

end SymFun.HookRibbon.Circle
