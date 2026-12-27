import StanleyConj.HookRibbonConnectedReduction
import StanleyConj.HookRibbonExchangeConsecutive

/-!
# Intersection and union of cyclic intervals

These lemmas are used for the combinatorial interval change in §5 of *A
common complement from two rank tests*, unpublished
`common_complement.md` at `91c3699`. They apply to any finite circle,
with no rank or adjacency hypotheses.
-/

namespace SymFun.HookRibbon.Circle.Tighten

open Finset

variable {A I J : Finset ℕ} {u : ℕ}

/-- After cutting at a common omitted point and numbering it zero,
the intervals are convex in the linear order. -/
theorem gap_of_omit_zero (c : Cyclic A I) (ha : 0 ∈ A) (hi : 0 ∉ I) : Gap A I := by
  have d : Cyclic (insert 0 A) (A \ I) := by
    rw [insert_eq_of_mem ha]
    exact c.compl
  have g := d.gap (mem_sdiff.mpr ⟨ha,hi⟩)
  rwa [Finset.sdiff_sdiff_eq_self c.1] at g

/-- Two cyclic intervals omitting a common point have cyclic intersection. -/
theorem cyclic_inter (c : Cyclic A I) (d : Cyclic A J)
    (hu : u ∈ A) (ui : u ∉ I) (uj : u ∉ J) : Cyclic A (I ∩ J) := by
  obtain ⟨f,eq,turn,back,_⟩ := start_at hu
  have zero : 0 ∈ A.image f := eq ▸ mem_image_of_mem f hu
  have outside {X : Finset ℕ} (out : u ∉ X) : 0 ∉ X.image f := by
    rintro h
    obtain ⟨v,hv,e⟩ := mem_image.mp h
    exact out (f.injective (e.trans eq.symm) ▸ hv)
  have g := gap_of_omit_zero (turn.cyclic c) zero (outside ui)
  have h := gap_of_omit_zero (turn.cyclic d) zero (outside uj)
  have e : Cyclic (A.image f) ((I ∩ J).image f) := by
    rw [image_inter _ _ f.injective]
    have sub : I.image f ∩ J.image f ⊆ A.image f := inter_subset_left.trans g.1
    refine ⟨sub,.inl ⟨sub,?_⟩⟩
    intro a b x ha hb hx l r
    exact mem_inter.mpr ⟨g.2 (mem_inter.mp ha).1 (mem_inter.mp hb).1 hx l r,
      h.2 (mem_inter.mp ha).2 (mem_inter.mp hb).2 hx l r⟩
  simpa only [image_back] using back.cyclic e

/-- Two cyclic intervals with a common point have cyclic union.
Apply the intersection result to the complementary intervals. -/
theorem cyclic_union (c : Cyclic A I) (d : Cyclic A J) (ne : (I ∩ J).Nonempty) :
    Cyclic A (I ∪ J) := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨xi,xj⟩ := mem_inter.mp hx
  have e := cyclic_inter c.compl d.compl (c.1 xi)
    (fun a => (mem_sdiff.mp a).2 xi) (fun a => (mem_sdiff.mp a).2 xj)
  rw [← sdiff_union_distrib] at e
  simpa only [Finset.sdiff_sdiff_eq_self (union_subset c.1 d.1)] using e.compl

end SymFun.HookRibbon.Circle.Tighten
