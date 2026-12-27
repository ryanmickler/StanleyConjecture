import StanleyConj.HookRibbonConnectedSplit

/-!
# A line after splitting off the stationary part

In our adjacent contraction proof of Theorem S1 in §2 of `shelling.md` at
`787214f`, the same fresh name is assigned to the same set at both ends
of a line. The remaining moving points still meet every common arc.
-/

namespace SymFun.HookRibbon.Circle

open Finset
open scoped Classical

variable {A U V : Finset ℕ} {x y : ℕ → ℕ} {z c n : ℕ} {s : Bool}

/-- Restriction of the arc test to a subset. -/
theorem Arcs.restrict {α : Type*} {f g : ℕ → α} (h : Arcs U f) (sub : V ⊆ U)
    (eq : ∀ i ∈ V, g i = f i) : Arcs V g := by
  intro a b u v ha hb hu hv
  rw [eq a ha,eq b hb,eq u hu,eq v hv]
  exact h (sub ha) (sub hb) (sub hu) (sub hv)

/-- Points left in the moving set after painting. -/
noncomputable def moving (U : Finset ℕ) (x : ℕ → ℕ) (c : ℕ) (s : Bool) :=
  U.filter fun i => ¬ (x i = x 0 ∧ Side s c i)

/-- On the stationary side the root points coincide for both partitions. -/
theorem Stable.iff (hs : Stable U x y c s) (h : SameOff A U x y) (hz : 0 ∈ A)
    {i : ℕ} (hi : i ∈ A) : (x i = x 0 ∧ Side s c i) ↔ (y i = y 0 ∧ Side s c i) := by
  have eq (e : Side s c i) : x i = x 0 ↔ y i = y 0 := by
    by_cases a : 0 ∈ U
    · constructor
      · intro f
        exact (Prod.mk.inj (hs a i ((h.first hi hz f).mpr a) e)).2
      · intro f
        exact (Prod.mk.inj (hs a i ((h.second hi hz f).mpr a) e)).1
    by_cases b : i ∈ U
    · exact iff_of_false (fun f => a ((h.first hi hz f).mp b))
        (fun f => a ((h.second hi hz f).mp b))
    rw [h.eq i hi b,h.eq _ hz a]
  exact ⟨fun ⟨f,e⟩ => ⟨(eq e).mp f,e⟩,fun ⟨f,e⟩ => ⟨(eq e).mpr f,e⟩⟩

/-- The part of U left after splitting is a union of whole new blocks. -/
theorem Closed.painted (h : Closed A U x) (hn : Fresh A x n) :
    Closed A (moving U x c s) (paint x c s n) := by
  intro i j hi hj he
  have hx := (paint_split hn c s hi hj).mp he
  by_cases e : x i = x 0
  · have hc : Side s c i ↔ Side s c j := by
      have := hx.2 e
      cases s <;> simp only [Side,Bool.false_eq_true,ite_false,ite_true] <;> omega
    simp only [moving,mem_filter,h hi hj hx.1,hx.1,hc]
  · have f : x j ≠ x 0 := fun g => e (hx.1.trans g)
    simp [moving,h hi hj hx.1,e,f]

/-- A stationary side leaves a representative of each common class. -/
theorem Stable.hits (hs : Stable U x y c s) (h : SameOff A U x y) (hz : 0 ∈ A)
    (hl : z ∈ A) (ex : x z = x 0) (ey : y z = y 0) (hc : c < z)
    (sub : U ⊆ A) (i : ℕ) (hi : i ∈ U) :
    ∃ j ∈ moving U x c s, joint x y j = joint x y i := by
  by_cases e : x i = x 0 ∧ Side s c i
  · have hu := (h.first (sub hi) hz e.1).mp hi
    have eq := hs hu i hi e.2
    cases s
    · exact ⟨0,mem_filter.mpr ⟨hu,by simp [Side]⟩,eq.symm⟩
    · have hu' := (h.first hl hz ex).mpr hu
      exact ⟨z,mem_filter.mpr ⟨hu',by simp [Side,hc.not_ge]⟩,
        (show joint x y z = joint x y 0 from Prod.ext ex ey).trans eq.symm⟩
  exact ⟨i,mem_filter.mpr ⟨hi,e⟩,rfl⟩

/-- A stationary split with a common fresh name lifts the line. -/
theorem Line.paint_line {R : Finset ℕ → ℕ} (h : Line A U x y) (hx : Ready A z R x)
    (hy : Ready A z R y) (hc : c < z) (hs : Stable U x y c s)
    (hn : Fresh A x n) (hm : Fresh A y n) :
    Line A (moving U x c s) (paint x c s n) (paint y c s n) := by
  let V := moving U x c s
  have sub : V ⊆ U := filter_subset _ _
  have same : V = moving U y c s := by
    ext i
    simp only [V,moving,mem_filter]
    exact and_congr_right fun hi => not_congr (hs.iff h.1.toSameOff hx.first (h.1.sub hi))
  have off : SameOff A V (paint x c s n) (paint y c s n) := by
    refine ⟨h.1.first.painted hn,by rw [same]; exact h.1.second.painted hm,?_⟩
    intro i hi hv
    unfold paint
    simp only [hs.iff h.1.toSameOff hx.first hi]
    split
    · rfl
    · next e =>
      rw [same] at hv
      exact h.1.eq i hi fun hi' => hv (mem_filter.mpr ⟨hi',e⟩)
  have left (i : ℕ) (hi : i ∈ V) : paint x c s n i = x i := by
    simp [paint,(mem_filter.mp hi).2]
  have right (i : ℕ) (hi : i ∈ V) : paint y c s n i = y i := by
    rw [same] at hi
    simp [paint,(mem_filter.mp hi).2]
  have eq (i : ℕ) (hi : i ∈ V) :
      joint (paint x c s n) (paint y c s n) i = joint x y i := Prod.ext (left _ hi) (right _ hi)
  have hits := hs.hits h.1.toSameOff hx.first hx.last hx.eq hy.eq hc h.1.sub
  have images {α : Type} [DecidableEq α] (f g : ℕ → α) (e : ∀ i ∈ V, g i = f i)
      (hg : ∀ i j, joint x y i = joint x y j → f i = f j) : V.image g = U.image f := by
    rw [image_congr (show Set.EqOn g f ↑V from fun i hi => e i hi)]
    apply Subset.antisymm (image_mono _ sub)
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,he⟩ := hits i hi
    exact mem_image.mpr ⟨j,hj,hg _ _ he⟩
  change Line A V _ _
  refine ⟨⟨off,sub.trans h.1.sub,?_,?_,?_⟩,h.2.restrict sub eq⟩
  · rw [count,images x _ left (fun _ _ e => (Prod.mk.inj e).1)]
    exact h.1.two
  · rw [count,images y _ right (fun _ _ e => (Prod.mk.inj e).2)]
    exact h.1.other
  · rw [images (joint x y) _ eq (fun _ _ e => e),h.1.three]

end SymFun.HookRibbon.Circle
