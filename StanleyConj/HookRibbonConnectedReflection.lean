import StanleyConj.HookRibbonConnectedForest

/-!
# Reflection and the ordinary cut

The second side in GPT Astra 6.3, *Interval bounds and changes of
matching in the hook degeneration*, unpublished
`bdd_circular_intervals.md` at `52e4bc7`, §6, Proposition 8, reverses
the physical vertices. The circle model of `shelling.md` at `787214f`,
§2, additionally isolates 0 in the fixed partition for ordinary ranks
only.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {p i j : ℕ} {x t : ℕ → ℕ} {P Q : ℕ → Prop}

/-- Reversal of 1 through p, fixing the extra point. -/
def mirror (p i : ℕ) := if i = 0 then 0 else p+1-i

/-- The extra point is fixed. -/
@[simp] theorem mirror_zero (p : ℕ) : mirror p 0 = 0 := by simp [mirror]

/-- On the ground set, reflection preserves membership and is involutive. -/
theorem mirror_mem (hi : i ∈ range (p+1)) : mirror p i ∈ range (p+1) := by
  rw [mem_range] at *
  unfold mirror
  split <;> omega

/-- Applying the reflection twice restores the point. -/
theorem mirror_twice (hi : i ∈ range (p+1)) : mirror p (mirror p i) = i := by
  rw [mem_range] at hi
  unfold mirror
  split_ifs <;> omega

/-- Only the extra point reflects to the extra point. -/
theorem mirror_eq_zero (hi : i ∈ range (p+1)) : mirror p i = 0 ↔ i = 0 :=
  ⟨fun e => by rw [← mirror_twice hi,e,mirror_zero],fun e => by rw [e,mirror_zero]⟩

/-- Reflection preserves the number of blocks. -/
theorem count_mirror (p : ℕ) (x : ℕ → ℕ) :
    count (x ∘ mirror p) (range (p+1)) = count x (range (p+1)) := by
  have e : (range (p+1)).image (mirror p) = range (p+1) :=
    Subset.antisymm (image_subset_iff.mpr fun _ h => mirror_mem h)
      (fun _ h => mem_image.mpr ⟨_,mirror_mem h,mirror_twice h⟩)
  rw [count,← image_image,e]
  rfl

/-- Reflection preserves noncrossing, including quadruples starting at 0. -/
theorem NC.mirror (h : NC (range (p+1)) x) :
    NC (range (p+1)) (x ∘ Circle.mirror p) := by
  intro i j k l hi hj hk hl ij jk kl ik jl
  simp only [Function.comp_apply] at ik jl ⊢
  have lp := mem_range.mp hl
  by_cases z : i = 0
  · have e := h (mirror_mem hi) (mirror_mem hl) (mirror_mem hk) (mirror_mem hj)
      (by unfold Circle.mirror; split_ifs <;> omega)
      (by unfold Circle.mirror; split_ifs <;> omega)
      (by unfold Circle.mirror; split_ifs <;> omega) ik jl.symm
    exact e.trans jl.symm
  · have e := h (mirror_mem hl) (mirror_mem hk) (mirror_mem hj) (mirror_mem hi)
      (by unfold Circle.mirror; split_ifs <;> omega)
      (by unfold Circle.mirror; split_ifs <;> omega)
      (by unfold Circle.mirror; split_ifs <;> omega) jl.symm ik.symm
    exact ik.trans (e.symm.trans jl.symm)

/-- Isolating 0 leaves the physical block equivalence unchanged. -/
def isolate (x : ℕ → ℕ) (i : ℕ) := if i = 0 then 0 else x i + 1

/-- Equality in the cut partition tests the original block and
whether the two points are both extra or both physical. -/
theorem isolate_eq : isolate x i = isolate x j ↔ x i = x j ∧ (i = 0 ↔ j = 0) := by
  unfold isolate
  split_ifs <;> simp_all

/-- Isolating 0 creates no crossing. -/
theorem NC.isolate (h : NC (range (p+1)) x) : NC (range (p+1)) (Circle.isolate x) := by
  intro i j k l hi hj hk hl ij jk kl ik jl
  obtain ⟨e,z⟩ := isolate_eq.mp ik
  exact isolate_eq.mpr ⟨h hi hj hk hl ij jk kl e (isolate_eq.mp jl).1,by omega⟩

/-- Cutting a nonsingleton zero block increases the count by one. -/
theorem count_isolate (h : ∃ i ∈ range (p+1), i ≠ 0 ∧ x 0 = x i) :
    count (isolate x) (range (p+1)) = count x (range (p+1)) + 1 := by
  obtain ⟨i,hi,ne,e⟩ := h
  let B := range (p+1)
  have hz : 0 ∈ B := mem_range.mpr (by omega)
  have eq : B.image (isolate x) = insert 0 ((B.image x).image Nat.succ) := by
    ext v
    constructor
    · intro hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      by_cases z : u = 0
      · simp [isolate,z]
      · exact mem_insert.mpr (.inr (mem_image.mpr ⟨_,mem_image_of_mem x hu,by simp [isolate,z]⟩))
    · intro hv
      rcases mem_insert.mp hv with rfl|hv
      · exact mem_image.mpr ⟨_,hz,by simp [isolate]⟩
      obtain ⟨_,hm,rfl⟩ := mem_image.mp hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
      by_cases z : u = 0
      · exact mem_image.mpr ⟨i,hi,by simp [isolate,ne,z,e]⟩
      · exact mem_image.mpr ⟨u,hu,by simp [isolate,z]⟩
  change (B.image (isolate x)).card = (B.image x).card + 1
  rw [eq,card_insert_of_notMem (by simp),card_image_of_injective _ Nat.succ_injective]

/-- Changes are preserved by reflecting the circle. -/
theorem Changes.mirror (h : Changes (range (p+1)) x (P ∘ Circle.mirror p) (Q ∘ Circle.mirror p)) :
    Changes (range (p+1)) (x ∘ Circle.mirror p) P Q := by
  intro i hi ne
  obtain ⟨j,hj,n,e,d⟩ := h _ (mirror_mem hi) (by simpa [mirror_twice hi] using ne)
  exact ⟨_,mirror_mem hj,fun eq => n (by rw [eq,mirror_twice hj]),
    by simp [mirror_twice hj,e],d⟩

/-- If the extra point has the same colour on both halves, isolating
it does not introduce any isolated change in the physical blocks. -/
theorem Changes.isolate (h : Changes (range (p+1)) x P Q) (z : P 0 ↔ Q 0) :
    Changes (range (p+1)) (Circle.isolate x) P Q := by
  intro i hi ne
  obtain ⟨j,hj,n,e,d⟩ := h i hi ne
  exact ⟨j,hj,n,isolate_eq.mpr ⟨e,iff_of_false (fun v => ne (v.symm ▸ z))
    (fun v => d (v.symm ▸ z))⟩,d⟩

end SymFun.HookRibbon.Circle
