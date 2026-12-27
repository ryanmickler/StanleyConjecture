import StanleyConj.HookRibbonConnectedTransport

/-!
# The two reductions for an arbitrary noncrossing partition

Theorem S1 in §2 of the unpublished `shelling.md` at `787214f`. A
shortest pair of points of one block is consecutive if there are no
singleton blocks. Rotate just before the singleton or between the
consecutive points to apply one of the induction steps.
-/

namespace SymFun.HookRibbon.Circle

open Finset Equiv

variable {A : Finset ℕ} {t : ℕ → ℕ} {k : ℕ} {R : Finset ℕ → ℕ}

/-- A singleton block or consecutive points of the same block. -/
theorem NC.leaf_or_pair (ht : NC A t) (hne : A.Nonempty) :
    (∃ i ∈ A, ∀ j ∈ A, t j = t i → j = i) ∨
    ∃ a ∈ A, ∃ b ∈ A, a < b ∧ t a = t b ∧ ∀ j ∈ A, a < j → b ≤ j := by
  by_cases leaf : ∃ i ∈ A, ∀ j ∈ A, t j = t i → j = i
  · exact .inl leaf
  push Not at leaf
  right
  let pairs := (A ×ˢ A).filter fun e => e.1 < e.2 ∧ t e.1 = t e.2
  have pair (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) (l : i < j) (e : t i = t j) :
      (i,j) ∈ pairs := mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,l,e⟩
  have ne : pairs.Nonempty := by
    obtain ⟨i,hi⟩ := hne
    obtain ⟨j,hj,e,f⟩ := leaf i hi
    rcases f.lt_or_gt with l | l
    · exact ⟨_,pair j i hj hi l e⟩
    · exact ⟨_,pair i j hi hj l e.symm⟩
  obtain ⟨⟨a,b⟩,hab,hm⟩ := exists_min_image pairs (fun e => e.2-e.1) ne
  simp only [pairs,mem_filter,mem_product] at hab
  obtain ⟨⟨ha,hb⟩,l,e⟩ := hab
  have dist (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) (lt : i < j) (eq : t i = t j) :
      b-a ≤ j-i := hm _ (pair i j hi hj lt eq)
  refine ⟨a,ha,b,hb,l,e,?_⟩
  intro i hi u
  by_contra! r
  have neq : t a ≠ t i := fun g => by have := dist a i ha hi u g; omega
  obtain ⟨j,hj,eq,diff⟩ := leaf i hi
  have inside := ht.inside ha hb hi hj e eq.symm neq ⟨u,r⟩
  rcases diff.lt_or_gt with g | g
  · have := dist j i hj hi g eq
    omega
  · have := dist i j hi hj g eq.symm
    omega

/-- A starting point can be sent to 0 by a permutation preserving
cyclic order in both directions. -/
theorem start_at {i : ℕ} (hi : i ∈ A) :
    ∃ f : Perm ℕ, f i = 0 ∧ Turn A f ∧ Turn (A.image f) f.symm ∧
      ∀ a ∈ A, ∀ b ∈ A, f a < f b ↔ (i ≤ a ∧ b < i) ∨ (a < b ∧ (a < i ↔ b < i)) := by
  let N := A.max' ⟨i,hi⟩ + 1
  have bound (a : ℕ) (ha : a ∈ A) : a < N := Nat.lt_succ_of_le (le_max' _ _ ha)
  have h := bound _ hi
  refine ⟨rotation N i h.le,rotation_start h,rotation_turn _ bound,rotation_back _ bound,?_⟩
  intro a ha b hb
  have := bound _ ha
  have := bound _ hb
  change rotateIndex N i a < rotateIndex N i b ↔ _
  unfold rotateIndex
  split_ifs <;> omega

/-- After a suitable turn the singleton is first, or the two endpoints
are in the same block. Only those two cases are needed. -/
theorem NC.reduce (ht : NC A t) (hne : A.Nonempty) :
    ∃ f : Perm ℕ, Turn A f ∧ Turn (A.image f) f.symm ∧
      ((0 ∈ A.image f ∧ (t ∘ f.symm) 0 ∉ ((A.image f).erase 0).image (t ∘ f.symm)) ∨
       ∃ z ∈ A.image f, Ends ((A.image f).erase z) z ∧ (t ∘ f.symm) z = (t ∘ f.symm) 0) := by
  rcases ht.leaf_or_pair hne with ⟨i,hi,e⟩ | ⟨a,ha,b,hb,l,e,g⟩
  · obtain ⟨f,hf,h,g,_⟩ := start_at hi
    refine ⟨f,h,g,.inl ⟨hf ▸ mem_image_of_mem f hi,?_⟩⟩
    intro bad
    obtain ⟨j,hj,eq⟩ := mem_image.mp bad
    obtain ⟨ne,hm⟩ := mem_erase.mp hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    simp only [Function.comp_apply,← hf,symm_apply_apply] at eq
    exact ne ((congrArg f (e _ hu eq)).trans hf)
  · obtain ⟨f,hf,h,h',ord⟩ := start_at hb
    have pos : 0 < f a := by
      rw [← hf,ord b hb a ha]
      exact .inl ⟨le_rfl,l⟩
    refine ⟨f,h,h',.inr ⟨f a,mem_image_of_mem f ha,⟨?_,?_⟩,?_⟩⟩
    · exact mem_erase.mpr ⟨pos.ne,hf ▸ mem_image_of_mem f hb⟩
    · intro j hj
      obtain ⟨ne,hm⟩ := mem_erase.mp hj
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
      have := g u hu
      have neq : u ≠ a := fun eq => ne (congrArg f eq)
      rw [ord _ hu _ ha]
      omega
    · simpa only [Function.comp_apply,← hf,symm_apply_apply] using e

/-- Noncrossing restricts to an arbitrary subset. -/
theorem NC.restrict {B : Finset ℕ} (ht : NC A t) (hb : B ⊆ A) : NC B t :=
  fun _ _ _ _ a b c d => ht (hb a) (hb b) (hb c) (hb d)

end SymFun.HookRibbon.Circle
