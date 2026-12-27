import StanleyConj.HookRibbonConnectedContraction

/-!
# Changing the starting point on the circle

Theorem S1, §2 of the unpublished `shelling.md` at `787214f`. The ground
set can be sparse. Rotate a finite initial segment of the natural numbers,
leaving everything else fixed, and transfer the cyclic interval test and
the noncrossing and line conditions along that permutation.
-/

namespace SymFun.HookRibbon.Circle

open Finset Equiv

variable {A I : Finset ℕ} {f : Perm ℕ} {N a : ℕ} {x : ℕ → ℕ}

/-- The permutation acts on A by cutting at a and moving the first
part to the end. -/
def Turn (A : Finset ℕ) (f : Perm ℕ) : Prop :=
  ∃ a : ℕ, ∀ i ∈ A, ∀ j ∈ A, f i < f j ↔
    (a ≤ i ∧ j < a) ∨ (i < j ∧ (i < a ↔ j < a))

/-- Move a to the start within the initial segment of length N. -/
def rotateIndex (N a i : ℕ) :=
  if i < N then if i < a then i+N-a else i-a else i

/-- A rotation followed by its complementary shift fixes every point. -/
theorem rotateIndex_back (h : a ≤ N) (i : ℕ) :
    rotateIndex N (N-a) (rotateIndex N a i) = i := by
  unfold rotateIndex
  split_ifs <;> omega

/-- The cyclic renumbering as a permutation of the ambient natural numbers. -/
def rotation (N a : ℕ) (h : a ≤ N) : Perm ℕ where
  toFun := rotateIndex N a
  invFun := rotateIndex N (N-a)
  left_inv := rotateIndex_back h
  right_inv := by
    intro i
    simpa only [Nat.sub_sub_self h] using rotateIndex_back (Nat.sub_le N a) i

/-- The selected first point receives index zero. -/
theorem rotation_start (h : a < N) : rotation N a h.le a = 0 := by
  change rotateIndex N a a = 0
  simp [rotateIndex,h]

/-- The permutation implements the promised cut order. -/
theorem rotation_turn (h : a ≤ N) (ha : ∀ i ∈ A, i < N) : Turn A (rotation N a h) := by
  refine ⟨a,fun i hi j hj => ?_⟩
  have := ha i hi
  have := ha j hj
  change rotateIndex N a i < rotateIndex N a j ↔ _
  unfold rotateIndex
  split_ifs <;> omega

/-- The inverse rotation also acts by a cut on the rotated points. -/
theorem rotation_back (h : a ≤ N) (ha : ∀ i ∈ A, i < N) :
    Turn (A.image (rotation N a h)) (rotation N a h).symm := by
  have hb : ∀ i ∈ A.image (rotation N a h), i < N := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have := ha j hj
    change rotateIndex N a j < N
    unfold rotateIndex
    split_ifs <;> omega
  exact rotation_turn (Nat.sub_le N a) hb

/-- A turn sends four increasing points into one of their four cyclic orders. -/
theorem Turn.four (h : Turn A f) {i j k l : ℕ} (hi : i ∈ A) (hj : j ∈ A)
    (hk : k ∈ A) (hl : l ∈ A) (b : i < j) (c : j < k) (d : k < l) :
    (f i < f j ∧ f j < f k ∧ f k < f l) ∨
    (f j < f k ∧ f k < f l ∧ f l < f i) ∨
    (f k < f l ∧ f l < f i ∧ f i < f j) ∨
    (f l < f i ∧ f i < f j ∧ f j < f k) := by
  obtain ⟨a,e⟩ := h
  simp only [e _ hi _ hj,e _ hj _ hk,e _ hk _ hl,e _ hl _ hi]
  omega

/-- Noncrossing pulls back along a change of the first point. -/
theorem Turn.nc (h : Turn A f) (hn : NC (A.image f) x) : NC A (x ∘ f) := by
  intro i j k l hi hj hk hl b c d e g
  have a₁ := mem_image_of_mem f hi
  have a₂ := mem_image_of_mem f hj
  have a₃ := mem_image_of_mem f hk
  have a₄ := mem_image_of_mem f hl
  rcases h.four hi hj hk hl b c d with ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩
  · exact hn a₁ a₂ a₃ a₄ u v w e g
  · exact e.trans (hn a₂ a₃ a₄ a₁ u v w g e.symm).symm
  · exact e.trans ((hn a₃ a₄ a₁ a₂ u v w e.symm g.symm).trans g.symm)
  · exact (hn a₄ a₁ a₂ a₃ u v w g.symm e).symm.trans g.symm

/-- The arc condition on the three common classes pulls back along a turn. -/
theorem Turn.arcs {α : Type*} {g : ℕ → α} (h : Turn A f)
    (ha : Arcs (A.image f) g) : Arcs A (g ∘ f) := by
  intro i j k l hi hj hk hl b c d
  have a₁ := mem_image_of_mem f hi
  have a₂ := mem_image_of_mem f hj
  have a₃ := mem_image_of_mem f hk
  have a₄ := mem_image_of_mem f hl
  rcases h.four hi hj hk hl b c d with ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩
  · exact ha a₁ a₂ a₃ a₄ u v w
  · exact arcs_rotate (ha a₂ a₃ a₄ a₁ u v w)
  · exact arcs_rotate (arcs_rotate (ha a₃ a₄ a₁ a₂ u v w))
  · exact arcs_rotate (arcs_rotate (arcs_rotate (ha a₄ a₁ a₂ a₃ u v w)))

/-- A linear interval sent across the cut becomes the complement of a
linear interval. Otherwise it stays linear. -/
theorem Turn.gap (h : Turn A f) (hi : Gap A I) : Cyclic (A.image f) (I.image f) := by
  obtain ⟨a,e⟩ := h
  have sub : I.image f ⊆ A.image f := image_mono _ hi.1
  refine ⟨sub,?_⟩
  by_cases split : ∃ u ∈ I, ∃ v ∈ I, u < a ∧ a ≤ v
  · right
    obtain ⟨u,hu,v,hv,l,r⟩ := split
    rw [← image_sdiff _ _ f.injective]
    refine ⟨image_mono _ sdiff_subset,?_⟩
    intro b c d hb hc hd b' c'
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hb
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hc
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
    obtain ⟨ia,in'⟩ := mem_sdiff.mp hi'
    obtain ⟨ja,jn⟩ := mem_sdiff.mp hj'
    apply mem_image_of_mem
    refine mem_sdiff.mpr ⟨hk,fun ki => ?_⟩
    have out (i : ℕ) (ia : i ∈ A) (ni : i ∉ I) :
        (i < u ∧ i < k) ∨ (v < i ∧ k < i) := by
      have e₁ : ¬ (u ≤ i ∧ i ≤ v) := fun g => ni (hi.2 hu hv ia g.1 g.2)
      have e₂ : ¬ (k ≤ i ∧ i ≤ u) := fun g => ni (hi.2 ki hu ia g.1 g.2)
      have e₃ : ¬ (v ≤ i ∧ i ≤ k) := fun g => ni (hi.2 hv ki ia g.1 g.2)
      omega
    have := out i ia in'
    have := out j ja jn
    have := e k hk i ia
    have := e j ja k hk
    omega
  · left
    refine ⟨sub,?_⟩
    intro b c d hb hc hd b' c'
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hb
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hc
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
    have := e k hk i (hi.1 hi')
    have := e j (hi.1 hj') k hk
    have n : ¬ (i < a ∧ a ≤ j) := fun g => split ⟨i,hi',j,hj',g⟩
    have m : ¬ (j < a ∧ a ≤ i) := fun g => split ⟨j,hj',i,hi',g⟩
    exact mem_image_of_mem _ (hi.2 hi' hj' hk (by omega) (by omega))

/-- A cyclic interval remains a cyclic interval after changing the start. -/
theorem Turn.cyclic (h : Turn A f) (hi : Cyclic A I) : Cyclic (A.image f) (I.image f) := by
  rcases hi.2 with g | g
  · exact h.gap g
  have e := (h.gap g).2
  have sub : I.image f ⊆ A.image f := image_mono _ hi.1
  have eq : A.image f \ (A.image f \ I.image f) = I.image f := by
    ext i
    simp only [mem_sdiff]
    have h' : i ∈ I.image f → i ∈ A.image f := fun h => sub h
    tauto
  rw [image_sdiff _ _ f.injective,eq] at e
  exact ⟨sub,e.symm⟩

end SymFun.HookRibbon.Circle
