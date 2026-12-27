import StanleyConj.HookRibbonInitialCornerSpace

/-!
# The maximal available column of the partial permutation

Codex, `bdd_circular_chains.md` §4, proof of Lemma 5 at 52e4bc7
(unpublished). We work directly with the matrix bounded by the partial
permutation. With the last source k fixed, the pivot of column k-d is
either missing or at or below row J k.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset Matrix Module

variable {p d l u v : ℕ} {I : Finset (Fin p)} {J : Fin p → Fin p}
  {A : Matrix (Fin p) (Fin p) ℂ} {k c : Fin p}

/-- The available number of rays, with exclusive row bound u. -/
def cornerCap (I : Finset (Fin p)) (J : Fin p → Fin p) (d l u : ℕ) :=
  (I.filter fun i => l+d ≤ i.val ∧ (J i).val < u).card

/-- Every corner fits the specified number of rays. -/
def CornerBound (I : Finset (Fin p)) (J : Fin p → Fin p) (d : ℕ)
    (A : Matrix (Fin p) (Fin p) ℂ) : Prop :=
  ∀ l u, u ≤ p → finrank ℂ (cornerSpace A l u) ≤ cornerCap I J d l u

/-- Conversion from the inclusive corner bounds of the geometric
comparison. The empty row prefix has rank zero. -/
theorem cornerBound_of_rank
    (h : ∀ l u, u < p → (rectPad A true l u).rank ≤ endCount I J (l+d) u) :
    CornerBound I J d A := by
  intro l u hu
  cases u with
  | zero =>
    have he : cornerSpace A l 0 ≤ ⊥ := by
      apply cornerSpace_le
      intro i _
      rw [(firstRows_zero _ _).mpr (by simp)]
      exact zero_mem _
    rw [le_bot_iff.mp he,finrank_bot]
    exact Nat.zero_le _
  | succ u =>
    rw [finrank_cornerSpace]
    simpa only [cornerCap,endCount,Nat.lt_succ_iff] using h l u hu

/-- A zero capacity forces the entries in that corner to vanish. -/
theorem CornerBound.entry (h : CornerBound I J d A) (hu : u ≤ p)
    (he : ∀ i ∈ I, l+d ≤ i.val → u ≤ (J i).val)
    (r j : Fin p) (hr : r.val < u) (hj : l ≤ j.val) : A r j = 0 := by
  have hz : (I.filter fun i => l+d ≤ i.val ∧ (J i).val < u) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hi,hl,hv⟩ := mem_filter.mp hi
    exact hv.not_ge (he i hi hl)
  have hw := h l u hu
  rw [cornerCap,hz,card_empty,nonpos_iff_eq_zero,Submodule.finrank_eq_zero] at hw
  have hm := cornerSpace_mem A u hj
  rw [hw,Submodule.mem_bot] at hm
  exact (firstRows_zero _ _).mp hm _ hr

/-- Source k is last in I and corresponds to the actual column c
after allowing for the physical shift d. -/
structure LastRay (I : Finset (Fin p)) (d : ℕ) (k c : Fin p) : Prop where
  /-- The source is available. -/
  mem : k ∈ I
  /-- All other sources are earlier. -/
  last : ∀ j ∈ I, j ≤ k
  /-- The source accounts for the shift. -/
  shift : c.val + d = k.val

/-- Columns strictly after c vanish. -/
theorem LastRay.after (hk : LastRay I d k c) (h : CornerBound I J d A)
    (r j : Fin p) (hj : c < j) : A r j = 0 := by
  apply h.entry (le_refl p) (l := j.val) _ r j r.isLt le_rfl
  intro i hi hl
  have := hk.last i hi
  have := hk.shift
  omega

/-- Column c vanishes before row J k. -/
theorem LastRay.before (hk : LastRay I d k c) (h : CornerBound I J d A) :
    firstRows p (J k).val (A.col c) = 0 := by
  apply (firstRows_zero _ _).mpr
  intro r hr
  apply h.entry (J k).isLt.le (l := c.val) _ r c hr le_rfl
  intro i hi hl
  have he : i = k := le_antisymm (hk.last i hi) (show k.val ≤ i.val by rwa [← hk.shift])
  rw [he]

/-- Delete the last ray from the capacity. Exactly the corners
containing its position lose one. -/
theorem LastRay.erase_cap (hk : LastRay I d k c) (J : Fin p → Fin p) (l u : ℕ) :
    cornerCap I J d l u = cornerCap (I.erase k) J d l u +
      if l ≤ c.val ∧ (J k).val < u then 1 else 0 := by
  let F := I.filter fun i => l+d ≤ i.val ∧ (J i).val < u
  have he : ((I.erase k).filter fun i => l+d ≤ i.val ∧ (J i).val < u) = F.erase k := by
    ext i
    simp [F,and_assoc]
  have hm : k ∈ F ↔ l ≤ c.val ∧ (J k).val < u := by
    simp [F,hk.mem,← hk.shift]
  rw [cornerCap,cornerCap,he]
  split
  · rename_i h
    exact (card_erase_add_one (hm.mpr h)).symm
  · rename_i hn
    rw [erase_eq_of_notMem (mt hm.mp hn),add_zero]

/-- If the row interval includes the pivot and the column suffix
includes c, its capacity has increased by at least one. -/
theorem LastRay.slack (hk : LastRay I d k c) (hl : l ≤ c.val) (hu : (J k).val < u) :
    cornerCap I J d l (J k).val + 1 ≤ cornerCap I J d l u := by
  rw [hk.erase_cap J l u,hk.erase_cap J l (J k).val,ite_eq_left (show l ≤ c.val ∧ (J k).val < u from ⟨hl,hu⟩),
    ite_eq_right (by simp : ¬ (l ≤ c.val ∧ (J k).val < (J k).val)),add_zero]
  apply Nat.add_le_add_right
  apply card_le_card
  intro i hi
  obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,h₁,h₂.trans hu⟩

end SymFun.HookRibbon.Circular
