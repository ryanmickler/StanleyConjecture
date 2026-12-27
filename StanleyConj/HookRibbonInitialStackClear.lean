import StanleyConj.HookRibbonInitialStackPivot

/-!
# Eliminating the shortest remaining entry outside the matching

Codex, `bdd_circular_facets.md` §3, Lemma 4, at 52e4bc7 (unpublished). A
row operation on unmarked positions has trivial column action on the
other block. Dually a column operation on marked positions has trivial
row action. The other entries copied by the operation have strictly
larger width than the site being eliminated.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix

variable {p a b : ℕ} {S : Finset (LSite p)} {M : LineBlocks p}
  {pos t : Bool} {i j k : Fin p} {D : Finset (LocalSlot p)}

/-- The admissible set of extra entries is closed towards greater widths. -/
def WideSlots (D : Finset (LocalSlot p)) : Prop :=
  ∀ e ∈ D, ∀ f, slotWidth e < slotWidth f → f ∈ D

/-- An entry already valid for the old mask is valid for the new one
if it is distinct from the erased slot. -/
theorem StackMask.keep (h : StackMask S D M) {s : Bool} {x y : Fin p}
    (he : M s y x ≠ 0) (hn : (s,x,y) ≠ (t,i,j)) :
    StackAllowed S s x y ∧ (localArc s x y ∈ label S ∨ (s,x,y) ∈ D.erase (t,i,j)) :=
  ⟨(h s x y he).1,(h s x y he).2.imp_right fun hh => mem_erase.mpr ⟨hn,hh⟩⟩

/-- Clearing by a pivot strictly above the chosen entry. -/
theorem StackMask.clear_row (h : StackMask S D M) (hw : WideSlots D)
    (ha : StackAllowed S t i j) (hk : k < j) (hp : localArc t i k ∈ label S)
    (hn : M t k i ≠ 0) :
    StackMask S (D.erase (t,i,j)) (blockShear (!t) j k (-(M t j i / M t k i)) M) := by
  intro s x y he
  by_cases hs : s = t
  · subst s
    by_cases hy : y = j
    · subst y
      have ht : t ≠ (!t) := by cases t <;> decide
      simp only [blockShear,ite_eq_right ht,transvection_mul_apply_same] at he
      have hx : x ≠ i := by
        rintro rfl
        exact he (by rw [neg_mul,div_mul_cancel₀ _ hn,add_neg_cancel])
      by_cases hz : M t j x = 0
      · have h' : M t k x ≠ 0 := fun hh => he (by rw [hh,hz,mul_zero,zero_add])
        obtain ⟨⟨h₁,_,h₂⟩,hm⟩ := h t x k h'
        have hd := hm.resolve_left fun hq => hx (localArc_source_unique hq hp)
        have hlt : slotWidth (t,x,k) < slotWidth (t,x,j) := by simp only [slotWidth]; omega
        exact ⟨⟨h₁,ha.2.1,by omega⟩,Or.inr (mem_erase.mpr
          ⟨by simp [hx],hw _ hd _ hlt⟩)⟩
      · exact h.keep hz (by simp [hx])
    · apply h.keep _ (by simp [hy])
      simpa [blockShear,hy] using he
  · have hs' : s = (!t) := by cases s <;> cases t <;> simp at hs ⊢
    subst s
    have hz : M (!t) y j = 0 := of_not_not fun h' => ha.2.1 (h _ _ _ h').1.1
    apply h.keep _ (by simp)
    by_cases hx : x = k <;> simpa [blockShear,hx,hz] using he

/-- Clearing by a pivot strictly to the right of the chosen entry. -/
theorem StackMask.clear_col (h : StackMask S D M) (hw : WideSlots D)
    (ha : StackAllowed S t i j) (hk : i < k) (hp : localArc t k j ∈ label S)
    (hn : M t j k ≠ 0) :
    StackMask S (D.erase (t,i,j)) (blockShear t k i (M t j i / M t j k) M) := by
  intro s x y he
  by_cases hs : s = t
  · subst s
    by_cases hx : x = i
    · subst x
      simp only [blockShear,↓reduceIte,mul_transvection_apply_same] at he
      have hy : y ≠ j := by
        rintro rfl
        exact he (by rw [neg_mul,div_mul_cancel₀ _ hn,add_neg_cancel])
      by_cases hz : M t y i = 0
      · have h' : M t y k ≠ 0 := fun hh => he (by rw [hh,hz,mul_zero,zero_add])
        obtain ⟨⟨_,h₁,h₂⟩,hm⟩ := h t k y h'
        have hd := hm.resolve_left fun hq => hy (localArc_target_unique hq hp)
        have hlt : slotWidth (t,k,y) < slotWidth (t,i,y) := by simp only [slotWidth]; omega
        exact ⟨⟨ha.1,h₁,by omega⟩,Or.inr (mem_erase.mpr
          ⟨by simp [hy],hw _ hd _ hlt⟩)⟩
      · exact h.keep hz (by simp [hy])
    · apply h.keep _ (by simp [hx])
      simpa [blockShear,hx] using he
  · have hs' : s = (!t) := by cases s <;> cases t <;> simp at hs ⊢
    subst s
    have hz : M (!t) i x = 0 := by
      by_contra h'
      have hn := (h _ _ _ h').1.2.1
      rw [Bool.not_not] at hn
      exact hn ha.1
    apply h.keep _ (by simp)
    by_cases hy : y = k <;> simpa [blockShear,hy,hz] using he

end SymFun.HookRibbon.Circular
