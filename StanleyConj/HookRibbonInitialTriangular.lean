import StanleyConj.HookRibbonInitialOrbitClosure

/-!
# Lower unitriangular conjugation on the matching closure

Codex, `bdd_circular_facets.md` §§3–4 at 52e4bc7 (unpublished).
Eliminate the last nontrivial column among both basis matrices by right
multiplication. The column used for clearing is a unit vector. Each step
therefore removes exactly one strict lower entry.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix

variable {p : ℕ} {pos : Bool} {L : List (ℕ × ℕ)}

/-- The two local matrices indexed by source colour. -/
abbrev LineBlocks (p : ℕ) := Bool → Matrix (Fin p) (Fin p) ℂ

/-- Simultaneous change on a single source colour by right multiplication. -/
def clearColumn (B : LineBlocks p) (t : Bool) (i j : Fin p) (u : ℂ) : LineBlocks p :=
  fun s => if s = t then B s * transvection i j (-u) else B s

/-- Locations of the nontrivial entries in the two lower triangles. -/
def strictEntries (B : LineBlocks p) : Finset (Bool × Fin p × Fin p) :=
  univ.filter fun e => e.2.2 < e.2.1 ∧ B e.1 e.2.1 e.2.2 ≠ 0

/-- In a lower unitriangular pair, the last occupied strict column
admits an elementary operation killing one entry without changing
any other entry. -/
theorem clearColumn_last {B : LineBlocks p} (hl : ∀ t, (B t).IsLowerTriangular)
    (hd : ∀ t i, B t i i = 1) (hne : (strictEntries B).Nonempty) :
    ∃ t i j, j < i ∧ let B' := clearColumn B t i j (B t i j); (∀ s, (B' s).IsLowerTriangular) ∧ (∀ s k, B' s k k = 1) ∧
        strictEntries B' ⊂ strictEntries B := by
  obtain ⟨⟨t,i,j⟩,he,hm⟩ := (strictEntries B).exists_max_image (fun e => e.2.2) hne
  have hij : j < i := (mem_filter.mp he).2.1
  let B' := clearColumn B t i j (B t i j)
  have hcol (r : Fin p) (hr : r ≠ i) : B t r i = 0 := by
    rcases hr.lt_or_gt with h|h
    · exact hl t h
    · by_contra hh
      exact hij.not_ge (hm (t,r,i) (mem_filter.mpr ⟨mem_univ _,h,hh⟩))
  have hkill : B' t i j = 0 := by simp [B',clearColumn,hd]
  have hrest (s : Bool) (r k : Fin p) (h : (s,r,k) ≠ (t,i,j)) : B' s r k = B s r k := by
    by_cases hs : s = t
    · subst s
      by_cases hk : k = j
      · subst k
        have hr : r ≠ i := fun h' => h (by rw [h'])
        simp [B',clearColumn,hcol r hr]
      · simp [B',clearColumn,hk]
    · simp [B',clearColumn,hs]
  refine ⟨t,i,j,hij,?_,?_,?_,?_⟩
  · intro s r k h
    change r < k at h
    change B' s r k = 0
    rw [hrest s r k (by rintro ⟨⟩; exact h.not_gt hij)]
    exact hl s h
  · intro s k
    change B' s k k = 1
    rw [hrest s k k (by rintro ⟨⟩; exact lt_irrefl _ hij),hd]
  · rintro ⟨s,r,k⟩ hk
    obtain ⟨hr,hk⟩ := (mem_filter.mp hk).2
    have h : (s,r,k) ≠ (t,i,j) := by rintro ⟨⟩; exact hk hkill
    exact mem_filter.mpr ⟨mem_univ _,hr,by rwa [← hrest s r k h]⟩
  · intro hsub
    exact (mem_filter.mp (hsub he)).2.2 hkill

/-- **Triangular conjugation on either line.** The intertwining
equations alone suffice. The target blocks are realized by some
point of the matching closure with their full square entries. -/
theorem matchingClosure_intertwine {M B : LineBlocks p} {x : NCoord p → ℂ}
    (hx : x ∈ matchingClosure p pos L)
    (hl : ∀ t, (B t).IsLowerTriangular) (hd : ∀ t i, B t i i = 1)
    (he : ∀ s, M s * B s = B (!s) * localBlocks pos x s) :
    ∃ y ∈ matchingClosure p pos L, localBlocks pos y = M := by
  by_cases hn : (strictEntries B).Nonempty
  · obtain ⟨t,i,j,hij,hl',hd',hsub⟩ := clearColumn_last hl hd hn
    let u := B t i j
    have hx' := matchingClosure_localShear hx t hij u
    refine matchingClosure_intertwine hx' hl' hd' ?_
    intro s
    rw [localBlocks_shear]
    have hinv : transvection i j (-u) * transvection i j u = 1 := by
      rw [transvection_mul_transvection_same _ _ hij.ne',neg_add_cancel,transvection_zero]
    by_cases hs : s = t
    · subst s
      simp only [clearColumn,u,Bool.not_eq_self,↓reduceIte,← Matrix.mul_assoc,he]
    · have hs' : (!s) = t := by cases s <;> cases t <;> simp at hs ⊢
      change M s * clearColumn B t i j u s = clearColumn B t i j u (!s) * _
      simp only [clearColumn,hs,hs',↓reduceIte,he,Matrix.mul_assoc,
        ← Matrix.mul_assoc (transvection i j (-u)) (transvection i j u),hinv,Matrix.one_mul]
  · have hB (t) : B t = 1 := by
      ext r k
      rcases lt_trichotomy r k with h|rfl|h
      · rw [hl t (show r < k from h),Matrix.one_apply_ne h.ne]
      · simp [hd]
      · rw [Matrix.one_apply_ne h.ne']
        exact of_not_not fun hh => hn ⟨(t,r,k),mem_filter.mpr ⟨mem_univ _,h,hh⟩⟩
    exact ⟨x,hx,funext fun s => by simpa [hB] using (he s).symm⟩
termination_by (strictEntries B).card
decreasing_by exact card_lt_card hsub

end SymFun.HookRibbon.Circular
