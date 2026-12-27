import StanleyConj.HookRibbonInitialCornerBound

/-!
# Rank-one changes of corner spaces

Direct proof toward the orbit comparison of Codex,
`bdd_circular_chains.md` §4, Lemma 5 at 52e4bc7 (unpublished). A change
by a single column times a single row costs at most one in rank. It
costs nothing where the column or row is already in the corresponding
span.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset Matrix Module

variable {p l u v : ℕ} {A : Matrix (Fin p) (Fin p) ℂ}
  {w r : Fin p → ℂ} {z : ℂ}

/-- Projected columns of a rank-one perturbation. -/
theorem firstRows_change (A : Matrix (Fin p) (Fin p) ℂ) (w r : Fin p → ℂ)
    (z : ℂ) (u : ℕ) (i : Fin p) :
    firstRows p u ((A + z • vecMulVec w r).col i) =
      firstRows p u (A.col i) + (z * r i) • firstRows p u w := by
  rw [← map_smul,← map_add]
  congr 1
  funext j
  simp only [Matrix.col_apply,Matrix.add_apply,Matrix.smul_apply,vecMulVec_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

/-- If the added column lies in the suffix span, no corner on
that suffix gains rank. -/
theorem cornerSpace_change_col (hw : w ∈ colSpan A l p) (r : Fin p → ℂ) (z : ℂ) (u : ℕ) :
    cornerSpace (A + z • vecMulVec w r) l u ≤ cornerSpace A l u := by
  apply cornerSpace_le
  intro i hi
  rw [firstRows_change]
  exact add_mem (cornerSpace_mem _ _ hi) (Submodule.smul_mem _ _ ⟨_,hw,rfl⟩)

/-- When the row factor is one of the rows already visible, the
new corner space is contained in a linear image of the old one. -/
theorem cornerSpace_change_row {s : Fin p} (hs : s.val < u) (w : Fin p → ℂ) (z : ℂ)
    (A : Matrix (Fin p) (Fin p) ℂ) (l : ℕ) :
    finrank ℂ (cornerSpace (A + z • vecMulVec w (A s)) l u) ≤
      finrank ℂ (cornerSpace A l u) := by
  let f : (Fin p → ℂ) →ₗ[ℂ] (Fin p → ℂ) :=
    LinearMap.id + (LinearMap.proj s).smulRight (z • firstRows p u w)
  apply le_trans _ (Submodule.finrank_map_le f (cornerSpace A l u))
  apply Submodule.finrank_mono
  apply cornerSpace_le
  intro i hi
  refine ⟨_,cornerSpace_mem _ _ hi,?_⟩
  rw [firstRows_change]
  change firstRows p u (A.col i) + firstRows p u (A.col i) s • (z • firstRows p u w) = _
  rw [firstRows_apply,ite_eq_left hs,Matrix.col_apply,smul_smul,mul_comm (A s i)]

/-- Choose a direction vanishing before row a but visible before v.
Use the rightmost suffix that has such a vector. For every suffix
where this vector is unavailable the ranks through v and a coincide. -/
theorem cornerDirection (A : Matrix (Fin p) (Fin p) ℂ) {a : Fin p} (hav : a.val < v) :
    ∃ w : Fin p → ℂ, firstRows p a.val w = 0 ∧ firstRows p v w ≠ 0 ∧
      ∀ l, l ≤ p → w ∈ colSpan A l p ∨
        ∀ u ≤ v, finrank ℂ (cornerSpace A l u) ≤ finrank ℂ (cornerSpace A l a.val) := by
  classical
  let good (w : Fin p → ℂ) := firstRows p a.val w = 0 ∧ firstRows p v w ≠ 0
  let F := (range (p+1)).filter fun l => ∃ w ∈ colSpan A l p, good w
  have hn (l : ℕ) (hl : l ≤ p) (he : l ∉ F) (u : ℕ) (hu : u ≤ v) :
      finrank ℂ (cornerSpace A l u) ≤ finrank ℂ (cornerSpace A l a.val) := by
    apply cornerSpace_compare
    intro w hw ha
    have hz : firstRows p v w = 0 := of_not_not fun h =>
      he (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl),w,hw,ha,h⟩)
    exact (firstRows_zero _ _).mpr fun r hr =>
      (firstRows_zero _ _).mp hz _ (hr.trans_le hu)
  by_cases h : F.Nonempty
  · obtain ⟨j,hj,hm⟩ := F.exists_max_image id h
    obtain ⟨w,hw,ha,hv⟩ := (mem_filter.mp hj).2
    refine ⟨w,ha,hv,fun l hl => ?_⟩
    by_cases he : l ∈ F
    · left
      refine Submodule.span_mono (Set.image_mono ?_) hw
      intro i hi
      obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,le_trans (hm l he) h₁,h₂⟩
    · exact Or.inr (hn l hl he)
  · refine ⟨Pi.single a 1,?_,?_,fun l hl => Or.inr (hn l hl (fun he => h ⟨l,he⟩))⟩
    · apply (firstRows_zero _ _).mpr
      intro i hi
      exact Pi.single_eq_of_ne (show i ≠ a by omega) _
    · intro he
      simpa using (firstRows_zero _ _).mp he a hav

end SymFun.HookRibbon.Circular
