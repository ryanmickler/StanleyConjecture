import StanleyConj.HookRibbonInitialCornerRaise

/-!
# Removing an attained pivot

Codex, `bdd_circular_chains.md` §4, proof of Lemma 5 at 52e4bc7
(unpublished). Once the last pivot is attained, subtract its normalized
column times its row. Every corner containing the pivot loses at least
one rank. The residual matrix is therefore bounded by the partial
permutation with this ray deleted.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset Matrix Module

variable {p d l u : ℕ} {I : Finset (Fin p)} {J : Fin p → Fin p}
  {A : Matrix (Fin p) (Fin p) ℂ} {k c : Fin p}

/-- A row zero on a matrix is zero on its projected suffix spans. -/
theorem cornerSpace_zero_row (s : Fin p) (hs : ∀ j, A s j = 0)
    (y : Fin p → ℂ) (hy : y ∈ cornerSpace A l u) : y s = 0 := by
  have he : cornerSpace A l u ≤ LinearMap.ker (LinearMap.proj s) := by
    apply cornerSpace_le
    intro i _
    change firstRows p u (A.col i) s = 0
    simp [firstRows_apply,hs]
  exact he hy

/-- Factor the attained pivot as a unit leading column times a
row supported through c. After removing it the remaining columns
satisfy all the smaller rank bounds. -/
theorem LastRay.delete (hk : LastRay I d k c) (h : CornerBound I J d A)
    (hn : A (J k) c ≠ 0) :
    ∃ w r : Fin p → ℂ, firstRows p (J k).val w = 0 ∧ w (J k) = 1 ∧
      (∀ j, c < j → r j = 0) ∧ CornerBound (I.erase k) J d (A - vecMulVec w r) := by
  let w := (A (J k) c)⁻¹ • A.col c
  let r := A (J k)
  let B := A - vecMulVec w r
  have hw : w (J k) = 1 := by simp [w,hn]
  have hz (i : Fin p) : B (J k) i = 0 := by simp [B,vecMulVec_apply,hw,r]
  refine ⟨w,r,by rw [show w = (A (J k) c)⁻¹ • A.col c from rfl,map_smul,
    hk.before h,smul_zero],hw,hk.after h _,?_⟩
  intro l u hu
  have hle : cornerSpace B l u ≤ cornerSpace A l u := by
    apply cornerSpace_le
    intro i hi
    have he : B.col i = A.col i - r i • w := by
      funext j
      simp [B,vecMulVec_apply,mul_comm]
    rw [he,map_sub,map_smul]
    apply sub_mem (cornerSpace_mem A u hi)
    by_cases hl : l ≤ c.val
    · rw [show w = (A (J k) c)⁻¹ • A.col c from rfl,map_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (cornerSpace_mem _ _ hl))
    · have h0 : r i = 0 := hk.after h _ _ (by omega)
      rw [h0,zero_smul]
      exact zero_mem _
  have hb := h l u hu
  rw [hk.erase_cap J l u] at hb
  split at hb
  · rename_i hpos
    obtain ⟨hl,hr⟩ := hpos
    have hlt : cornerSpace B l u < cornerSpace A l u := by
      refine lt_of_le_not_ge hle fun hge => ?_
      have he := cornerSpace_zero_row _ hz _ (hge (cornerSpace_mem A u hl))
      rw [firstRows_apply,ite_eq_left hr,Matrix.col_apply] at he
      exact hn he
    exact Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le hb)
  · exact (Submodule.finrank_mono hle).trans hb

end SymFun.HookRibbon.Circular
