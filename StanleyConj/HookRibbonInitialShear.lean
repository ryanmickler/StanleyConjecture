import StanleyConj.HookRibbonInitialDistance
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Elementary conjugation on the circular complex

Codex, `bdd_circular_loops.md` §§1–3, at 52e4bc7. For the inclusion of a
product of orbits we use a direct lift of each transvection. The key
calculation is that the signed displacement of the changed entry
increases by twice the row-index difference.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Matrix

variable {p a b : ℕ}

/-- Coordinate and sign of the contribution of an elementary change
of basis on colour t. The target block gains a row, and the source
block loses a column. -/
def shearTerm (t : Bool) (i j : Fin p) : NCoord p → ℂ × NCoord p
  | .A r s => if t then (if r = i then 1 else 0, .A j s)
    else (if s = j then -1 else 0, .A r i)
  | .B r s => if t then (if s = j then -1 else 0, .B r i)
    else (if r = i then 1 else 0, .B j s)

/-- Conjugation by the elementary matrix on the selected colour. -/
def shearPoint (t : Bool) (i j : Fin p) (u : ℂ) (v : NCoord p → ℂ) (c : NCoord p) : ℂ :=
  v c + u * (shearTerm t i j c).1 * v (shearTerm t i j c).2

/-- The two matrix operations on A. -/
theorem matA_shear (t : Bool) (i j : Fin p) (u : ℂ) (v : NCoord p → ℂ) :
    matA (shearPoint t i j u v) =
      if t then transvection i j u * matA v else matA v * transvection i j (-u) := by
  ext r s
  cases t
  · by_cases h : s = j
    · subst s
      simp [matA,shearPoint,shearTerm]
    · simp [matA,shearPoint,shearTerm,h]
  · by_cases h : r = i
    · subst r
      simp [matA,shearPoint,shearTerm]
    · simp [matA,shearPoint,shearTerm,h]

/-- The two matrix operations on B. -/
theorem matB_shear (t : Bool) (i j : Fin p) (u : ℂ) (v : NCoord p → ℂ) :
    matB (shearPoint t i j u v) =
      if t then matB v * transvection i j (-u) else transvection i j u * matB v := by
  ext r s
  cases t
  · by_cases h : r = i
    · subst r
      simp [matB,shearPoint,shearTerm]
    · simp [matB,shearPoint,shearTerm,h]
  · by_cases h : s = j
    · subst s
      simp [matB,shearPoint,shearTerm]
    · simp [matB,shearPoint,shearTerm,h]

/-- Elementary changes of basis preserve both zero products and the
two rank bounds, without full rank hypotheses. -/
theorem shearPoint_mem (t : Bool) {i j : Fin (a+b+1)} (h : i ≠ j) (u : ℂ)
    {v : NCoord (a+b+1) → ℂ} (hv : v ∈ Zset a b) :
    shearPoint t i j u v ∈ Zset a b := by
  obtain ⟨hab,hba,ha,hb⟩ := hv
  have hinv : transvection i j (-u) * transvection i j u = 1 := by
    rw [transvection_mul_transvection_same _ _ h, neg_add_cancel, transvection_zero]
  change _ ∧ _ ∧ _ ∧ _
  rw [matA_shear,matB_shear]
  cases t
  · exact ⟨by simp only [Bool.false_eq_true,↓reduceIte,mul_assoc,← mul_assoc
                (transvection i j (-u)) (transvection i j u),hinv,one_mul,hab],
      by simp [mul_assoc,← mul_assoc (matB v) (matA v),hba],
      (rank_mul_le_left _ _).trans ha,(rank_mul_le_right _ _).trans hb⟩
  · exact ⟨by simp [mul_assoc,← mul_assoc (matA v) (matB v),hab],
      by simp only [↓reduceIte,mul_assoc,← mul_assoc (transvection i j (-u))
                (transvection i j u),hinv,one_mul,hba],
      (rank_mul_le_right _ _).trans ha,(rank_mul_le_left _ _).trans hb⟩

/-- Signed displacement in the physical indexing of either block. -/
theorem signedStep_blocks (r s : Fin p) :
    signedStep true (.A r s) = 2*(r.val : ℤ)+1-2*s.val ∧
    signedStep true (.B r s) = 2*(r.val : ℤ)+1-(2*s.val+2) := by
  constructor
  · simpa [lineEntry] using signedStep_entry true false s r
  · simpa [lineEntry] using signedStep_entry true true s r

/-- Every nonzero transfer has the same signed displacement. -/
theorem shearTerm_step (t : Bool) (i j : Fin p) (c : NCoord p)
    (h : (shearTerm t i j c).1 ≠ 0) :
    signedStep true c = signedStep true (shearTerm t i j c).2 +
      2*((i.val : ℤ) - j.val) := by
  cases c with
  | A r s =>
    cases t <;> simp [shearTerm] at h ⊢
    · subst s
      rw [(signedStep_blocks _ _).1,(signedStep_blocks _ _).1]
      omega
    · subst r
      rw [(signedStep_blocks _ _).1,(signedStep_blocks _ _).1]
      omega
  | B r s =>
    cases t <;> simp [shearTerm] at h ⊢
    · subst r
      rw [(signedStep_blocks _ _).2,(signedStep_blocks _ _).2]
      omega
    · subst s
      rw [(signedStep_blocks _ _).2,(signedStep_blocks _ _).2]
      omega

end SymFun.HookRibbon.Circular
