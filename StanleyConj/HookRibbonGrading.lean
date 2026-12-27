import StanleyConj.HookRibbonGerm
import StanleyConj.GeoPLemmas
import StanleyConj.WindowAideal
import StanleyConj.UnionKPolyRegrade

/-!
# The multigraded tangent cone of the hook matrix germ

Codex, `bdd_hook_germ.md` §§1, 3–4, (1)–(3), at `52e4bc7` (13 December
2026). The grading is positive even at the extreme ranks. Scaling the
open set preserves both matrix equations and the determinant.
Consequently the reduced closure is homogeneous and passing to its
ordinary tangent cone at zero preserves the entire multigraded Hilbert
function.
-/

noncomputable section

namespace SymFun.HookRibbon

open Geo Geo.PLem UnionCorr UnionCorr.Window.AidealAux MvPolynomial

/-- Give the entries of `A` degree `2b+1`, those of `B` degree `2a+1`
and both pivots degree `p=a+b+1`. -/
def hookDegree (a b : ℕ) : GBasis (a+b+1) → ℤ
  | .row _ => 2 * (b : ℤ) + 1
  | .col _ => 0
  | .beta => 2 * ((a : ℤ) + b + 1)

/-- The weights of the hook matrix germ admit a strictly positive grading
for every pair of ranks. -/
theorem wY_positive (a b : ℕ) : IsPositiveGrading (wY a b) := by
  refine ⟨chiOf (hookDegree a b), fun i => ?_⟩
  cases i <;>
    simp only [wY, map_sub, map_zsmul, map_sum, chiOf_tt, chiOf_bet, hookDegree, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zsmul_eq_mul] <;>
    push_cast <;> nlinarith

variable {a b : ℕ}

/-- A sum of weights multiplies their complex characters. -/
private theorem chi_sum {p : ℕ} (τ : GBasis p → ℂˣ) (f : Fin p → Wt p)
    (s : Finset (Fin p)) :
    (chiU (∑ i ∈ s, f i) τ : ℂ) = ∏ i ∈ s, (chiU (f i) τ : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [chiU_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, chiU_add, Units.val_mul, ih, Finset.prod_insert hi]

/-- A natural multiple of a weight raises its character to that power. -/
private theorem chi_nat {p : ℕ} (τ : GBasis p → ℂˣ) (u : Wt p) (k : ℕ) :
    (chiU ((k : ℤ) • u) τ : ℂ) = (chiU u τ : ℂ) ^ k := by
  induction k with
  | zero => simp [chiU_zero]
  | succ k ih => rw [Nat.cast_succ, add_smul, one_smul, chiU_add, Units.val_mul, ih, pow_succ]

/-- Every determinant summand of `A` has weight `∑ᵢ tᵢᵢ`. -/
theorem ymatA_det_torus (τ : GBasis (a+b+1) → ℂˣ) (z : YCoord (a+b+1) → ℂ) :
    (ymatA (torusAct (wY a b) τ z)).det =
      (chiU (∑ i, tt i i) τ : ℂ) * (ymatA z).det := by
  rw [Matrix.det_apply', Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have he : (∑ i, tt (σ i) i) = ∑ i, tt i i := by
    simp only [tt, Finset.sum_add_distrib, Equiv.sum_comp σ]
  simp only [ymatA, torusAct, wY, Finset.prod_mul_distrib]
  rw [← chi_sum τ (fun i => tt (σ i) i), he]
  ring

/-- A product of matrices scaled entrywise by characters transforms
as a scalar matrix when each summand in an entry has the same weight
and each diagonal weight is `β`. -/
private theorem scalar_product {p : ℕ} (τ : GBasis p → ℂˣ)
    (A B : Matrix (Fin p) (Fin p) ℂ) (r s : Fin p → Fin p → Wt p)
    (d : Fin p → Fin p → Wt p) (hd : ∀ i, d i i = bet)
    (he : ∀ i j k, r i k + s k j = d i j) {u : ℂ} (hu : A * B = u • 1) :
    (Matrix.of fun i k => (chiU (r i k) τ : ℂ) * A i k) *
      (Matrix.of fun k j => (chiU (s k j) τ : ℂ) * B k j) =
      ((chiU bet τ : ℂ) * u) • (1 : Matrix (Fin p) (Fin p) ℂ) := by
  ext i j
  rw [Matrix.mul_apply]
  trans (chiU (d i j) τ : ℂ) * (A * B) i j
  · rw [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← he i j k, chiU_add, Units.val_mul, Matrix.of_apply, Matrix.of_apply]
    ring
  · rw [hu]
    by_cases h : i = j
    · subst j
      simp [hd]
    · simp [h]

/-- The scaled pivot product has weight `β`. -/
theorem pivot_product_torus (τ : GBasis (a+b+1) → ℂˣ) (z : YCoord (a+b+1) → ℂ) :
    torusAct (wY a b) τ z .U * torusAct (wY a b) τ z .V =
      (chiU bet τ : ℂ) * (z .U * z .V) := by
  have he : wY a b .U + wY a b .V = bet := by
    simp only [wY, add_smul, one_smul]
    abel
  rw [torusAct, torusAct, mul_mul_mul_comm, ← Units.val_mul, ← chiU_add, he]

/-- The diagonal torus preserves the open inverse pairs with the prescribed
determinant. Only `UV ≠ 0` and the defining equations are used. -/
theorem Yopen_stable (τ : GBasis (a+b+1) → ℂˣ) {z : YCoord (a+b+1) → ℂ}
    (hz : z ∈ Yopen a b) : torusAct (wY a b) τ z ∈ Yopen a b := by
  obtain ⟨hu,hab,hba,hdet⟩ := hz
  simp only [Yopen, Set.mem_ofPred_eq, pivot_product_torus]
  refine ⟨mul_ne_zero (Units.ne_zero _) hu, ?_, ?_, ?_⟩
  · exact scalar_product τ (ymatA z) (ymatB z) tt (fun k j => bet - tt j k)
      (fun i j => bet + row i - row j) (by intro i; abel)
      (by intros; unfold tt; abel) hab
  · exact scalar_product τ (ymatB z) (ymatA z) (fun i k => bet - tt k i) tt
      (fun i j => bet + col j - col i) (by intro i; abel)
      (by intros; unfold tt; abel) hba
  · have he : (∑ i, tt i i) = wY a b .U + (b : ℤ) • bet := (sub_add_cancel _ _).symm
    rw [ymatA_det_torus, hdet, he, chiU_add, Units.val_mul, chi_nat, mul_pow]
    unfold torusAct
    ring

/-- The ideal of the reduced closure is homogeneous for the full grading. -/
theorem Yideal_homogeneous (a b : ℕ) : IsHomogeneousIdeal (wY a b) (Yideal a b) :=
  vanishingIdeal_isHomogeneous _ _ fun τ _ hz => Yopen_stable τ hz

/-- Passing to the ordinary tangent cone at the origin of `Y` preserves
its multigraded K-polynomial. No regular-section hypothesis is needed. -/
theorem kPoly_tangentCone_Y (a b : ℕ) :
    kPoly (wY a b) (tangentConeIdeal (Yideal a b)) = kPoly (wY a b) (Yideal a b) := by
  funext γ
  unfold kPoly
  rw [StairTC.hilb_tangentConeIdeal _ (wY_positive a b) _ (Yideal_homogeneous a b)]

end SymFun.HookRibbon
