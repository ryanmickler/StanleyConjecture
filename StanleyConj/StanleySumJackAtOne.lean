import StanleyConj.JackIntegrality
import StanleyConj.MacAtZero
import StanleyConj.StanleySumDefs

/-!
# Evaluation of the integral Jack pairing at one

This proves `UnionCorr.StanleySum.JackAtOne` of `StanleySumDefs.lean` and supplies
the sign argument in *The Littlewood–Richardson coefficient of a triple as a local
invariant of the union correspondence on Hilbert schemes of points*, merged note
of 6–7 December 2026, Corollary 10.2, p. 21.

We first lift the integral Jack functions to the power-sum algebra over ℚ[α],
using the augmented monomial expansion from `JackIntegrality.lean`. Evaluation at
one changes the diagonal scalar product to Hall's. After division by the hook
product, the specialized family is monic, triangular and orthogonal, hence is
the Schur family by `MacZero.isOrthoTriangular_schur` and uniqueness. This avoids
evaluating any rational function at a possible pole.
-/

open MvPolynomial SymFun

noncomputable section
namespace UnionCorr.StanleySum

namespace AtOne

local notation "K" => RatFunc ℚ
local notation "R" => Polynomial ℚ
local notation "ι" => algebraMap (Polynomial ℚ) (RatFunc ℚ)
local notation "ev" => Polynomial.evalRingHom (1 : ℚ)

variable {P : YoungDiagram → SymFun K}

/-- Each integral Jack function has a polynomial lift in the power-sum basis.
Use the library proofs of Knop–Sahi, *A recursion and a combinatorial formula
for Jack polynomials*, [q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1),
Theorem 1.1, p. 2, and the integral augmented monomial expansion in Macdonald,
*Symmetric Functions and Hall Polynomials*, 2nd ed. (1995), I §6, Example 10,
p. 110. -/
theorem exists_jackJ_lift (hP : IsJackP jackAlpha P) (lam : YoungDiagram) :
    ∃ f : SymFun R, MvPolynomial.map ι f = jackJ jackAlpha P lam := by
  classical
  have hJ : SymFun.IsHomogeneous (jackJ jackAlpha P lam) lam.size :=
    isHomogeneous_smul (hP.homogeneous lam) _
  rw [← RingHom.mem_range, eq_sum_monomialSF hJ]
  apply Subring.sum_mem
  intro μ hμ
  obtain ⟨hlen, hne⟩ := (Set.Finite.mem_toFinset (finite_monSupport _ _)).mp hμ
  obtain ⟨p, hp⟩ := knop_sahi1996_thm_1_1_augmented_monomial hP lam μ
    (size_eq_of_monCoeff_ne_zero hJ hlen hne)
  obtain ⟨b, hb⟩ := macdonald1995_i_ex_6_10_augmented_monomial_integral μ
  rw [hp, mul_comm, ← smul_smul, ← hb, ← C_mul']
  refine ⟨C (p.map (algebraMap ℕ ℚ)) * MvPolynomial.map (Int.castRingHom R) b, ?_⟩
  have he : (ι).comp (Int.castRingHom R) = Int.castRingHom K := Subsingleton.elim _ _
  rw [map_mul, map_C, map_map, he, ← RatFunc.aeval_X_left_eq_algebraMap,
    Polynomial.aeval_map_algebraMap]

/-- A polynomial identity in the generic parameter specializes at one. -/
private lemma eval_eq_of_map_eq {p q : R} (h : ι p = ι q) : ev p = ev q :=
  congrArg ev (RatFunc.algebraMap_injective ℚ h)

/-- The monomial coefficient of a polynomial lift specializes to the coefficient
of the specialized symmetric function. The change of basis is rational. -/
private lemma monCoeff_lift (f : SymFun R) (N : ℕ) (μ : YoungDiagram) :
    ∃ p : R, ι p = monCoeff N μ (MvPolynomial.map ι f) ∧
      ev p = monCoeff N μ (MvPolynomial.map ev f) := by
  refine ⟨∑ ρ ∈ f.support,
    coeff ρ f * Polynomial.C (monCoeff N μ (monomial ρ 1 : SymFun ℚ)), ?_, ?_⟩
  · rw [JackLimit.monCoeff_eq_sum (RatFunc.C : ℚ →+* K) N μ _ (support_map_subset _ f)]
    simp only [map_sum, map_mul, RatFunc.algebraMap_C, coeff_map]
  · rw [JackLimit.monCoeff_eq_sum (RingHom.id ℚ) N μ _ (support_map_subset _ f)]
    simp [map_sum, map_mul, coeff_map]

/-- Evaluating a lifted Jack scalar product at one gives the Hall scalar product,
including when the supports shrink under specialization. -/
private lemma form_lift (f g : SymFun R) :
    ∃ p : R, ι p = jackForm jackAlpha (MvPolynomial.map ι f) (MvPolynomial.map ι g) ∧
      ev p = hallForm (MvPolynomial.map ev f) (MvPolynomial.map ev g) := by
  refine ⟨∑ ρ ∈ f.support, coeff ρ f * coeff ρ g *
    ((PowType.zee ρ : R) * Polynomial.X ^ PowType.length ρ), ?_, ?_⟩
  · rw [jackForm, diagForm_eq_sum_of_subset _ (support_map_subset _ f)]
    simp [jackWeight, jackAlpha, map_sum, coeff_map]
  · rw [hallForm, diagForm_eq_sum_of_subset _ (support_map_subset _ f)]
    simp [map_sum, coeff_map]

/-- The ordinary hook product of the partition in rational coefficients. -/
def hookProduct (lam : YoungDiagram) : ℚ :=
  ∏ c ∈ lam.cells, ((lam.arm c + lam.leg c + 1 : ℕ) : ℚ)

/-- The hook product is nonzero, also for the empty diagram. -/
theorem hookProduct_ne_zero (lam : YoungDiagram) : hookProduct lam ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity

/-- At one the lower Jack hook product becomes the ordinary hook product. -/
private lemma jackC_lift (lam : YoungDiagram) :
    ∃ p : R, ι p = jackC jackAlpha lam ∧ ev p = hookProduct lam := by
  refine ⟨∏ c ∈ lam.cells, ((lam.leg c : R) + 1 + (lam.arm c : R) * Polynomial.X), ?_, ?_⟩
  · simp [map_prod, jackC, jackLower, jackAlpha]
  · rw [map_prod, hookProduct]
    apply Finset.prod_congr rfl
    intro c _
    simp
    ring

/-- Specializing the lift of each integral Jack function and dividing by its
hook product gives a monic triangular family, orthogonal for the Hall form. -/
private theorem isOrthoTriangular_specialize (hP : IsJackP jackAlpha P)
    (F : YoungDiagram → SymFun R) (hF : ∀ lam, MvPolynomial.map ι (F lam) = jackJ jackAlpha P lam) :
    IsOrthoTriangular hallForm
      (fun lam => (hookProduct lam)⁻¹ • MvPolynomial.map ev (F lam)) := by
  refine ⟨fun lam => ?_, fun lam => ?_, fun lam μ hμ h => ?_, fun lam μ h => ?_⟩
  · apply isHomogeneous_smul
    have hj : SymFun.IsHomogeneous (MvPolynomial.map ι (F lam)) lam.size := by
      rw [hF]
      exact isHomogeneous_smul (hP.homogeneous lam) _
    intro d hd
    apply hj
    intro hzero
    rw [coeff_map] at hzero
    have h0 := RatFunc.algebraMap_injective ℚ (hzero.trans (map_zero ι).symm)
    exact hd (by rw [coeff_map, h0, map_zero])
  · obtain ⟨p, hp, he⟩ := monCoeff_lift (F lam) lam.size lam
    obtain ⟨q, hq, hq1⟩ := jackC_lift lam
    rw [hF, jackJ, monCoeff_smul, hP.monic, mul_one] at hp
    rw [monCoeff_smul, ← he, eval_eq_of_map_eq (hp.trans hq.symm), hq1,
      inv_mul_cancel₀ (hookProduct_ne_zero _)]
  · apply hP.triangular lam μ hμ
    intro h0
    obtain ⟨p, hp, he⟩ := monCoeff_lift (F lam) lam.size μ
    rw [hF, jackJ, monCoeff_smul, h0, mul_zero] at hp
    have heq := (RatFunc.algebraMap_injective ℚ) (hp.trans (map_zero ι).symm)
    apply h
    rw [monCoeff_smul, ← he, heq, map_zero, mul_zero]
  · obtain ⟨p, hp, he⟩ := form_lift (F lam) (F μ)
    have ho : diagForm (jackWeight jackAlpha) (P lam) (P μ) = 0 := hP.orthogonal lam μ h
    rw [hF, hF, jackJ, jackJ, jackForm, diagForm_smul_right, diagForm_comm,
      diagForm_smul_right, diagForm_comm, ho, mul_zero, mul_zero] at hp
    have heq := (RatFunc.algebraMap_injective ℚ) (hp.trans (map_zero ι).symm)
    rw [heq, map_zero] at he
    unfold hallForm at he ⊢
    rw [diagForm_smul_right, diagForm_comm, diagForm_smul_right, diagForm_comm,
      ← he, mul_zero, mul_zero]

/-- The specialization at one of every polynomial lift of the integral Jack
family is the Schur family multiplied by the ordinary hook products. -/
theorem specialize_jackJ (hP : IsJackP jackAlpha P)
    (F : YoungDiagram → SymFun R) (hF : ∀ lam, MvPolynomial.map ι (F lam) = jackJ jackAlpha P lam)
    (lam : YoungDiagram) :
    MvPolynomial.map ev (F lam) = hookProduct lam • (schur lam : SymFun ℚ) := by
  have h := congrFun (IsOrthoTriangular.unique (w := fun ρ => (ρ.zee : ℚ))
    MacZero.hallForm_anisotropic (isOrthoTriangular_specialize hP F hF)
    MacZero.isOrthoTriangular_schur) lam
  change (hookProduct lam)⁻¹ • MvPolynomial.map ev (F lam) = (schur lam : SymFun ℚ) at h
  rw [← h, smul_smul, mul_inv_cancel₀ (hookProduct_ne_zero _), one_smul]

end AtOne

open AtOne in
/-- **The integral Jack pairing at one.** The value is the Schur
Littlewood–Richardson coefficient times the three ordinary hook products.
This proves the specialization used in the sign argument of Corollary 10.2
of the merged union note (6–7 December 2026), p. 21, for all triples. -/
theorem jackAtOne_holds : JackAtOne := by
  intro P hP μ ν lam p hp
  choose F hF using exists_jackJ_lift hP
  obtain ⟨q, hq, he⟩ := form_lift (F μ * F ν) (F lam)
  rw [map_mul, hF, hF, hF] at hq
  have heq : p = q := RatFunc.algebraMap_injective ℚ (hp.trans hq.symm)
  rw [map_mul, specialize_jackJ hP F hF, specialize_jackJ hP F hF,
    specialize_jackJ hP F hF, smul_mul_smul_comm, hallForm, diagForm_smul_right,
    diagForm_comm, diagForm_smul_right, diagForm_comm] at he
  rw [heq, ← Polynomial.coe_evalRingHom, he]
  rw [lrCoeff_eq_hallForm]
  unfold hallForm hookProduct
  ring

end UnionCorr.StanleySum
end
