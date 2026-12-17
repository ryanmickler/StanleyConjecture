import StanleyConj.MacStanleySums
import StanleyConj.MacAtZero
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Schur normalization of Macdonald Stanley sums

Substitute `t = s² q` with `s` transcendental, then take the constant term at `q = 0`
after clearing a denominator nonzero at the origin. The resulting identity is in the
Laurent polynomial ring in `s`. This proves `prop:physicalschur` of
`wall_factorization_2.tex`, and hence the weight clause for every representing sum.
-/

open MvPolynomial SymFun StanleyDiagram

namespace MacStanleySums

noncomputable section

private abbrev K := RatFunc ℚ
private abbrev B := Polynomial K
private abbrev L := RatFunc K

private def spec₀ : MacZero.Pol →ₐ[ℚ] Polynomial (Polynomial ℚ) :=
  aeval ![Polynomial.X, Polynomial.C (Polynomial.X ^ 2) * Polynomial.X]

private theorem spec₀_monomial (m : Fin 2 →₀ ℕ) (a : ℚ) :
    spec₀ (monomial m a) =
      Polynomial.monomial (m 0 + m 1) (Polynomial.monomial (2 * m 1) a) := by
  unfold spec₀
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_pow,
    ← map_pow, ← pow_mul]
  rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
  calc
    _ = Polynomial.C (Polynomial.C a * Polynomial.X ^ (2 * m 1)) *
        Polynomial.X ^ (m 0 + m 1) := by rw [map_mul, pow_add]; ring
    _ = _ := by rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial]

private theorem spec₀_injective : Function.Injective spec₀ := by
  apply (injective_iff_map_eq_zero spec₀).mpr
  intro p hp
  ext m
  have hm := congrArg (fun P : Polynomial (Polynomial ℚ) =>
    (P.coeff (m 0 + m 1)).coeff (2 * m 1)) hp
  conv at hm => lhs; arg 1; arg 1; rw [p.as_sum]
  simp only [map_sum, spec₀_monomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Polynomial.coeff_zero] at hm
  rw [Finset.sum_eq_single m] at hm
  · simpa using hm
  · intro b _ hb
    by_cases h : b 0 + b 1 = m 0 + m 1
    · have h' : 2 * b 1 ≠ 2 * m 1 := by
        intro he
        apply hb
        apply Finsupp.ext
        intro j
        fin_cases j
        · change b 0 = m 0; omega
        · change b 1 = m 1; omega
      rw [if_pos h, Polynomial.coeff_monomial, if_neg h']
    · simp [h]
  · intro hb
    simp [notMem_support_iff.mp hb]

private def spec : MacZero.Pol →+* B :=
  (Polynomial.mapRingHom (algebraMap (Polynomial ℚ) K)).comp spec₀.toRingHom

private def ι : QQt →+* L :=
  IsFractionRing.lift (g := (algebraMap B L).comp spec)
    ((RatFunc.algebraMap_injective K).comp
      ((Polynomial.map_injective _ (RatFunc.algebraMap_injective ℚ)).comp spec₀_injective))

private theorem ι_spec (p : MacZero.Pol) :
    ι (algebraMap MacZero.Pol QQt p) = algebraMap B L (spec p) :=
  IsFractionRing.lift_algebraMap _ p

private theorem spec_q : spec (X 0) = Polynomial.X := by simp [spec, spec₀]

private theorem spec_t : spec (X 1) = Polynomial.C (RatFunc.X ^ 2) * Polynomial.X := by
  simp [spec, spec₀, RatFunc.algebraMap_X]

private theorem spec_const (p : MacZero.Pol) :
    Polynomial.constantCoeff (spec p) = ((MvPolynomial.constantCoeff p : ℚ) : K) := by
  suffices h : (Polynomial.constantCoeff.comp spec) =
      (algebraMap ℚ K).comp MvPolynomial.constantCoeff by
    exact DFunLike.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [spec, spec₀]
  · intro j
    fin_cases j <;> simp [spec_q, spec_t]

private def sUnit : Kˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

private def laurentEval : LaurentPolynomial ℚ →+* K :=
  LaurentPolynomial.eval₂ (algebraMap ℚ K) sUnit

private theorem laurentEval_injective : Function.Injective laurentEval := by
  apply (injective_iff_map_eq_zero laurentEval).mpr
  intro f hf
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow f
  have he := congrArg laurentEval hp
  rw [map_mul, hf, zero_mul] at he
  have he' : laurentEval p.toLaurent = algebraMap (Polynomial ℚ) K p := by
    rw [laurentEval, LaurentPolynomial.eval₂_toLaurent]
    exact Polynomial.eval₂_algebraMap_X p (IsScalarTower.toAlgHom ℚ (Polynomial ℚ) K)
  rw [he', ← map_zero (algebraMap (Polynomial ℚ) K)] at he
  have hp0 := RatFunc.algebraMap_injective ℚ he
  rw [hp0, map_zero] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_right
    (LaurentPolynomial.isUnit_T _).ne_zero

private def evalAtS : SLaurent →+ K where
  toFun f := f.sum fun k a => (a : K) * RatFunc.X ^ k
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul])

private theorem evalAtS_eq (f : SLaurent) :
    evalAtS f = laurentEval (AddMonoidAlgebra.ofCoeff f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single n a =>
    change (Finsupp.single n a).sum (fun k a => (a : K) * (RatFunc.X : K) ^ k) = _
    rw [Finsupp.sum_single_index (by simp)]
    change _ = laurentEval (AddMonoidAlgebra.single n a)
    rw [LaurentPolynomial.single_eq_C_mul_T, laurentEval, LaurentPolynomial.eval₂_C_mul_T]
    simp [sUnit]

private theorem evalAtS_injective : Function.Injective evalAtS := by
  intro f g h
  rw [evalAtS_eq, evalAtS_eq] at h
  exact congrArg AddMonoidAlgebra.coeff (laurentEval_injective h)

private def hpoly (st : HookState) (ρ : YoungDiagram) (c : ℕ × ℕ) : B :=
  match st with
  | .U => 1 - Polynomial.X ^ (ρ.arm c + 1) *
      (Polynomial.C (RatFunc.X ^ 2) * Polynomial.X) ^ ρ.leg c
  | .L => 1 - Polynomial.X ^ ρ.arm c *
      (Polynomial.C (RatFunc.X ^ 2) * Polynomial.X) ^ (ρ.leg c + 1)

private theorem hpoly_const (st : HookState) (ρ : YoungDiagram) (c : ℕ × ℕ) :
    Polynomial.constantCoeff (hpoly st ρ c) = 1 := by
  cases st <;> simp [hpoly, pow_succ]

private theorem hpoly_map (st : HookState) (ρ : YoungDiagram) (c : ℕ × ℕ) :
    algebraMap B L (hpoly st ρ c) = macHook (ι macQ) (ι macT) st ρ c := by
  have hq := ι_spec (X 0)
  have ht := ι_spec (X 1)
  rw [spec_q] at hq
  rw [spec_t] at ht
  change ι macQ = _ at hq
  change ι macT = _ at ht
  cases st <;> simp [hpoly, macHook, macUpper, macLower, hq, ht]

private theorem ι_sqrt : IsSqrtTonq ι (RatFunc.C (K := K) RatFunc.X) := by
  unfold IsSqrtTonq
  change _ * ι (algebraMap MacZero.Pol QQt (X 0)) = ι (algebraMap MacZero.Pol QQt (X 1))
  rw [ι_spec, ι_spec, spec_q, spec_t, map_mul, RatFunc.algebraMap_C, map_pow]

private theorem map_eval_shift (f : SLaurent) (w : ℤ) :
    algebraMap B L (Polynomial.C (evalAtS (shift f w))) =
      lpEval ι f (RatFunc.C RatFunc.X) * (RatFunc.C RatFunc.X : L) ^ w := by
  rw [RatFunc.algebraMap_C]
  unfold lpEval
  change RatFunc.C ((shift f w).sum (fun k a => (a : K) * (RatFunc.X : K) ^ k)) = _
  rw [shift, Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_mul])]
  unfold Finsupp.sum
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_ratCast, map_zpow₀]
  rw [zpow_add₀ ((map_ne_zero RatFunc.C).2 RatFunc.X_ne_zero)]
  ring

/-- Schur normalization of any representing Macdonald Stanley sum. -/
theorem macSchurNormalization : MacSchurNormalization := by
  intro Q hQ μ ν lam φ hφ hR
  let P : B := ∑ D, Polynomial.C (evalAtS (shift (φ D) (-(weight D)))) * value hpoly D
  have hP : algebraMap B L P = ι (macPair macQ macT Q μ ν lam) := by
    rw [← hR L ι _ ι_sqrt]
    simp only [P, map_sum, map_mul, map_eval_shift, macStanleyValue]
    apply Finset.sum_congr rfl
    intro D _
    simp only [value, map_mul, map_prod, hpoly_map]
  obtain ⟨a, b, hb, hab, hc⟩ := MacZero.hasRes_macPair hQ μ ν lam
  have hh : P * spec b = spec a := by
    apply RatFunc.algebraMap_injective K
    simpa only [map_mul, hP, ι_spec] using congrArg ι hab
  have he := congrArg (Polynomial.constantCoeff (R := K)) hh
  simp only [map_mul, spec_const] at he
  rw [hc, Rat.cast_mul] at he
  have hP₀ : Polynomial.constantCoeff P = (lrCoeff μ ν lam : K) := by
    apply mul_right_cancel₀ (show ((MvPolynomial.constantCoeff b : ℚ) : K) ≠ 0 by
      exact_mod_cast hb)
    simpa using he
  have hsum : ∑ D, shift (φ D) (-(weight D)) = Finsupp.single 0 (lrCoeff μ ν lam) := by
    apply evalAtS_injective
    have hvalue (D : StanleyDiagram μ ν lam) : Polynomial.constantCoeff (value hpoly D) = 1 := by
      simp only [value, map_mul, map_prod, hpoly_const, Finset.prod_const_one, mul_one]
    have hC (x : K) : Polynomial.constantCoeff (Polynomial.C x) = x := by simp
    simp only [P, map_sum, map_mul, hC, hvalue, mul_one] at hP₀
    rw [map_sum, hP₀]
    simp [evalAtS, Finsupp.sum_single_index]
  refine ⟨hsum, ?_⟩
  have hn := congrArg (Finsupp.mapDomain.addMonoidHom Neg.neg : SLaurent →+ SLaurent) hsum
  rw [map_sum] at hn
  simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, neg_zero] at hn
  have hflip (f : SLaurent) (hf : IsInvInvariant f) (w : ℤ) :
      (Finsupp.mapDomain Neg.neg) (shift f (-w)) = shift f w := by
    ext k
    have hn := Finsupp.mapDomain_apply neg_injective (shift f (-w)) (-k)
    rw [neg_neg] at hn
    rw [hn]
    have hs (u x : ℤ) : shift f u x = f (x - u) := by
      unfold shift
      have h := Finsupp.mapDomain_apply (add_left_injective (a := u)) f (x - u)
      rwa [sub_add_cancel] at h
    rw [hs, hs, show -k - -w = -(k - w) by omega, hf]
  simpa only [hflip _ (hφ _) _] using hn

/-- For an inversion-symmetric Stanley sum representing the Macdonald coefficient, the sum
of diagram weights multiplied by their Laurent coefficients evaluated at `s = 1` is zero.
This consequence of Schur normalization does not assume coefficient integrality. -/
theorem weight_clause (Q : YoungDiagram → SymFun QQt) (hQ : IsMacdonaldP macQ macT Q)
    {μ ν lam : YoungDiagram} (φ : StanleyDiagram μ ν lam → SLaurent)
    (hφ : IsMacStanleySum φ) (hR : MacRepresents Q φ) :
    ∑ D, at1 (φ D) * (weight D : ℚ) = 0 :=
  weight_clause_of_schur macSchurNormalization Q hQ φ hφ hR

/-- The weight-zero clause is redundant in the general Macdonald structure conjecture.
Existence of an integral representing sum is still open. -/
theorem macstanley_iff_exists_integral_representation :
    wall_factorization_2_conj_macstanley ↔
      ∀ Q : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT Q →
        ∀ μ ν lam : YoungDiagram, ∃ φ : StanleyDiagram μ ν lam → SLaurent,
          IsMacStanleySum φ ∧ (∀ D, HasIntCoeffs (φ D)) ∧ MacRepresents Q φ :=
  wall_factorization_2_conj_macstanley_iff macSchurNormalization

end

end MacStanleySums
