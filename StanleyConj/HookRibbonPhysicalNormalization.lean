import StanleyConj.HookRibbonCharacterMinimum
import StanleyConj.MixedDifferenceHooks
import StanleyConj.MacPairPolynomial
import StanleyConj.MacAtZero

/-!
# Removing the sign and Laurent shift of a physical coefficient

A normalized character has a nonzero value on each coordinate axis. For a polynomial
target this rules out negative shifts. A nonzero constant term rules out positive shifts.
At the origin an even number of differences has positive sign, so a positive constant
term also determines the common sign. For the Macdonald coefficient this constant term
is the Littlewood–Richardson coefficient by `MacZero.hasRes_macPair`.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open MvPolynomial MacZero

/-- In the two physical characters, collecting terms of order `d` according to the
number of `q - 1` factors gives the integral mixed difference expansion. -/
theorem Mixed.physical {d : ℕ} {y : QQt} (h : Mixed (indet : Fin 2 → QQt) d y) :
    HasMixedDifferenceExpansion ℕ d y := by
  induction h with
  | zero d => exact .zero ℕ d
  | one => exact .one (R := ℕ)
  | var i =>
    fin_cases i
    · simpa using! (HasMixedDifferenceExpansion.monomial (R := ℕ) 1 0)
    · simpa using! (HasMixedDifferenceExpansion.monomial (R := ℕ) 0 1)
  | sub i =>
    fin_cases i
    · simpa using! (HasMixedDifferenceExpansion.macQ_pow_mul_macT_pow_sub_one (R := ℕ) 1 0)
    · simpa using! (HasMixedDifferenceExpansion.macQ_pow_mul_macT_pow_sub_one (R := ℕ) 0 1)
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

/-- At the origin each difference contributes a factor of `-1`, while the two
characters have value zero. The absolute value can vanish. -/
theorem Mixed.origin {d : ℕ} {y : QQt} (h : Mixed (indet : Fin 2 → QQt) d y) :
    ∃ c : ℚ, 0 ≤ c ∧ HasRes y ((-1) ^ d * c) := by
  induction h with
  | zero d => exact ⟨0, le_rfl, by simpa using hasRes_zero⟩
  | one => exact ⟨1, zero_le_one, by simpa using hasRes_one⟩
  | var i =>
    refine ⟨0, le_rfl, ?_⟩
    rw [mul_zero]
    fin_cases i
    · exact hasRes_macQ
    · exact hasRes_macT
  | sub i =>
    refine ⟨1, zero_le_one, ?_⟩
    rw [mul_one, pow_one, ← zero_sub]
    fin_cases i
    · exact hasRes_macQ.sub hasRes_one
    · exact hasRes_macT.sub hasRes_one
  | add _ _ ih ik =>
    obtain ⟨a, ha, h⟩ := ih
    obtain ⟨b, hb, k⟩ := ik
    exact ⟨a + b, add_nonneg ha hb, by rw [mul_add]; exact h.add k⟩
  | mul _ _ ih ik =>
    obtain ⟨a, ha, h⟩ := ih
    obtain ⟨b, hb, k⟩ := ik
    exact ⟨a * b, mul_nonneg ha hb, by rw [pow_add, mul_mul_mul_comm]; exact h.mul k⟩

/-- Clear the negative powers of the Laurent character. -/
private theorem clear_laurent {s : ℕ} {m : Fin 2 → ℤ} {P Q : Pol}
    (h : algebraMap Pol QQt Q =
      (-1) ^ s * laurent m * algebraMap Pol QQt P) :
    Q * ∏ i, X i ^ (-m i).toNat = (-1) ^ s * (∏ i, X i ^ (m i).toNat) * P := by
  have hnat (u : Fin 2 → ℕ) :
      algebraMap Pol QQt (∏ i, X i ^ u i) = laurent (fun i => (u i : ℤ)) := by
    simp [laurent, indet]
  have he : m + (fun i => ((-m i).toNat : ℤ)) = (fun i => ((m i).toNat : ℤ)) := by
    funext i
    simp only [Pi.add_apply]
    omega
  apply algebraMap_pol_injective
  rw [map_mul, h, hnat, map_mul, map_mul, map_pow, map_neg, map_one, hnat, ← he, laurent_add]
  ac_rfl

/-- Axis nonvanishing for the normalized polynomial and a nonzero constant term for
the target force the Laurent shift to be trivial in both coordinates. -/
theorem laurent_shift_zero {s : ℕ} {m : Fin 2 → ℤ} {P Q : Pol}
    (h : algebraMap Pol QQt Q = (-1) ^ s * laurent m * algebraMap Pol QQt P)
    (hp : ∀ i, 0 < eval (axisPoint i) P) (hq : constantCoeff Q ≠ 0) : m = 0 := by
  have e := clear_laurent h
  have hnonneg (i : Fin 2) : 0 ≤ m i := by
    by_contra! hi
    have hi' : (m i).toNat = 0 := by omega
    have he := congrArg (eval (axisPoint i)) e
    simp only [map_mul, map_prod, map_pow, eval_X, map_neg, map_one] at he
    have hz : (∏ j, axisPoint i j ^ (-m j).toNat) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [show axisPoint i i = 0 by simp [axisPoint], zero_pow (by omega)])
    have hn : (∏ j, axisPoint i j ^ (m j).toNat) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      by_cases hj : j = i
      · simp [hj, hi']
      · exact pow_ne_zero _ (by norm_num [axisPoint, hj])
    rw [hz, mul_zero] at he
    exact mul_ne_zero (mul_ne_zero (by simp) hn) (hp i).ne' he.symm
  have hw (i : Fin 2) : (-m i).toNat = 0 := by have := hnonneg i; omega
  have hc := congrArg constantCoeff e
  simp only [hw, pow_zero, Finset.prod_const_one, mul_one, map_mul, map_prod, map_pow,
    constantCoeff_X] at hc
  funext i
  apply le_antisymm _ (hnonneg i)
  by_contra! hi
  have hz : (∏ j, (0 : ℚ) ^ (m j).toNat) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow (by change 0 < m i at hi; omega))
  rw [hz, mul_zero, zero_mul] at hc
  exact hq hc

/-- A polynomial with positive constant term already has the normalized sign and
exponents. This applies to the physical coefficient on Schur support. -/
theorem PositiveNormalization.physical {N : ℕ} {G : QQt} {c : ℚ}
    (h : PositiveNormalization (σ := Fin 2) N G)
    (hpoly : ∃ Q : Pol, algebraMap Pol QQt Q = G)
    (hres : HasRes G c) (hc : 0 < c) :
    HasMixedDifferenceExpansion ℕ (2 * N) G := by
  rcases h with rfl | ⟨s, m, P, he, hp, hm⟩
  · exact .zero ℕ _
  obtain ⟨Q, rfl⟩ := hpoly
  have hq : constantCoeff Q ≠ 0 := ((hasRes_algebraMap Q).unique hres).trans_ne hc.ne'
  have hshift := laurent_shift_zero he hp hq
  rw [hshift, show laurent (0 : Fin 2 → ℤ) = 1 by simp [laurent], mul_one] at he
  rcases Nat.even_or_odd s with hs | hs
  · rw [hs.neg_one_pow, one_mul] at he
    rw [he]
    exact hm.physical
  · rw [hs.neg_one_pow, neg_one_mul] at he
    obtain ⟨d, hd, hval⟩ := hm.origin
    rw [pow_mul, neg_one_sq, one_pow, one_mul] at hval
    rw [he] at hres
    exact False.elim (hc.not_ge ((hres.unique hval.neg).le.trans (neg_nonpos.mpr hd)))

end SymFun.HookRibbon.Characters
