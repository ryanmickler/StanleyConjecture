import StanleyConj.SchurComparison
import EnumerativeCombinatorics.SymmetricFunction.ScalarProduct.Schur

/-!
# Power sums and symmetric series over a field of characteristic zero

`SymFun.seriesEquiv F` identifies our polynomial ring in the power sums with
Axiom Math's bounded-degree symmetric series. The same equivalence applies to
the Jack field `RatFunc ℚ` and the Macdonald field `QQt`.

R. P. Stanley, *Enumerative Combinatorics*, Vol. 2 (1999), Corollary 7.7.2,
p. 298, gives the power-sum presentation over ℚ. We extend it to characteristic
zero using two facts from [EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics/tree/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction).
The Hall pairing detects each power-sum coefficient after extension of scalars.
Newton's identities put the complete functions in the image, and they generate
the ring by Stanley, Corollary 7.6.2, p. 297.
-/

noncomputable section

open EnumerativeCombinatorics MvPolynomial

namespace SymFun

section ChangeOfScalars

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Changing coefficients preserves the inverse Hall Gram matrix. Its determinant
is a unit over every commutative ring, so the image of the inverse is an inverse. -/
private theorem map_inv_hallGram (φ : R →+* S) (n : ℕ) :
    φ.mapMatrix (hallGram R n)⁻¹ = (hallGram S n)⁻¹ := by
  have h : φ.mapMatrix (hallGram R n) = hallGram S n := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, hallGram_apply, hallGram_apply,
      ← MvPowerSeries.coeff_map, map_hsymmPartFun]
  symm
  apply Matrix.inv_eq_left_inv
  rw [← h, ← map_mul, Matrix.nonsing_inv_mul _ (isUnit_det_hallGram R n), map_one]

/-- The Hall product of Stanley, §7.9, (7.30), p. 306, commutes with a change
of coefficient ring when the first series is symmetric of bounded degree. This makes
the sum of the degree pairings finite over both rings. -/
theorem map_hallInner (φ : R →+* S) {f : MvPowerSeries ℕ R}
    (hf : f ∈ symmetricFunctions R) (g : MvPowerSeries ℕ R) :
    φ (hallInner R f g) = hallInner S (MvPowerSeries.map φ f) (MvPowerSeries.map φ g) := by
  obtain ⟨N, hN⟩ := exists_degreeLE_of_mem hf
  have hS : DegreeLE S N (MvPowerSeries.map φ f) := by
    intro d hd
    rw [MvPowerSeries.coeff_map, hN d hd, map_zero]
  rw [hallInner_eq_sum_of_degreeLE_left hN, hallInner_eq_sum_of_degreeLE_left hS, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [hallInnerDeg_eq_sum_inv_hallGram_mul, ← map_inv_hallGram φ n,
    RingHom.mapMatrix_apply, Matrix.map_apply, MvPowerSeries.coeff_map, map_sum, map_mul]

/-- Evaluation at the power sums, with the symmetry and degree bound included. -/
private def evalPowerSums (R : Type*) [CommRing R] : SymFun R →ₐ[R] symmetricFunctions R :=
  aeval fun k : ℕ+ => (⟨psumFun R k, (psumFun_mem_symmetricFunctionsDeg R k).1⟩ :
    symmetricFunctions R)

/-- Evaluate a polynomial in the power sums as a series in the individual variables.
This homomorphism is defined over any commutative ring. -/
def toSeriesOver (R : Type*) [CommRing R] : SymFun R →ₐ[R] MvPowerSeries ℕ R :=
  (symmetricFunctions R).val.comp (evalPowerSums R)

/-- Every power-sum polynomial gives an invariant series of bounded degree. -/
theorem toSeriesOver_mem (f : SymFun R) : toSeriesOver R f ∈ symmetricFunctions R :=
  (evalPowerSums R f).property

/-- The generator indexed by `k` is the sum of the `k`-th powers of the variables. -/
theorem toSeriesOver_X (R : Type*) [CommRing R] (k : ℕ+) :
    toSeriesOver R (X k) = psumFun R k := by
  rw [toSeriesOver, AlgHom.comp_apply, evalPowerSums, aeval_X]
  rfl

/-- Over ℚ the evaluation agrees with the map used by the classical LR comparison. -/
theorem toSeriesOver_rat : toSeriesOver ℚ = toSeries :=
  MvPolynomial.algHom_ext fun k => (toSeriesOver_X ℚ k).trans (powerSumEquiv_p k).symm

/-- The coefficients of a power sum are zero or one in every coefficient ring. -/
private theorem map_psumFun (φ : R →+* S) (n : ℕ) :
    MvPowerSeries.map φ (psumFun R n) = psumFun S n := by
  ext d
  rw [MvPowerSeries.coeff_map]
  simp only [MvPowerSeries.coeff_apply, psumFun, apply_ite φ, map_one, map_zero]

/-- Substituting the power sums commutes with every homomorphism of coefficient rings. -/
theorem toSeriesOver_map (φ : R →+* S) (f : SymFun R) :
    toSeriesOver S (MvPolynomial.map φ f) = MvPowerSeries.map φ (toSeriesOver R f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [map_C, show C (φ c) = algebraMap S (SymFun S) (φ c) from rfl,
      show C c = algebraMap R (SymFun R) c from rfl, AlgHom.commutes, AlgHom.commutes]
    exact (MvPowerSeries.map_C φ c).symm
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f k hf => rw [map_mul, map_X, map_mul, map_mul, map_mul, hf,
      toSeriesOver_X, toSeriesOver_X, map_psumFun]

end ChangeOfScalars

variable (F : Type*) [Field F] [CharZero F]

/-- Stanley, Proposition 7.9.3, (7.34), p. 306, over a field of characteristic
zero. Extend the rational identity along the canonical map from ℚ to `F`. -/
theorem hallInner_toSeriesOver_pMon (ρ σ : PowType) :
    hallInner F (toSeriesOver F (pMon ρ)) (toSeriesOver F (pMon σ)) =
      if ρ = σ then (ρ.zee : F) else 0 := by
  have h := map_hallInner (algebraMap ℚ F) (toSeriesOver_mem (pMon ρ))
    (toSeriesOver ℚ (pMon σ))
  rw [← toSeriesOver_map, ← toSeriesOver_map, toSeriesOver_rat, hallInner_toSeries_pMon] at h
  simpa only [pMon, map_monomial, map_one, apply_ite (algebraMap ℚ F), map_natCast, map_zero]
    using h.symm

omit [CharZero F] in
/-- Expand a series in power sums using the finite support of its polynomial. -/
private theorem toSeriesOver_eq_sum (f : SymFun F) :
    toSeriesOver F f = ∑ ρ ∈ f.support, coeff ρ f • toSeriesOver F (pMon ρ) := by
  conv_lhs => rw [f.as_sum, map_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← map_smul, pMon, smul_monomial, smul_eq_mul, mul_one]

/-- Pairing with `p_ρ` recovers the coefficient of `p_ρ` times `z_ρ`. -/
theorem hallInner_toSeriesOver_pMon_left (ρ : PowType) (f : SymFun F) :
    hallInner F (toSeriesOver F (pMon ρ)) (toSeriesOver F f) = coeff ρ f * (ρ.zee : F) := by
  obtain ⟨N, hN⟩ := exists_degreeLE_of_mem (toSeriesOver_mem (R := F) (pMon ρ))
  rw [toSeriesOver_eq_sum F f, hallInner_sum_smul_right_of_degreeLE _ hN]
  simp only [hallInner_toSeriesOver_pMon, mul_ite, mul_zero, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, zero_mul]

/-- Over any field of characteristic zero, the Hall form on power-sum polynomials
is Axiom Math's Hall product of the corresponding symmetric series. -/
theorem hallInner_toSeriesOver (f g : SymFun F) :
    hallInner F (toSeriesOver F f) (toSeriesOver F g) = hallForm f g := by
  obtain ⟨N, hN⟩ := exists_degreeLE_of_mem (toSeriesOver_mem g)
  rw [toSeriesOver_eq_sum F f, hallInner_sum_smul_left_of_degreeLE _ hN]
  simp only [hallInner_toSeriesOver_pMon_left, hallForm, diagForm, mul_assoc]

/-- Each power-sum norm `z_ρ` is a positive integer, hence nonzero in `F`. -/
private theorem zee_cast_ne_zero (ρ : PowType) : (ρ.zee : F) ≠ 0 := by
  rw [← PowType.zee_partitionEquiv]
  exact Nat.cast_ne_zero.mpr (zee_pos _).ne'

/-- Equality of the series gives equality of all power-sum coefficients because
the integer `z_ρ` is nonzero in characteristic zero. -/
private theorem evalPowerSums_injective : Function.Injective (evalPowerSums F) := by
  intro f g h
  have he : toSeriesOver F f = toSeriesOver F g := congrArg Subtype.val h
  apply MvPolynomial.ext
  intro (ρ : PowType)
  apply mul_right_cancel₀ (zee_cast_ne_zero F ρ)
  rw [← hallInner_toSeriesOver_pMon_left, ← hallInner_toSeriesOver_pMon_left, he]

/-- The complete functions agree by Newton's identity (Stanley, §7.7, pp. 300–301).
The induction divides by the positive degree in the field `F`. -/
theorem toSeriesOver_hFun (n : ℕ) : toSeriesOver F (hFun n) = hsymmFun F n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [hFun, map_one, hsymmFun_zero]
    | succ n =>
      rw [hFun, map_smul, map_sum]
      have hn : ((n + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      apply (inv_smul_eq_iff₀ hn).2
      rw [Nat.cast_smul_eq_nsmul, nsmul_hsymmFun_eq_sum_psumFun_mul, Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ih _ (by omega), show n + 1 - (i.val + 1) = n - i.val by omega]
      exact congrArg (· * hsymmFun F (n - i.val)) (toSeriesOver_X F (Nat.succPNat i))

/-- Stanley, Corollary 7.6.2, p. 297, gives a presentation by complete functions.
Its generators are images of our `hFun`, so evaluation at the power sums is onto. -/
private theorem evalPowerSums_surjective : Function.Surjective (evalPowerSums F) := by
  obtain ⟨e, he⟩ := exists_algEquiv_hsymmFun F
  let H : SymFun F →ₐ[F] SymFun F := aeval fun k : ℕ+ => hFun k
  have h : (evalPowerSums F).comp H = e.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro k
    rw [AlgHom.comp_apply, show H (X k) = hFun k from aeval_X _ _]
    apply Subtype.ext
    exact (toSeriesOver_hFun F k).trans (he k).symm
  intro f
  obtain ⟨g, rfl⟩ := e.surjective f
  exact ⟨H g, DFunLike.congr_fun h g⟩

/-- The power-sum presentation of the ring of symmetric functions over any
characteristic-zero field. This extends Stanley, Corollary 7.7.2, p. 298,
from ℚ to the coefficient fields of both Jack and Macdonald functions. -/
def seriesEquiv : SymFun F ≃ₐ[F] symmetricFunctions F :=
  AlgEquiv.ofBijective (evalPowerSums F)
    ⟨evalPowerSums_injective F, evalPowerSums_surjective F⟩

/-- The series underlying the image of `f` is its power-sum evaluation. -/
theorem seriesEquiv_apply (f : SymFun F) :
    (seriesEquiv F f : MvPowerSeries ℕ F) = toSeriesOver F f := rfl

/-- The equivalence sends our generator `p k` to Axiom Math's power sum of degree `k`. -/
theorem seriesEquiv_p (k : ℕ+) :
    (seriesEquiv F (p k) : MvPowerSeries ℕ F) = psumFun F k := toSeriesOver_X F k

/-- The characteristic-zero equivalence specializes to the rational equivalence
used in `SchurComparison`. -/
theorem seriesEquiv_rat : seriesEquiv ℚ = powerSumEquiv := by
  apply AlgEquiv.ext
  intro f
  apply Subtype.ext
  rw [seriesEquiv_apply, toSeriesOver_rat]
  rfl

/-- The image of the Jacobi–Trudi determinant is the tableau Schur function.
Apply Stanley, Theorem 7.16.1, (7.68), p. 342, with empty inner shape. -/
theorem seriesEquiv_schur (lam : YoungDiagram) :
    (seriesEquiv F (schur lam) : MvPowerSeries ℕ F) = schurFun F lam := by
  rw [seriesEquiv_apply, ← skewSchurFun_bot, skewSchurFun_eq_det_hsymmInt F lam ⊥
    (show lam.colLen 0 ≤ lam.length from le_rfl) bot_le, schur, AlgHom.map_det]
  congr 1
  ext i j : 1
  simp [hInt, hsymmInt, apply_ite (toSeriesOver F), toSeriesOver_hFun, SchurFacts.rowLen_bot]

/-- Power-sum monomials map to the products indexed by the corresponding
partitions, including the empty partition in degree zero. -/
theorem seriesEquiv_pMon (ρ : PowType) :
    (seriesEquiv F (pMon ρ) : MvPowerSeries ℕ F) =
      psumPartFun F (PowType.partitionEquiv ρ).2 := by
  have h := toSeriesOver_map (algebraMap ℚ F) (pMon ρ)
  rw [toSeriesOver_rat, toSeries_pMon] at h
  rw [seriesEquiv_apply, show (pMon ρ : SymFun F) =
      MvPolynomial.map (algebraMap ℚ F) (pMon ρ) by simp [pMon], h]
  ext d
  rw [MvPowerSeries.coeff_map, coeff_psumPartFun, coeff_psumPartFun, map_natCast]

/-- The algebra equivalence is an isometry for the ordinary Hall form. -/
theorem hallInner_seriesEquiv (f g : SymFun F) :
    hallInner F (seriesEquiv F f) (seriesEquiv F g) = hallForm f g :=
  hallInner_toSeriesOver F f g

/-- The coefficient of `p_ρ` in the inverse image of a symmetric series `f`
is the Hall product of `p_ρ` with `f`, divided by `z_ρ`. -/
theorem coeff_seriesEquiv_symm (ρ : PowType) (f : symmetricFunctions F) :
    coeff ρ ((seriesEquiv F).symm f) =
      hallInner F (psumPartFun F (PowType.partitionEquiv ρ).2) f / (ρ.zee : F) := by
  obtain ⟨g, rfl⟩ := (seriesEquiv F).surjective f
  rw [AlgEquiv.symm_apply_apply, ← seriesEquiv_pMon, seriesEquiv_apply, seriesEquiv_apply,
    hallInner_toSeriesOver_pMon_left, mul_div_cancel_right₀ _ (zee_cast_ne_zero F ρ)]

end SymFun
