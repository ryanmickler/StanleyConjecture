import StanleyConj.DolegaEuler
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Bigraded multiplicities and the polynomial identity

This file works with one Schur label at a time and with formal power series with integer
coefficients. `Dolega.RelativeResolution` records a resolution as in (4)–(5) of
`notes/macdonald_cumulants/schur_positivity.md`: the endpoint multiplicities, spaces of the
resulting dimensions in each degree, a differential, exactness below the last degree and a finitely
supported last cokernel. From it the file proves the identity of §6. The weighted sum of the
endpoint numerators is (q − 1)^(r−1) times a polynomial whose coefficients are the dimensions of the
last cokernel. Compare (7.3), p. 11, of *Schur positivity of LLT and Macdonald cumulants*, Hexagon
2612.09825v1, contributed by A. Hu, https://hexagonmath.org/pdf/2612.09825v1#page=11.
-/

namespace Dolega
noncomputable section
open Classical Finset Module

/-- Exponents of the horizontal character q and the vertical character t,
in positions 0 and 1 respectively. -/
abbrev Bidegree := Fin 2 →₀ ℕ

/-- The integer series of the given nonnegative multiplicities. -/
def hilbert (m : Bidegree → ℕ) : MvPowerSeries (Fin 2) ℤ := fun b => (m b : ℤ)

/-- A finite multiplicity function gives a polynomial over the naturals
whose coefficients agree with it in every bidegree. -/
theorem exists_polynomial (m : Bidegree → ℕ) (h : (Function.support m).Finite) :
    ∃ p : MvPolynomial (Fin 2) ℕ, ∀ b, MvPolynomial.coeff b p = m b := by
  refine ⟨∑ b ∈ h.toFinset, MvPolynomial.monomial b (m b), fun b => ?_⟩
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, sum_ite_eq', Set.Finite.mem_toFinset,
    Function.mem_support]
  split <;> simp_all

/-- The numerator of an endpoint series for d independent horizontal
shifts. This is the coefficientwise form of (4), with no convergence
assumption on the series. -/
def HasNumerator (d : ℕ) (m : Bidegree → ℕ) (f : MvPolynomial (Fin 2) ℤ) : Prop :=
  (1 - MvPowerSeries.X (0 : Fin 2)) ^ d * hilbert m = (f : MvPowerSeries (Fin 2) ℤ)

variable {ι : Type} [Fintype ι]

/-- Data for the multiplicity of one Schur label in (4)–(5). The model C
need only have the indicated dimensions. The differential is supplied
on graded pieces and its kernel is prescribed only below the final degree.
The finiteness requirement concerns just the last cokernel. -/
structure RelativeResolution (f : Setoid ι → MvPolynomial (Fin 2) ℤ) where
  /-- Multiplicity in each endpoint algebra and bidegree. -/
  m : Setoid ι → Bidegree → ℕ
  /-- The endpoint identity for a free family with the prescribed origin fibre. -/
  numerator : ∀ π, HasNumerator (Fintype.card ι - 1) (m π) (f π)
  /-- Multiplicity spaces, indexed by cohomological degree and bidegree. -/
  C : ℕ → Bidegree → Type
  [add : ∀ k b, AddCommGroup (C k b)]
  [module : ∀ k b, Module ℂ (C k b)]
  [finite : ∀ k b, FiniteDimensional ℂ (C k b)]
  /-- A copy of each endpoint for every chain ending there. -/
  dim : ∀ k, k < Fintype.card ι → ∀ b,
    finrank ℂ (C k b) = ∑ π, Fintype.card (Chain π k) * m π b
  /-- The differential preserves both gradings. -/
  δ : ∀ b k, C k b →ₗ[ℂ] C (k + 1) b
  /-- No cohomology before degree r − 1. -/
  exact : ∀ b, ExactBelow (δ b) (Fintype.card ι - 1)
  /-- The top cokernel vanishes outside finitely many bidegrees. -/
  support : (Function.support fun b =>
    finrank ℂ (C (Fintype.card ι - 1) b ⧸ boundaries (δ b) (Fintype.card ι - 1))).Finite

namespace RelativeResolution
attribute [instance] add module finite
variable {f : Setoid ι → MvPolynomial (Fin 2) ℤ} (R : RelativeResolution f)

/-- The multiplicity in the last cokernel, including degree zero in order one. -/
def top (b : Bidegree) : ℕ :=
  finrank ℂ (R.C (Fintype.card ι - 1) b ⧸ boundaries (R.δ b) (Fintype.card ι - 1))

variable [Nonempty ι]

/-- The alternating sum of the endpoint series is the signed series of
the last cokernel. This equality holds coefficient by coefficient. -/
theorem euler_series :
    ∑ π, weight (blocks π) • hilbert (R.m π) =
      ((-1 : ℤ) ^ (Fintype.card ι - 1)) • hilbert R.top := by
  apply MvPowerSeries.ext
  intro b
  rw [map_sum]
  simp only [map_zsmul]
  simp only [zsmul_eq_mul, Int.cast_id]
  exact weighted_sum_eq_top (R.δ b) (fun π => R.m π b) (fun k hk => R.dim k hk b) (R.exact b)

/-- The numerator of the cumulant is exactly divisible by the required
power of q − 1 over the integers. The quotient polynomial has natural
coefficients given by the top multiplicities. -/
theorem numerator_identity {p : MvPolynomial (Fin 2) ℕ}
    (hp : ∀ b, MvPolynomial.coeff b p = R.top b) :
    ∑ π, weight (blocks π) • f π =
      (MvPolynomial.X (0 : Fin 2) - 1) ^ (Fintype.card ι - 1) *
        MvPolynomial.map (Nat.castRingHom ℤ) p := by
  let j : MvPolynomial (Fin 2) ℤ →+* MvPowerSeries (Fin 2) ℤ :=
    MvPolynomial.coeToMvPowerSeries.ringHom
  have htop : j (MvPolynomial.map (Nat.castRingHom ℤ) p) = hilbert R.top := by
    apply MvPowerSeries.ext
    intro b
    dsimp only [j, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_coe]
    rw [MvPolynomial.coeff_map, hp]
    rfl
  have hX : j (MvPolynomial.X 0) = MvPowerSeries.X 0 := MvPolynomial.coe_X _
  have hj (π) : j (f π) =
      (1 - MvPowerSeries.X 0) ^ (Fintype.card ι - 1) * hilbert (R.m π) :=
    (R.numerator π).symm
  apply (show Function.Injective j from MvPolynomial.coe_injective _ _)
  rw [map_sum, map_mul, map_pow, map_sub, hX, map_one, htop]
  simp_rw [map_zsmul, hj, ← mul_smul_comm, ← mul_sum, R.euler_series]
  rw [← neg_sub (1 : MvPowerSeries (Fin 2) ℤ),
    neg_pow (1 - MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ), zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  ring

/-- The polynomial quotient exists with exactly the given last-cokernel
multiplicities. This uses finite support only at the final step. -/
theorem exists_quotient (R : RelativeResolution f) :
    ∃ p : MvPolynomial (Fin 2) ℕ, (∀ b, MvPolynomial.coeff b p = R.top b) ∧
      ∑ π, weight (blocks π) • f π =
        (MvPolynomial.X (0 : Fin 2) - 1) ^ (Fintype.card ι - 1) *
          MvPolynomial.map (Nat.castRingHom ℤ) p := by
  obtain ⟨p, hp⟩ := exists_polynomial R.top R.support
  exact ⟨p, hp, R.numerator_identity hp⟩

end RelativeResolution
end
end Dolega
