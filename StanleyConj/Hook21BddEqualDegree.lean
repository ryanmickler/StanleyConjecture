import StanleyConj.Hook21BddEdges
import StanleyConj.Hook21BddConstantTerm
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Summation over equal degrees on the two sides of the path

We prove the partial fraction and equal-degree identities of our
`notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), §3, “A coefficientwise comparison”. The variable of the power series records the common sum of
`1-pᵢ` on each side of the path. The original constant term in `z`
requires the two degrees to agree. Equality of power series lets us
keep all sums finite at a fixed degree.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Degree

open Finset

variable {K : Type*} [Field K] {n : ℕ}

/-- Use the extra node `s` and the reciprocal column nodes in the
interpolation formula of `StanleyConj.KernelSymmetry`. -/
private def node (x : Fin n → K) (s : K) : Option (Fin n) → K
  | none => s
  | some i => (x i)⁻¹

/-- At a column pole the Lagrange summand is a multiple of the kernel
coefficient, with exactly one simple denominator involving `s`. -/
private theorem at_column {x : Fin n → K} (hx : ∀ i, x i ≠ 0)
    (β s : K) (i : Fin n) :
    (∏ j, (node x s (some i) - β / x j)) /
      ∏ j ∈ univ.erase (some i), (node x s (some i) - node x s j) =
      (1 - β) * kernelCoeff β x i / (1 - x i * s) := by
  rw [prod_univ_erase_eq_prod_ite, Fintype.prod_option]
  simp only [node, reduceCtorEq, ↓reduceIte, Option.some.injEq]
  rw [← prod_univ_erase_eq_prod_ite (fun j => (x i)⁻¹ - (x j)⁻¹) i,
    ← mul_prod_erase univ (fun j => (x i)⁻¹ - β / x j) (mem_univ i),
    mul_div_mul_comm, ← prod_div_distrib, kernelCoeff]
  rw [mul_div_right_comm]
  congr 1
  · have hi := hx i
    have ha : (x i)⁻¹ - β / x i = (1 - β) / x i := by field_simp
    have hb : (x i)⁻¹ - s = (1 - x i * s) / x i := by field_simp
    rw [ha, hb, div_div_div_cancel_right₀ hi]
  · apply prod_congr rfl
    intro j _
    have hi := hx i
    have hj := hx j
    have h₁ : (x i)⁻¹ - β / x j = (β * x i - x j) / (-(x i * x j)) := by
      field_simp
      ring
    have h₂ : (x i)⁻¹ - (x j)⁻¹ = (x i - x j) / (-(x i * x j)) := by
      field_simp
      ring
    rw [h₁, h₂, div_div_div_cancel_right₀ (neg_ne_zero.mpr (mul_ne_zero hi hj))]

/-- Partial fractions of `R_x(s)` at distinct nonzero nodes. This is
a field identity away from the poles. -/
theorem partial_fractions {x : Fin n → K} (hi : Function.Injective x)
    (hx : ∀ i, x i ≠ 0) (β s : K) (hs : ∀ i, s ≠ (x i)⁻¹) :
    (∏ i, (β - x i * s) / (1 - x i * s)) =
      1 + (β - 1) * ∑ i, kernelCoeff β x i / (1 - x i * s) := by
  have hinj : Function.Injective (node x s) := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact (hs j h).elim
    · exact (hs i h.symm).elim
    · simp only [node, inv_inj] at h
      rw [hi h]
  have he := Lagrange.sum_prod_sub_div_prod_sub_eq_one hinj.injOn univ (fun i => β / x i)
    (by rw [card_univ, card_univ, Fintype.card_option])
  rw [Fintype.sum_option] at he
  simp only [at_column hx, mul_div_assoc, ← mul_sum] at he
  have hn : (∏ j, (node x s none - β / x j)) /
      ∏ j ∈ univ.erase none, (node x s none - node x s j) =
      ∏ i, (β - x i * s) / (1 - x i * s) := by
    rw [prod_univ_erase_eq_prod_ite, Fintype.prod_option]
    simp only [node, reduceCtorEq, ↓reduceIte, one_mul]
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro i _
    have hxi := hx i
    have h₁ : s - β / x i = (β - x i * s) / (-x i) := by field_simp; ring
    have h₂ : s - (x i)⁻¹ = (1 - x i * s) / (-x i) := by field_simp; ring
    rw [h₁, h₂, div_div_div_cancel_right₀ (neg_ne_zero.mpr hxi)]
  rw [hn] at he
  linear_combination he

open PowerSeries

/-- The power series with coefficients `1,x,x²,…`. -/
def geometric (x : K) : PowerSeries K := rescale x (mk 1)

/-- The geometric series at node `x` inverts the linear factor with constant one. -/
theorem geometric_mul (x : K) : geometric x * (1 - C x * X) = 1 := by
  simpa only [geometric, map_mul, map_sub, map_one, rescale_X] using
    congrArg (rescale x) (mk_one_mul_one_sub_eq_one (S := K))

/-- A single factor of `R_x`, written using its geometric expansion. -/
def factor (β x : K) : PowerSeries K := 1 + C (β - 1) * geometric x

/-- At degree `d=1-p` the factor gives minus the vertex coefficient times
`x^d`. The signs of all vertices cancel since the path has even length. -/
theorem factor_coeff (β x : K) (d : ℕ) :
    coeff d (factor β x) = -Path.weightedVertex β (1 - d) * x ^ d := by
  simp only [factor, map_add, coeff_one, coeff_C_mul, geometric, coeff_rescale, coeff_mk,
    Pi.one_apply, Path.weightedVertex_eq]
  cases d <;> simp

/-- Product of the vertex series on one side of the path. -/
def side (β : K) (x : Fin n → K) : PowerSeries K := ∏ i, factor β (x i)

/-- The constant term is the product of all `n` copies of `β`. -/
theorem side_zero (β : K) (x : Fin n → K) : coeff 0 (side β x) = β ^ n := by
  have h0 (u : K) : constantCoeff (factor β u) = β := by
    rw [← coeff_zero_eq_constantCoeff_apply, factor_coeff]
    simp [Path.weightedVertex_eq]
  rw [coeff_zero_eq_constantCoeff_apply, side, map_prod]
  simp [h0]

/-- The partial fractions also give an equality of power series. Apply the
field identity in the fraction field of the power series ring and then
use injectivity to return to ordinary series. -/
theorem side_partial {x : Fin n → K} (hi : Function.Injective x)
    (hx : ∀ i, x i ≠ 0) (β : K) :
    side β x = 1 + C (β - 1) * ∑ i, C (kernelCoeff β x i) * geometric (x i) := by
  let F := FractionRing (PowerSeries K)
  let ι : PowerSeries K →+* F := algebraMap _ _
  let a : K →+* F := ι.comp C
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have ha : Function.Injective a := a.injective
  have hg (u : K) : ι (geometric u) * (1 - a u * ι X) = 1 := by
    simpa only [map_mul, map_sub, map_one, a, RingHom.comp_apply] using
      congrArg ι (geometric_mul u)
  have hd (u : K) : 1 - a u * ι X ≠ 0 := right_ne_zero_of_mul_eq_one (hg u)
  have he (u : K) : ι (geometric u) = 1 / (1 - a u * ι X) := (eq_div_iff (hd u)).mpr (hg u)
  have hx' (i) : a (x i) ≠ 0 := by
    intro h
    exact hx i (ha (h.trans (map_zero a).symm))
  have hs (i) : ι X ≠ (a (x i))⁻¹ := by
    intro h
    apply hd (x i)
    rw [h, mul_inv_cancel₀ (hx' i), sub_self]
  have hp := partial_fractions (ha.comp hi) hx' (a β) (ι X) hs
  have hk (i) : ι (C (kernelCoeff β x i)) = kernelCoeff (a β) (a ∘ x) i := by
    change a _ = _
    simp only [kernelCoeff, map_prod, map_div₀, map_sub, map_mul, Function.comp_apply]
  have hf (u : K) : ι (factor β u) = (a β - a u * ι X) / (1 - a u * ι X) := by
    rw [factor, map_add, map_one, map_mul, he]
    change 1 + a (β - 1) * _ = _
    rw [map_sub, map_one, eq_div_iff (hd u)]
    rw [add_mul, mul_assoc, one_div, inv_mul_cancel₀ (hd u)]
    ring
  apply hι
  rw [side, map_prod, map_add, map_one, map_mul, map_sum, map_sub, map_one, map_sub, map_one]
  simp only [hf, map_mul, hk, he, ← div_eq_mul_one_div]
  exact hp

/-- The series selecting equal degrees on the two sides of the path.
Each coefficient uses a finite number of vertex demands. -/
def matched (β : K) (x y : Fin n → K) : PowerSeries K :=
  mk fun d => coeff d (side β x) * coeff d (side β y)

/-- Mark the common degree by the series variable. Matching coefficients
of the two sides becomes a finite sum of rescaled row series. -/
theorem matched_eq {y : Fin n → K} (hi : Function.Injective y)
    (hy : ∀ i, y i ≠ 0) (β : K) (x : Fin n → K) :
    matched β x y = C (β ^ n) + C (β - 1) *
      ∑ i, C (kernelCoeff β y i) * rescale (y i) (side β x) := by
  ext d
  simp only [matched, coeff_mk, side_partial hi hy, map_add, coeff_C, coeff_one, coeff_C_mul,
    map_sum, geometric, coeff_rescale, Pi.one_apply, mul_one, mul_add, mul_sum]
  congr 1
  · split
    · subst d
      rw [side_zero, mul_one]
    · rw [mul_zero]
  · apply sum_congr rfl
    intro i _
    ring

end UnionCorr.Zeta.HookFan.Degree
