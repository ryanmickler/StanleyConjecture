import StanleyConj.ShiftedJackInterpolation

/-!
# Changing the signs in the interpolation operator

Naqvi–Sahi–Sergel use negative nodes for the bar monomials. Their operator at positive
nodes is conjugated by the substitution `x ↦ -x`. We compute the signs of its matrix here.
-/

open SymFun MvPolynomial

noncomputable section

namespace ShiftedJack

local notation "K" => RatFunc ℚ
local notation "α" => jackAlpha
local notation "A" => NodePoly

variable {N : ℕ}

/-- The sign change `S` acts by `(-1)^|m|` on the monomial of exponent `m`. -/
def signChange (N : ℕ) : A N →ₗ[K] A N :=
  (basisMonomials (Fin N) K).constr K fun m =>
    (-1 : K) ^ m.degree • monomial m 1

/-- Action of the sign change on a single monomial. -/
theorem signChange_monomial (m : Fin N →₀ ℕ) (a : K) :
    signChange N (monomial m a) = (-1 : K) ^ m.degree • monomial m a := by
  have he : signChange N (monomial m 1) = (-1 : K) ^ m.degree • monomial m 1 :=
    Module.Basis.constr_basis (basisMonomials (Fin N) K) K
      (fun k => (-1 : K) ^ k.degree • monomial k 1) m
  have ha : monomial m a = a • monomial m (1 : K) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [ha, map_smul, he, smul_comm]

/-- The `k`th coefficient gains exactly the sign of the output degree. -/
theorem coeff_signChange (f : A N) (k : Fin N →₀ ℕ) :
    coeff k (signChange N f) = (-1 : K) ^ k.degree * coeff k f := by
  induction f using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [signChange_monomial, coeff_smul, smul_eq_mul, coeff_monomial]
    split
    · subst m
      rfl
    · simp
  | add f g hf hg => rw [map_add, coeff_add, hf, hg, coeff_add, mul_add]

/-- The part of the bar monomial theorem needed for the shift. The coefficients of
`Ξ(x^m)` are natural polynomials in `r`. For symmetric homogeneous inputs, the conjugate
`S Ξ S` is characterized by the prescribed top part and vanishing at positive nodes. -/
def BarMonomialTheorem : Prop :=
  ∀ N : ℕ, 0 < N → ∃ Ξ : A N →ₗ[K] A N,
    (∀ m k : Fin N →₀ ℕ, ∃ p : Polynomial ℕ,
      coeff k (Ξ (monomial m 1)) = Polynomial.aeval (α⁻¹) p) ∧
    ∀ (d : ℕ) (f g : A N), f.IsSymmetric → f.IsHomogeneous d →
      g.IsSymmetric → g.totalDegree ≤ d → homogeneousComponent d g = f →
      (∀ κ : YoungDiagram, κ.length ≤ N → κ.size < d → eval (node N κ) g = 0) →
      signChange N (Ξ (signChange N f)) = g

/-- Conjugation multiplies the coefficient from `m` to `k` by `(-1)^(|m|+|k|)`.
This is the conversion from the published bar monomials to our positive-node operator. -/
theorem hasBarOperator_of_barMonomials (h : BarMonomialTheorem) : HasBarOperator := by
  intro N hn
  obtain ⟨Ξ, hc, hu⟩ := h N hn
  refine ⟨(signChange N).comp (Ξ.comp (signChange N)), ?_, hu⟩
  intro m k
  obtain ⟨p, hp⟩ := hc m k
  refine ⟨p, ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coeff_signChange, signChange_monomial,
    map_smul, coeff_smul, smul_eq_mul, hp, pow_add]
  ring

end ShiftedJack
