import StanleyConj.ShiftedJack
import StanleyConj.JackIntegrality

/-!
# The integer Laurent ring for shifted Jack coefficients

A rational function lies in this subring if multiplication by some nonnegative
power of the Jack parameter gives an integer polynomial. Both proofs use the
ordinary Jack power-sum lattice. No interpolation or character product formula
is needed for the ring lemmas.
-/

open SymFun MvPolynomial

noncomputable section

namespace ShiftedJack

local notation "K" => RatFunc ℚ
local notation "α" => jackAlpha

/-- The image of `ℤ[X]` in the rational function field at `X = α`. -/
abbrev integerPolys : Subring K := (Polynomial.aeval (R := ℤ) α).toRingHom.range

/-- The parameter is an integer polynomial. -/
theorem alpha_mem : α ∈ integerPolys := ⟨Polynomial.X, Polynomial.aeval_X _⟩

/-- Integer Laurent polynomials, characterized by clearing a power of `α`. -/
def laurent : Subring K where
  carrier := {x | ∃ k : ℕ, α ^ k * x ∈ integerPolys}
  one_mem' := ⟨0, by simp⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨m, hm⟩
    exact ⟨m, by rw [mul_neg]; exact integerPolys.neg_mem hm⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [pow_add, mul_add, mul_assoc _ _ y, mul_comm (α ^ m) (α ^ n), mul_assoc]
    exact integerPolys.add_mem (integerPolys.mul_mem (integerPolys.pow_mem alpha_mem n) hm)
      (integerPolys.mul_mem (integerPolys.pow_mem alpha_mem m) hn)
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by rw [pow_add, mul_mul_mul_comm]; exact integerPolys.mul_mem hm hn⟩

/-- Membership gives an explicit integer polynomial numerator over a power of `α`. -/
theorem mem_laurent_iff {x : K} :
    x ∈ laurent ↔ ∃ (k : ℕ) (f : Polynomial ℤ), Polynomial.aeval α f = α ^ k * x := Iff.rfl

/-- An integer polynomial is Laurent with denominator one. -/
theorem integerPolys_le_laurent : integerPolys ≤ laurent :=
  fun _ h => ⟨0, by rwa [pow_zero, one_mul]⟩

/-- The Laurent ring contains the inverse parameter, used at the interpolation nodes. -/
theorem inv_alpha_mem : α⁻¹ ∈ laurent :=
  ⟨1, by rw [pow_one, mul_inv_cancel₀ (show α ≠ 0 from RatFunc.X_ne_zero)]; exact one_mem _⟩

/-- Both proofs use the integral power-sum coefficients of ordinary Jack functions. -/
theorem jack_coeff_mem {P : YoungDiagram → SymFun K} (hP : IsJackP α P)
    (lam : YoungDiagram) (ρ : PowType) : coeff ρ (jackJ α P lam) ∈ integerPolys :=
  jackJ_powerSumCoeff_integral hP lam ρ

end ShiftedJack
