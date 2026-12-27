import StanleyConj.WGAFlatCotangent

/-!
# Differentiating polynomial matrices in a moving basis

For the hook chart of Codex, `bdd_hook_germ.md` at `52e4bc7`, §2, we use
the directional derivative of `WGA.tanAt`. Subtracting the infinitesimal
change of basis from an entrywise derivative preserves the product rule.
This allows the relations to be differentiated directly in the monomial
chart, even though the original free basis moves.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open UnionCorr.WGA
open MvPolynomial (X eval)
variable {σ ι : Type} [Fintype ι] [DecidableEq ι]

/-- A square matrix over the affine parameter ring. -/
abbrev Family (σ ι : Type) := Matrix ι ι (MvPolynomial σ ℂ)

/-- Entrywise evaluation at the parameter origin. -/
def atZero : Family σ ι →+* Matrix ι ι ℂ := (eval (0 : σ → ℂ)).mapMatrix

/-- An entry of the constant matrix is the value at zero of that entry. -/
theorem atZero_apply (A : Family σ ι) (i j : ι) : atZero A i j = eval 0 (A i j) := rfl

/-- Evaluating a polynomial scalar multiple at zero. -/
theorem atZero_smul (c : MvPolynomial σ ℂ) (A : Family σ ι) :
    atZero (c • A) = eval 0 c • atZero A := by
  ext i j
  simp only [atZero_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

variable [Fintype σ]

/-- Directional derivative at the origin of a polynomial matrix. -/
def velocity (A : Family σ ι) : (σ → ℂ) →ₗ[ℂ] Matrix ι ι ℂ where
  toFun v := Matrix.of fun i j => derivAt 0 (A i j) v
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

/-- Entrywise product rule in matrix order. -/
theorem velocity_mul (v : σ → ℂ) (A B : Family σ ι) :
    velocity (A * B) v = velocity A v * atZero B + atZero A * velocity B v := by
  ext i j
  simp only [velocity, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.mul_apply,
    map_sum, LinearMap.sum_apply, derivAt_mul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, Matrix.add_apply, atZero_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

variable (v : σ → ℂ) (S : Matrix ι ι ℂ)

/-- Derivative in coordinates corrected by the infinitesimal conjugation
`A ↦ A - ε[A(0),S]`, with the sign convention of `WGA.Tangent.exists_tan_of_dAll`. -/
def variation : Family σ ι →+ Matrix ι ι ℂ where
  toFun A := velocity A v - (atZero A * S - S * atZero A)
  map_zero' := by
    ext; simp [velocity]
  map_add' A B := by
    have he : velocity (A+B) v = velocity A v + velocity B v := by
      ext i j
      simp [velocity]
    rw [he, map_add, add_mul, mul_add]
    abel

/-- The moving-coordinate derivative differs by the inner derivation at zero. -/
theorem variation_apply (A : Family σ ι) :
    variation v S A = velocity A v - (atZero A * S - S * atZero A) := rfl

/-- A moving-coordinate derivative obeys the product rule. -/
theorem variation_mul (A B : Family σ ι) :
    variation v S (A * B) = variation v S A * atZero B + atZero A * variation v S B := by
  rw [variation_apply, velocity_mul, map_mul, variation_apply, variation_apply]
  noncomm_ring

/-- The identity has zero variation in every frame. -/
theorem variation_one : variation v S 1 = 0 := by
  rw [variation_apply, map_one, one_mul, mul_one, sub_self, sub_zero]
  ext i j
  simp only [velocity, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.one_apply,
    Matrix.zero_apply]
  split <;> simp [derivAt_apply]

/-- Powers of a stationary matrix are stationary in the same frame. -/
theorem variation_pow {A : Family σ ι} (h : variation v S A = 0) (n : ℕ) :
    variation v S (A^n) = 0 := by
  induction n with
  | zero => rw [pow_zero, variation_one]
  | succ n ih => rw [pow_succ, variation_mul, ih, h, zero_mul, mul_zero, add_zero]

/-- For a parameter times a polynomial matrix only the derivative of the
parameter contributes at the origin. -/
theorem variation_X_smul (j : σ) (A : Family σ ι) :
    variation v S ((X j : MvPolynomial σ ℂ) • A) = v j • atZero A := by
  classical
  have hx : derivAt (0 : σ → ℂ) (X j) v = v j := by
    simpa [derivAt_apply] using derivAt_X_sub_C 0 j v
  rw [variation_apply, atZero_smul, MvPolynomial.eval_X, Pi.zero_apply,
    zero_smul, zero_mul, mul_zero, sub_self, sub_zero]
  ext i k
  simp only [velocity, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, derivAt_mul, LinearMap.add_apply,
    LinearMap.smul_apply, MvPolynomial.eval_X, Pi.zero_apply, hx, zero_mul, add_zero,
    atZero_apply, mul_comm]

end SymFun.HookRibbon.Nodal
