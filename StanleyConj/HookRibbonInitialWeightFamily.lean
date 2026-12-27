import StanleyConj.HookRibbonInitialLeastWeight
import Mathlib.Data.Finsupp.Option

/-!
# Specializing polynomial relations in a punctured weight family

Codex, *The components of the circular degeneration for hooks*,
`bdd_circular_loops.md` §3 (3) at 52e4bc7, and *Exact prefix and
circular counts*, `prefix_count.md` §5 at 6ea539c (unpublished). Use the
inverse parameter for extracting grades. Clearing the powers at the
parameter coordinate gives an ordinary polynomial identity, even when
different terms use different denominators.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset MvPolynomial

variable {E : Type} {Y : Set (E → ℂ)} {w : E → ℕ}

/-- Over a nonzero parameter t, scaling the variables by their
respective powers of t gives a point of Y. -/
def puncturedFamily (w : E → ℕ) (Y : Set (E → ℂ)) : Set (Option E → ℂ) :=
  {x | x none ≠ 0 ∧ (fun c => x none ^ w c * x (some c)) ∈ Y}

/-- The polynomial map setting the parameter to zero. -/
def atParameterZero (E : Type) : MvPolynomial (Option E) ℂ →ₐ[ℂ] MvPolynomial E ℂ :=
  aeval fun c => c.elim 0 X

/-- The point over zero with coordinates x. -/
def overZero (x : E → ℂ) (c : Option E) : ℂ := c.elim 0 x

/-- Evaluating after specialization agrees with evaluation at the
point over zero. -/
theorem eval_atParameterZero (x : E → ℂ) (f : MvPolynomial (Option E) ℂ) :
    aeval x (atParameterZero E f) = aeval (overZero x) f := by
  have h : (aeval x).comp (atParameterZero E) = aeval (overZero x) := by
    ext i
    cases i <;> simp [atParameterZero,overZero]
  exact DFunLike.congr_fun h f

/-- Substitute the inverse parameter and positive powers of z on
the other coordinates. -/
def inversePoint (w : E → ℕ) (x : E → ℂ) (z : ℂ) (i : Option E) : ℂ :=
  i.elim z⁻¹ (fun c => z ^ w c * x c)

/-- The inverse-parameter points run through the punctured family. -/
theorem inversePoint_mem (w : E → ℕ) {x : E → ℂ} (hx : x ∈ Y) {z : ℂ} (hz : z ≠ 0) :
    inversePoint w x z ∈ puncturedFamily w Y := by
  refine ⟨inv_ne_zero hz,?_⟩
  convert hx using 1
  funext c
  simp [inversePoint,hz]

variable [Fintype E]

/-- After clearing N parameter powers the exponent is N minus the
parameter multiplicity plus the weight of the remaining variables. -/
theorem eval_inverse_monomial (w : E → ℕ) (x : E → ℂ) {z : ℂ} (hz : z ≠ 0)
    (e : Option E →₀ ℕ) (r : ℂ) {N : ℕ} (he : e none ≤ N) :
    z ^ N * eval (inversePoint w x z) (monomial e r) =
      eval x (monomial e.some r) * z ^ (N - e none + Finsupp.weight w e.some) := by
  rw [eval_monomial,eval_monomial,Finsupp.prod_pow,Finsupp.prod_pow,Fintype.prod_option]
  change z ^ N * (r * ((z⁻¹)^e none * powerValue e.some (fun c => z ^ w c * x c))) =
    r * powerValue e.some x * _
  rw [powerValue_weight,pow_add]
  have h : z^N * (z⁻¹)^e none = z^(N - e none) := by
    rw [inv_pow,← div_eq_mul_inv,div_eq_iff (pow_ne_zero _ hz),← pow_add,
      Nat.sub_add_cancel he]
  rw [← h]
  ring

/-- Evaluate the grade n component at parameter one. The indexing
uses the weight on the nonparameter variables minus the power of t. -/
def familyGrade (w : E → ℕ) (n : ℕ) (f : MvPolynomial (Option E) ℂ) :=
  ∑ e ∈ f.support with Finsupp.weight w e.some = n + e none,
    monomial e.some (coeff e f)

/-- A relation on the punctured family yields one relation on Y
for each nonnegative grade, by coefficient extraction. -/
theorem familyGrade_mem {f : MvPolynomial (Option E) ℂ}
    (hf : f ∈ vanishingIdeal ℂ (puncturedFamily w Y)) (n : ℕ) :
    familyGrade w n f ∈ vanishingIdeal ℂ Y := by
  apply mem_vanishingIdeal_iff.mpr
  intro x hx
  let N := f.support.sup fun e => e none
  have hb (e) (he : e ∈ f.support) : e none ≤ N := le_sup (f := fun e => e none) he
  let P := ∑ e ∈ f.support, Polynomial.C (eval x (monomial e.some (coeff e f))) *
    Polynomial.X ^ (N - e none + Finsupp.weight w e.some)
  have hp : P = 0 := by
    apply punctured_zero
    intro z hz
    have he := mem_vanishingIdeal_iff.mp hf _ (inversePoint_mem w hx hz)
    rw [aeval_eq_eval] at he
    conv at he => lhs; arg 2; rw [f.as_sum]
    rw [map_sum] at he
    unfold P
    rw [Polynomial.eval_finsetSum,← mul_zero (z^N),← he,mul_sum]
    apply sum_congr rfl
    intro e he'
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
      eval_inverse_monomial w x hz e _ (hb e he')]
  have h := congrArg (Polynomial.lcoeff ℂ (N+n)) hp
  simp only [P,map_sum,Polynomial.lcoeff_apply,Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at h
  rw [aeval_eq_eval,familyGrade,map_sum,sum_filter]
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro e he
  have := hb e he
  split_ifs <;> first | rfl | omega

end SymFun.HookRibbon.Circular
