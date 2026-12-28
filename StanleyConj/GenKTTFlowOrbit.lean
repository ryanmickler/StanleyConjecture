import StanleyConj.GenKTTOrbitForm
import StanleyConj.SmoothHornDerivation
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Taylor expansion along the collision orbit

Section 2 of `notes/geometric_ktt/horn_separation.md`, the path (2). Suppose that a polynomial field
agrees with the velocity at every point of the collision path. Restriction to the path then turns
differentiation along the field into differentiation of polynomials in the path parameter. The value
of a polynomial at one parameter is therefore a finite Taylor sum of the values at another parameter
of its iterated derivatives along the field.

This is an identity of polynomials. It uses no analytic flow, and the iterated derivatives need not
vanish in the polynomial ring of the chart. `GenKTTJetDescend` compares this Taylor sum with the
exponential of the field on finite jets.
-/

noncomputable section
namespace UnionCorr.KTT

open MvPolynomial StanleySmooth.Horn

variable {T : Triple}

/-- Restriction of ambient polynomials to the collision curve, with the
path parameter as the single polynomial variable. -/
private def collisionPull (z : T.V → ℂ) :
    MvPolynomial T.V ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval fun i => Polynomial.X ^ (T.vertical i).toNat * Polynomial.C (z i)

/-- Evaluation after restriction is evaluation at the corresponding
point of the collision curve, including at parameter zero. -/
private theorem eval_collisionPull (z : T.V → ℂ) (f : MvPolynomial T.V ℂ) (s : ℂ) :
    (collisionPull z f).eval s = eval (T.collision z s) f := by
  have he : (Polynomial.evalRingHom s).comp (collisionPull z).toRingHom =
      eval (T.collision z s) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [collisionPull]
    · intro i
      simp [collisionPull, Triple.collision, mul_comm]
  exact RingHom.congr_fun he f

/-- If the field agrees with the velocity on the whole path, restriction to the path takes
differentiation along the field to differentiation in the parameter. We check this on coordinates
and extend it to all polynomials by the product rule. -/
private theorem derivative_collisionPull (H : T.V → MvPolynomial T.V ℂ) (z : T.V → ℂ)
    (hvel : ∀ s : ℂ, eval (T.collision z s) ∘ H = velocityAt z s)
    (f : MvPolynomial T.V ℂ) :
    (collisionPull z f).derivative = collisionPull z (Flow.along H f) := by
  have hx (i : T.V) : (collisionPull z (X i)).derivative = collisionPull z (H i) := by
    apply Polynomial.funext
    intro s
    rw [eval_collisionPull, show eval (T.collision z s) (H i) = velocityAt z s i
      from congrFun (hvel s) i]
    simp [collisionPull, Polynomial.derivative_mul, Polynomial.derivative_X_pow, velocityAt,
      mul_comm]
  induction f using MvPolynomial.induction_on with
  | C c => simp [collisionPull, Flow.along_C]
  | add f g hf hg => rw [map_add, Polynomial.derivative_add, hf, hg, Flow.along_add, map_add]
  | mul_X f i hf =>
    rw [map_mul, Polynomial.derivative_mul, hf, hx, Flow.along_mul, Flow.along_X,
      map_add, map_mul, map_mul]

/-- **Taylor formula on the path.** Suppose that `H` agrees with the velocity at every point of the
collision path. The value of `f` at parameter `a + t` is the sum over `i` of `t ^ i / i!` times the
value at parameter `a` of the `i`-th iterated derivative of `f` along `H`. The sum is finite: there
is a cutoff `N`, independent of `t`, such that for every `n ≥ N` the sum over `i < n` gives the
exact value. -/
theorem eval_collision_add_eq_sum_along (H : T.V → MvPolynomial T.V ℂ) (z : T.V → ℂ)
    (hvel : ∀ s : ℂ, eval (T.collision z s) ∘ H = velocityAt z s)
    (f : MvPolynomial T.V ℂ) (a : ℂ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℂ, eval (T.collision z (a + t)) f =
      ∑ i ∈ Finset.range n, t ^ i / (i.factorial : ℂ) *
        eval (T.collision z a) ((Flow.along H)^[i] f) := by
  have hi (i : ℕ) : Polynomial.derivative^[i] (collisionPull z f) =
      collisionPull z ((Flow.along H)^[i] f) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        derivative_collisionPull H z hvel]
  refine ⟨(collisionPull z f).natDegree + 1, fun n hn t => ?_⟩
  have hdeg : (Polynomial.taylor a (collisionPull z f)).natDegree < n := by
    rw [Polynomial.natDegree_taylor]
    exact hn
  rw [← eval_collisionPull, add_comm a t, ← Polynomial.taylor_eval,
    Polynomial.eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.taylor_coeff, ← eval_collisionPull, ← hi,
    ← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply, Polynomial.eval_smul,
    nsmul_eq_mul]
  have hfac : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  rw [← mul_assoc, div_mul_cancel₀ _ hfac, mul_comm]

end UnionCorr.KTT
