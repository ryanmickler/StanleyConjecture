import StanleyConj.BddJackSpecialization
import StanleyConj.MacdonaldExists

/-!
# Mixed difference expansions

An element `x` of `ℚ(q,t)` has a **mixed difference expansion of order `d`** if

`x = Σ_{p=0}^{d} (q-1)^p (t-1)^(d-p) H_p(q,t)`

for polynomials `H_p` with nonnegative coefficients. So `x` is a nonnegative combination of
monomials times products of exactly `d` differences, each equal to `q - 1` or `t - 1`. We use
coefficients in `ℕ` for the Macdonald coefficient `G_T = ⟨J_μ J_ν, J_λ⟩_{q,t}` of a triple with a
hook input, with `d = 2|λ|` (`SymFun.HookRibbon.hook_mixedDifference_holds`). The form of this
expansion is due to GPT Astra 6.3, building on the work of this collaboration.

H. Ben Dali and M. D'Adderio, *Macdonald characters from a new formula for Macdonald
polynomials*, [arXiv:2404.03904v2](https://arxiv.org/pdf/2404.03904v2#page=18), (35)–(36),
p. 18, substitute `q = 1 + αγ` and `t = 1 + γ`. Then `q - 1 = αγ` and `t - 1 = γ`, so each term
`(q-1)^p (t-1)^(d-p) H(q,t)` becomes `γ^d α^p H(1+αγ, 1+γ)`. After division by `γ^d` it is a
polynomial in `α` and `γ` with nonnegative integer coefficients when `H ∈ ℕ[q,t]`
(`HasMixedDifferenceExpansion.bddNonneg_div`).

The expansion is a stronger condition. For example `(q-1)^2` divided by `γ` is `α^2 γ`, but
`(q-1)^2` has no expansion of order one with coefficients in `ℕ`, since setting `t = 1` would
force `H_1(q,1) = q - 1`.

## Main declarations

* `SymFun.HasMixedDifferenceExpansion`: an expansion with coefficients in a semiring `R`.
* `SymFun.HasMixedDifferenceExpansion.mul` and `SymFun.HasMixedDifferenceExpansion.prod`:
  products of expansions are expansions, and the orders add.
* `SymFun.HasMixedDifferenceExpansion.macQ_pow_mul_macT_pow_sub_one`: the binomial `q^u t^v - 1`
  has an expansion of order one.
* `SymFun.HasMixedDifferenceExpansion.bddNonneg_div`: the passage to polynomials in `α` and `γ`.
-/

noncomputable section

open MvPolynomial YoungDiagram JackLimit

namespace SymFun

/-- The element `x ∈ ℚ(q,t)` has a **mixed difference expansion of order `d`** with coefficients
in `R` if `x = Σ_{p=0}^{d} (q-1)^p (t-1)^(d-p) H_p(q,t)` for some polynomials `H_p ∈ R[q,t]`.
The index `p` is the power of `q - 1`. -/
def HasMixedDifferenceExpansion (R : Type*) [CommSemiring R] [Algebra R QQt] (d : ℕ)
    (x : QQt) : Prop :=
  ∃ H : ℕ → MvPolynomial (Fin 2) R,
    x = ∑ p ∈ Finset.range (d + 1),
      (macQ - 1) ^ p * (macT - 1) ^ (d - p) * aeval ![macQ, macT] (H p)

namespace HasMixedDifferenceExpansion

/-- Zero has the expansion with every `H_p = 0`, in every order. -/
theorem zero (R : Type*) [CommSemiring R] [Algebra R QQt] (d : ℕ) :
    HasMixedDifferenceExpansion R d 0 :=
  ⟨0, by simp⟩

end HasMixedDifferenceExpansion

/-- `1 - t` is nonzero in `ℚ(q,t)`. -/
private theorem one_sub_macT_ne_zero : 1 - macT ≠ 0 := by
  simpa using one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 0) (j := 1) (Or.inr one_ne_zero)

/-- `t - 1` is nonzero in `ℚ(q,t)`. -/
private theorem macT_sub_one_ne_zero : macT - 1 ≠ 0 := by
  rw [← neg_sub]
  exact neg_ne_zero.mpr one_sub_macT_ne_zero

/-- `q - 1 = αγ` for `α = (1-q)/(1-t)` and `γ = t - 1`. -/
private theorem macQ_sub_one_eq : macQ - 1 = bddAlpha * bddGamma := by
  unfold bddAlpha bddGamma
  rw [← neg_sub 1 macT, mul_neg, div_mul_cancel₀ _ one_sub_macT_ne_zero]
  ring

/-- A polynomial in `q` and `t` with natural coefficients is a polynomial in `α` and `γ` with
natural coefficients, because `q = 1 + αγ` (`BddNonneg.q`) and `t = 1 + γ` (`BddNonneg.t`). -/
theorem BddNonneg.aeval_macQ_macT (f : MvPolynomial (Fin 2) ℕ) :
    BddNonneg (aeval ![macQ, macT] f) := by
  induction f using MvPolynomial.induction_on with
  | C n => exact ⟨C n, by simp⟩
  | add f g hf hg => simpa only [map_add] using hf.add hg
  | mul_X f i hf =>
    rw [map_mul, aeval_X]
    fin_cases i
    · simpa using hf.mul BddNonneg.q
    · simpa using hf.mul BddNonneg.t

/-- Dividing a mixed difference expansion of order `d` with natural coefficients by `(t-1)^d`
gives `Σ_p α^p H_p(1+αγ, 1+γ)`, a polynomial in `α` and `γ` with natural coefficients. -/
theorem HasMixedDifferenceExpansion.bddNonneg_div {d : ℕ} {x : QQt}
    (h : HasMixedDifferenceExpansion ℕ d x) : BddNonneg (x / (macT - 1) ^ d) := by
  obtain ⟨H, rfl⟩ := h
  have hγ := macT_sub_one_ne_zero
  rw [Finset.sum_div]
  refine BddNonneg.sum _ fun p hp => ?_
  have hpd : p ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hterm : (macQ - 1) ^ p * (macT - 1) ^ (d - p) * aeval ![macQ, macT] (H p) /
      (macT - 1) ^ d = bddAlpha ^ p * aeval ![macQ, macT] (H p) := by
    rw [macQ_sub_one_eq, show bddGamma = macT - 1 from rfl, mul_pow, mul_assoc (bddAlpha ^ p),
      ← pow_add, Nat.add_sub_cancel' hpd]
    field_simp
  rw [hterm]
  exact (BddNonneg.alpha.pow p).mul (BddNonneg.aeval_macQ_macT (H p))

namespace HasMixedDifferenceExpansion

variable {R : Type*} [CommSemiring R] [Algebra R QQt]

/-- If `F` is a polynomial of degree at most `d` in one variable with coefficients in `R[q,t]`,
then `(t-1)^d F((q-1)/(t-1))` has a mixed difference expansion of order `d`, with `H_p` the
coefficient of degree `p` of `F`. -/
theorem of_polynomial {d : ℕ} (F : Polynomial (MvPolynomial (Fin 2) R)) (hF : F.natDegree ≤ d) :
    HasMixedDifferenceExpansion R d ((macT - 1) ^ d *
      F.eval₂ (aeval ![macQ, macT]).toRingHom ((macQ - 1) / (macT - 1))) := by
  refine ⟨F.coeff, ?_⟩
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hF), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
  have := macT_sub_one_ne_zero
  rw [Nat.add_sub_cancel_left, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, div_pow, pow_add]
  field_simp

/-- Every mixed difference expansion of order `d` has the form of `of_polynomial`, with
`F = Σ_p H_p X^p`. -/
theorem exists_polynomial {d : ℕ} {x : QQt} (h : HasMixedDifferenceExpansion R d x) :
    ∃ F : Polynomial (MvPolynomial (Fin 2) R), F.natDegree ≤ d ∧
      x = (macT - 1) ^ d * F.eval₂ (aeval ![macQ, macT]).toRingHom ((macQ - 1) / (macT - 1)) := by
  obtain ⟨H, rfl⟩ := h
  refine ⟨∑ p ∈ Finset.range (d + 1), Polynomial.monomial p (H p),
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun p hp =>
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)), ?_⟩
  rw [Polynomial.eval₂_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
  have := macT_sub_one_ne_zero
  rw [Polynomial.eval₂_monomial, Nat.add_sub_cancel_left, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, div_pow, pow_add]
  field_simp

/-- The product of expansions of orders `d` and `e` is an expansion of order `d + e`. By
`exists_polynomial` the two factors are `(t-1)^d F(r)` and `(t-1)^e G(r)` with
`r = (q-1)/(t-1)`, and their product is `(t-1)^(d+e) (FG)(r)`. -/
theorem mul {d e : ℕ} {x y : QQt} (hx : HasMixedDifferenceExpansion R d x)
    (hy : HasMixedDifferenceExpansion R e y) : HasMixedDifferenceExpansion R (d + e) (x * y) := by
  obtain ⟨F, hF, rfl⟩ := hx.exists_polynomial
  obtain ⟨G, hG, rfl⟩ := hy.exists_polynomial
  convert of_polynomial (F * G) (Polynomial.natDegree_mul_le.trans (add_le_add hF hG)) using 1
  rw [Polynomial.eval₂_mul, pow_add]
  ring

/-- One has the expansion of order zero with `H_0 = 1`. -/
theorem one : HasMixedDifferenceExpansion R 0 1 :=
  ⟨fun _ => 1, by simp⟩

/-- A finite product of expansions is an expansion whose order is the sum of the orders. -/
theorem prod {ι : Type*} (s : Finset ι) {f : ι → QQt} {d : ι → ℕ}
    (h : ∀ i ∈ s, HasMixedDifferenceExpansion R (d i) (f i)) :
    HasMixedDifferenceExpansion R (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The binomial `q^u t^v - 1` has the expansion of order one
`q^u t^v - 1 = (q-1) [u]_q + (t-1) q^u [v]_t`, where `[n]_x = 1 + x + ⋯ + x^(n-1)`. Thus
`H_1 = [u]_q` and `H_0 = q^u [v]_t`. -/
theorem macQ_pow_mul_macT_pow_sub_one (u v : ℕ) :
    HasMixedDifferenceExpansion R 1 (macQ ^ u * macT ^ v - 1) := by
  refine ⟨fun p => if p = 0 then X 0 ^ u * ∑ j ∈ Finset.range v, X 1 ^ j
    else ∑ i ∈ Finset.range u, X 0 ^ i, ?_⟩
  have hq := geom_sum_mul macQ u
  have ht := geom_sum_mul macT v
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [↓reduceIte, one_ne_zero, pow_zero, pow_one, Nat.sub_zero, Nat.sub_self, one_mul,
    mul_one, map_mul, map_pow, map_sum, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (-macQ ^ u) * ht - hq

end HasMixedDifferenceExpansion

end SymFun
