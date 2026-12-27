import StanleyConj.HookRibbonChamber

/-!
# Normalization of sums of Laurent monomials times differences

Suppose each summand is a Laurent character times a product of `2N` factors `1 - v`,
where each `v` is a nonconstant ordinary monomial. The lowest exponent on each axis is
the minimum of that exponent over the Laurent characters. After removing these minima,
set the chosen variable to zero and the others to `1/2`. Every factor `1 - v` is positive,
and the terms attaining the minimum are strictly positive. Thus the minima do not
cancel, even if they occur in different summands.

This gives a direct proof of the normalization for a shelling of an oriented
K-polynomial. It does not require a comparison with a physical coefficient.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open MvPolynomial Finset

variable {σ : Type} [Fintype σ] {I E : Type*} {N : ℕ}

/-- Evaluation of a character of the torus with possibly negative exponents. -/
def laurent (m : σ → ℤ) : Rat σ := ∏ i, indet i ^ m i

omit [Fintype σ] in
/-- A coordinate is nonzero in the rational function field. -/
theorem indet_ne_zero (i : σ) : indet i ≠ 0 := by
  intro h
  have he : (X i : MvPolynomial σ ℚ) = 0 :=
    IsFractionRing.injective (MvPolynomial σ ℚ) (Rat σ) (h.trans (map_zero _).symm)
  exact X_ne_zero i he

/-- Laurent characters respect addition of exponents. -/
theorem laurent_add (m n : σ → ℤ) : laurent (m + n) = laurent m * laurent n := by
  simp only [laurent, Pi.add_apply, zpow_add₀ (indet_ne_zero _), prod_mul_distrib]

/-- A Laurent character with nonnegative exponents is the corresponding ordinary monomial. -/
theorem laurent_nat (m : σ →₀ ℕ) : laurent (fun i => (m i : ℤ)) = character m := by
  rw [character_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [laurent]

/-- Evaluate at the generic positive test value `1/2` off a single coordinate hyperplane
and at zero in its defining coordinate. -/
def axisPoint (i : σ) (j : σ) : ℚ := by
  classical
  exact if j = i then 0 else 1 / 2

omit [Fintype σ] in
/-- All entries of the test point lie in the half-open interval from zero to one. -/
theorem axisPoint_bounds (i j : σ) : 0 ≤ axisPoint i j ∧ axisPoint i j < 1 := by
  unfold axisPoint
  split <;> norm_num

/-- A nonzero polynomial value on each coordinate hyperplane certifies that no variable
divides the polynomial. The sign and the Laurent shift are common to the whole sum.
The zero coefficient is included separately. -/
def PositiveNormalization (N : ℕ) (G : Rat σ) : Prop :=
  G = 0 ∨ ∃ (s : ℕ) (m : σ → ℤ) (P : MvPolynomial σ ℚ),
    G = (-1) ^ s * laurent m * algebraMap (MvPolynomial σ ℚ) (Rat σ) P ∧
    (∀ i, 0 < eval (axisPoint i) P) ∧
    Mixed indet (2 * N) (algebraMap (MvPolynomial σ ℚ) (Rat σ) P)

/-- Evaluation of a monomial in a finite set of variables. -/
theorem eval_monomial_one (x : σ → ℚ) (e : σ →₀ ℕ) :
    eval x (monomial e 1) = ∏ v, x v ^ e v := by
  rw [← prod_X_pow_eq_monomial]
  simp only [map_prod, map_pow, eval_X]
  exact Finsupp.prod_fintype e (fun v n => x v ^ n) fun _ => pow_zero _

/-- Every ordinary monomial is nonnegative at an axis test point. -/
theorem axis_monomial_nonneg (i : σ) (e : σ →₀ ℕ) :
    0 ≤ eval (axisPoint i) (monomial e 1) := by
  rw [eval_monomial_one]
  exact prod_nonneg fun j _ => pow_nonneg (axisPoint_bounds i j).1 _

/-- A monomial omitting the chosen variable is strictly positive at its test point. -/
theorem axis_monomial_pos (i : σ) {e : σ →₀ ℕ} (h : e i = 0) :
    0 < eval (axisPoint i) (monomial e 1) := by
  rw [eval_monomial_one]
  apply prod_pos
  intro j _
  by_cases he : j = i
  · simp [he, h]
  · exact pow_pos (by simp [axisPoint, he]) _

/-- Every binomial used in a facet has strictly positive value at each test point.
This also covers a monomial divisible by the chosen variable. -/
theorem axis_factor_pos (i : σ) {e : σ →₀ ℕ} (he : e ≠ 0) :
    0 < eval (axisPoint i) (1 - monomial e 1) := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, e v ≠ 0 := by
    by_contra! h
    exact he (Finsupp.ext h)
  rw [map_sub, map_one, sub_pos, eval_monomial_one, ← mul_prod_erase univ _ (mem_univ v)]
  have hle : ∏ u ∈ univ.erase v, axisPoint i u ^ e u ≤ 1 :=
    prod_le_one (fun u _ => pow_nonneg (axisPoint_bounds i u).1 _)
      fun u _ => pow_le_one₀ (axisPoint_bounds i u).1 (axisPoint_bounds i u).2.le
  exact lt_of_le_of_lt (mul_le_of_le_one_right (pow_nonneg (axisPoint_bounds i v).1 _) hle)
    (pow_lt_one₀ (axisPoint_bounds i v).1 (axisPoint_bounds i v).2 hv)

/-- Coordinatewise minima for a nonempty family of Laurent exponents. Each coordinate
is zero in at least one of the residual ordinary monomials. -/
theorem exists_minimum [Fintype I] [Nonempty I] (z : I → σ → ℤ) :
    ∃ (m : σ → ℤ) (r : I → σ →₀ ℕ),
      (∀ k, z k = m + fun i => (r k i : ℤ)) ∧ (∀ i, ∃ k, r k i = 0) := by
  classical
  choose k _ hk using fun i : σ => exists_min_image univ (fun a => z a i) univ_nonempty
  let m : σ → ℤ := fun i => z (k i) i
  let r : I → σ →₀ ℕ := fun a =>
    Finsupp.equivFunOnFinite.symm (fun i => (z a i - m i).toNat)
  refine ⟨m, r, ?_, ?_⟩
  · intro a
    ext i
    have h : m i ≤ z a i := hk i a (mem_univ _)
    simp [r]
    omega
  · exact fun i => ⟨k i, by simp [r, m]⟩

omit [Fintype σ] in
/-- Finite sums preserve a common order of differences. -/
theorem Mixed.sum {x : σ → Rat σ} {d : ℕ} {g : I → Rat σ} (s : Finset I)
    (h : ∀ k, Mixed x d (g k)) : Mixed x d (∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact .zero _
  | insert i s hi ih => rw [sum_insert hi]; exact (h i).add ih

omit [Fintype σ] in
/-- Even products of binomials have the same sign in either orientation. -/
theorem mixed_even_product (w : E → σ →₀ ℕ) (s : Finset E) (hc : s.card = 2 * N) :
    Mixed indet (2 * N) (∏ e ∈ s, (1 - character (w e))) := by
  have h := mixed_binomials (fun e => character (w e))
    (fun i => (character_monomial (w i)).mixed.2) s.val
  rw [card_val, hc, Even.neg_one_pow (even_two_mul N), one_mul] at h
  exact h

/-- **Minimum over the terms.** A signed sum of Laurent monomials times `2N`
oriented binomials per term has a positive normalization. The lowest exponents
are taken after restriction to the given set of directions. This allows different
terms to realize the minima for different coordinates. -/
theorem positiveNormalization_of_sum [Fintype I] {G : Rat σ}
    (s : ℕ) (z : I → σ → ℤ) (w : E → σ →₀ ℕ) (B : I → Finset E)
    (hw : ∀ i, w i ≠ 0) (hc : ∀ k, (B k).card = 2 * N)
    (hG : G = (-1) ^ s * ∑ k, laurent (z k) * ∏ e ∈ B k, (1 - character (w e))) :
    PositiveNormalization N G := by
  classical
  cases isEmpty_or_nonempty I with
  | inl he => left; simp [hG]
  | inr hn =>
    obtain ⟨m, r, hz, hmin⟩ := exists_minimum z
    let P : MvPolynomial σ ℚ :=
      ∑ k, monomial (r k) 1 * ∏ e ∈ B k, (1 - monomial (w e) 1)
    have hp : algebraMap (MvPolynomial σ ℚ) (Rat σ) P =
        ∑ k, character (r k) * ∏ e ∈ B k, (1 - character (w e)) := by
      simp only [P, map_sum, map_mul, map_prod, map_sub, map_one, character]
    refine Or.inr ⟨s, m, P, ?_, ?_, ?_⟩
    · rw [hG, hp, mul_assoc]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [hz k, laurent_add, laurent_nat, mul_assoc]
    · intro i
      simp only [P, map_sum, map_mul, map_prod]
      have hf : ∀ k, 0 < ∏ e ∈ B k, eval (axisPoint i) (1 - monomial (w e) 1) :=
        fun _ => prod_pos fun e _ => axis_factor_pos i (hw e)
      obtain ⟨k, hk⟩ := hmin i
      exact sum_pos' (fun l _ => mul_nonneg (axis_monomial_nonneg i _) (hf l).le)
        ⟨k, mem_univ _, mul_pos (axis_monomial_pos i hk) (hf k)⟩
    · rw [hp]
      refine Mixed.sum _ fun k => ?_
      simpa only [zero_add] using
        (character_monomial (r k)).mixed.1.mul (mixed_even_product w (B k) (hc k))

end SymFun.HookRibbon.Characters
