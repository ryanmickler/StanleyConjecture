import StanleyConj.BddPairPolynomial

/-!
# Nonnegativity of normalized Macdonald hooks

H. Ben Dali and M. D'Adderio, *Macdonald characters from a new formula for Macdonald
polynomials*, [arXiv:2404.03904v2](https://arxiv.org/pdf/2404.03904v2#page=18),
(35)–(36) and Conjecture 3, pp. 18–19, use `α = (1-q)/(1-t)` and `γ = t-1`.
We prove that any Stanley diagram gives a nonnegative polynomial in these parameters
after dividing out one factor of `1-t` per box. The proof does not require weight zero.
-/

open MvPolynomial StanleyDiagram

noncomputable section

namespace SymFun

/-- A witness in `ℕ[α,γ]` for the rational function `x`, evaluated at `α = (1-q)/(1-t)`
and `γ = t-1`. This requires a nonnegative integer coefficient for every `α^i γ^j`.
In the normalized Macdonald coefficient, the terms of degree zero in `γ` give the integral Jack pairing
by `bddPair_polynomial_with_jack_specialization`. Stanley 8.3 concerns those terms.
Ben Dali–D'Adderio Conjecture 3 also requires the signs for every `j > 0`. -/
def BddNonneg (x : QQt) : Prop :=
  ∃ f : MvPolynomial (Fin 2) ℕ, aeval ![bddAlpha, bddGamma] f = x

namespace BddNonneg

variable {x y : QQt}

/-- The zero polynomial represents zero. -/
theorem zero : BddNonneg 0 := ⟨0, map_zero _⟩

/-- The constant polynomial one represents one. -/
theorem one : BddNonneg 1 := ⟨1, map_one _⟩

/-- Addition preserves nonnegative integral coefficients. -/
theorem add (hx : BddNonneg x) (hy : BddNonneg y) : BddNonneg (x + y) := by
  obtain ⟨f, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  exact ⟨f + g, map_add _ _ _⟩

/-- Multiplication preserves nonnegative integral coefficients. -/
theorem mul (hx : BddNonneg x) (hy : BddNonneg y) : BddNonneg (x * y) := by
  obtain ⟨f, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  exact ⟨f * g, map_mul _ _ _⟩

/-- Natural powers preserve nonnegative integral coefficients. -/
theorem pow (hx : BddNonneg x) (n : ℕ) : BddNonneg (x ^ n) := by
  obtain ⟨f, rfl⟩ := hx
  exact ⟨f ^ n, map_pow _ _ _⟩

/-- A finite sum of nonnegative polynomials is nonnegative. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → QQt} (h : ∀ i ∈ s, BddNonneg (f i)) :
    BddNonneg (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A finite product of nonnegative polynomials is nonnegative. -/
theorem prod {ι : Type*} (s : Finset ι) {f : ι → QQt} (h : ∀ i ∈ s, BddNonneg (f i)) :
    BddNonneg (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The first variable evaluates to `α`. -/
theorem alpha : BddNonneg bddAlpha := ⟨X 0, by simp⟩

/-- The second variable evaluates to `γ`. -/
theorem gamma : BddNonneg bddGamma := ⟨X 1, by simp⟩

/-- The denominator in a single normalized hook is nonzero over the generic field. -/
private theorem denom_ne : 1 - macT ≠ 0 := by
  simpa using one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 0) (j := 1) (Or.inr one_ne_zero)

/-- The parameter `q` has the nonnegative expression `1 + αγ`. -/
theorem q : BddNonneg macQ := by
  have h : 1 + bddAlpha * bddGamma = macQ := by
    unfold bddAlpha bddGamma
    rw [← neg_sub 1 macT, mul_neg, div_mul_cancel₀ _ denom_ne]
    ring
  exact h ▸ one.add (alpha.mul gamma)

/-- The parameter `t` has the nonnegative expression `1 + γ`. -/
theorem t : BddNonneg macT := by
  simpa [bddGamma] using one.add gamma

/-- For `B(x) = (1-x)/(1-t)`, the identity `B(xy) = B(x) + x B(y)` preserves
nonnegativity when `x`, `B(x)` and `B(y)` have nonnegative integral coefficients.
For example, `B(qt) = α + q = α + 1 + αγ`. The Jack limit retains only `α + 1`. -/
theorem binomial_mul (hx : BddNonneg x) (ha : BddNonneg ((1 - x) / (1 - macT)))
    (hb : BddNonneg ((1 - y) / (1 - macT))) :
    BddNonneg ((1 - x * y) / (1 - macT)) := by
  rw [show (1 - x * y) / (1 - macT) =
    (1 - x) / (1 - macT) + x * ((1 - y) / (1 - macT)) by ring]
  exact ha.add (hx.mul hb)

/-- For natural `a,b`, the normalized binomial `(1-q^a t^b)/(1-t)` belongs to
`ℕ[α,γ]`. Its constant term in `γ` is `aα+b`. The upper hook takes `(arm+1,leg)`
and the lower hook takes `(arm,leg+1)`. The zero pair gives the zero polynomial. -/
theorem binomial (a b : ℕ) : BddNonneg ((1 - macQ ^ a * macT ^ b) / (1 - macT)) := by
  induction a with
  | zero =>
    rw [pow_zero, one_mul]
    induction b with
    | zero => simpa using zero
    | succ b ih =>
      rw [pow_succ']
      exact binomial_mul t (by rw [div_self denom_ne]; exact one) ih
  | succ a ih =>
    rw [pow_succ', mul_assoc]
    exact binomial_mul q alpha ih

/-- Either state of a Macdonald hook gives a nonnegative polynomial after normalization. -/
theorem hook (s : HookState) (ρ : YoungDiagram) (c : ℕ × ℕ) :
    BddNonneg (macHook macQ macT s ρ c / (1 - macT)) := by
  cases s <;> exact binomial _ _

/-- Divide a product by one factor of `1-t` per index. -/
theorem normalized_prod {ι : Type*} (s : Finset ι) {f : ι → QQt}
    (h : ∀ i ∈ s, BddNonneg (f i / (1 - macT))) :
    BddNonneg ((∏ i ∈ s, f i) / (1 - macT) ^ s.card) := by
  simpa only [Finset.prod_div_distrib, Finset.prod_const] using
    prod s (f := fun i => f i / (1 - macT)) h

/-- Join two normalized products by adding their counts of factors. -/
theorem normalized_mul {a b : ℕ} (hx : BddNonneg (x / (1 - macT) ^ a))
    (hy : BddNonneg (y / (1 - macT) ^ b)) :
    BddNonneg (x * y / (1 - macT) ^ (a + b)) := by
  rw [pow_add, ← div_mul_div_comm]
  exact hx.mul hy

/-- A physical Stanley diagram has one hook per box, including the flipped states
on the output. Its normalized value has nonnegative integral coefficients. -/
theorem diagram {μ ν lam : YoungDiagram} (D : StanleyDiagram μ ν lam) :
    BddNonneg (value (macHook macQ macT) D / (1 - macT) ^ (μ.size + ν.size + lam.size)) := by
  have h (ρ : YoungDiagram) (s : ρ.cells → HookState) :
      BddNonneg ((∏ c : ρ.cells, macHook macQ macT (s c) ρ c) / (1 - macT) ^ ρ.size) := by
    simpa only [Finset.card_univ, Fintype.card_coe, YoungDiagram.size] using
      normalized_prod Finset.univ (f := fun c : ρ.cells => macHook macQ macT (s c) ρ c)
        (fun c _ => hook _ _ _)
  exact normalized_mul (normalized_mul (h μ D.1) (h ν D.2.1)) (h lam fun c => (D.2.2 c).flip)

end BddNonneg

/-- A Stanley diagram formula for the Macdonald coefficient suffices for Ben Dali–D'Adderio
nonnegativity at the given triple. Any family satisfying the formula is allowed. -/
theorem bddNonneg_of_macPair_eq_value {P : YoungDiagram → SymFun QQt}
    {μ ν lam : YoungDiagram} {D : StanleyDiagram μ ν lam}
    (h : macPair macQ macT P μ ν lam = value (macHook macQ macT) D) :
    BddNonneg (bddPair macQ macT P μ ν lam) := by
  rw [bddPair_eq_macPair_div, h]
  exact BddNonneg.diagram D

end SymFun
