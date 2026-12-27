# Polynomiality for all triples

**Proved.** For every triple, the integral Jack pairing lies in `ℤ[α]` and the
Macdonald coefficient lies in `ℤ[q,t]`. The normalized Macdonald coefficient of Ben Dali and D'Adderio is a
polynomial over `ℚ` in `α = (1 − q)/(1 − t)` and `γ = t − 1`, and its constant term in `γ`
is the integral Jack pairing.

| Result | Lean declaration |
| --- | --- |
| Integral Jack pairing in `ℤ[α]` | [`SymFun.jackPair_integral`](../../StanleyConj/JackIntegrality.lean#L147) |
| Macdonald coefficient in `ℤ[q,t]` | [`SymFun.macPair_integral`](../../StanleyConj/MacPairIntegral.lean#L256) |
| Normalized Macdonald coefficient in `ℚ[α,γ]`, with the Jack pairing at `γ = 0` | [`SymFun.bddPair_polynomial_with_jack_specialization`](../../StanleyConj/BddPairPolynomial.lean#L166) |

For arbitrary partitions `μ, ν, λ`, Lean proves that the Macdonald coefficient
`G(q,t) = ⟨J_μ J_ν, J_λ⟩` belongs to `ℚ[q,t]`. The product `J_μ J_ν` has coefficients in
`ℚ[q^±1, t^±1]`, and `J_λ` lies in the dual of that lattice for the scalar product, so the
coefficient lies in `ℚ[q^±1, t^±1]`. The coefficient has no pole at `q = t = 0`, which rules out
negative powers of either variable.
See [`macPair_is_polynomial`](../../StanleyConj/MacPairPolynomial.lean).

With `q = 1 + αγ`, `t = 1 + γ` and `N = |λ| = |μ| + |ν|`, the normalized Macdonald coefficient is
`G(1 + αγ, 1 + γ) / γ^(2N)`. The Jack limit gives vanishing of every coefficient below
degree `2N` in `γ`. Division thus takes place in `ℚ[α,γ]`, and the constant coefficient
in `γ` is the integral Jack pairing in `ℚ[α]`. The Jack pairing, the Macdonald coefficient and
its normalized form all vanish when `|μ| + |ν| ≠ |λ|`. The joint theorem is
[`bddPair_polynomial_with_jack_specialization`](../../StanleyConj/BddPairPolynomial.lean).

Lean also proves `G(q,t) ∈ ℤ[q,t]`. The hook factors and their reciprocals have
integer numerators and denominators with denominator constant term one. Removing
the last column and using vertical Pieri in both factors gives the same property
for the coefficient. A rational polynomial with such a denominator has integer
coefficients by induction on total degree. Extracting the coefficient of
`γ^(2N)` gives `jackPair_integral` for every triple. Applying the same argument
to ordinary monomial coefficients gives Lapointe–Vinet's Theorem 2. Both Lean
proofs are independent of the tableau formula. See
[MacPairIntegral.lean](../../StanleyConj/MacPairIntegral.lean) and
[JackIntegrality.lean](../../StanleyConj/JackIntegrality.lean).

The integer-coefficient statements also have a classical derivation. Macdonald expands
`J_λ[X/(1-t)]` in Schur functions, and Sahi proves its coefficients lie in `ℤ[q,t]`.
The Hall pairing of this function with `(J_μ J_ν)[X(1-q)]` is exactly `G(q,t)` and
has integer coefficients. Macdonald gives the implication from Kostka integrality
to the Macdonald coefficient in VI §8, Example 11(b), and passes to the Jack limit in
VI §10, Example 2(d). Substitution and division by `γ^(2N)` also preserve integrality
in the Ben Dali–D'Adderio variables.
[Macdonald, VI §8, Example 11(b)](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=378),
[VI §10, Example 2(d)](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=395),
[Sahi, Theorem 1.2](https://ow3.math.rutgers.edu/~sahi/Reprints/96imrn-interpolation.pdf#page=2).

For the Jack pairing, Macdonald also gave a direct deduction in 1995. Write `m_μ` for the
monomial symmetric function and `u_μ` for the product of the factorials of the
multiplicities of the parts of `μ`. The augmented monomials `u_μ m_μ` form a `ℤ`-basis of
`ℤ[p₁,p₂,…]`, and the Jack scalar product on power sums has diagonal entries `z_ρ α^ℓ(ρ)`.
Thus integrality of the augmented-monomial coefficients of each `J_λ` implies
`⟨J_μ J_ν, J_λ⟩_α ∈ ℤ[α]` for every triple. Lapointe–Vinet proved integrality for ordinary
monomial coefficients in 1995. Knop–Sahi proved Macdonald's augmented-monomial conjecture in
their 1996 preprint, Theorem 1.1.
[Macdonald, VI (10.26), (10.33)](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=393),
[Lapointe–Vinet, Theorem 2](https://arxiv.org/pdf/q-alg/9509002#page=6),
[Knop–Sahi, Theorem 1.1](https://arxiv.org/pdf/q-alg/9610016#page=2).

The Lean proof of Macdonald's lattice inclusion writes `u_μ m_μ` as a sum over
ordered tuples of distinct variables. Multiplication by a power sum adds one variable,
and subtracting the terms with repeated indices gives an integral recurrence. The
lattice inclusion and the resulting implication in Remark (10.33) have no `sorry`
dependencies. See [AugmentedMonomial.lean](../../StanleyConj/AugmentedMonomial.lean).

Lean proves both parts of [Knop–Sahi, Theorem 5.1](https://arxiv.org/pdf/q-alg/9610016#page=13)
for every composition. The theorem writes Jack polynomials as weighted sums over fillings of
the diagram of the composition. The sum over 0-admissible fillings gives the nonsymmetric
polynomial `F`. The sum over admissible fillings gives the integral Jack polynomial `J` indexed
by the decreasing rearrangement of the same rows. Both sums use the twisted hooks
of the original diagram. The terms admissible, 0-admissible, twisted hook and critical cell are
those of Knop and Sahi. Theorem 5.1 and the resulting augmented-monomial
positivity theorem have no `sorry` dependencies.

* [Lemmas 5.2](../../StanleyConj/JackTableauRecursion.lean) and
  [5.3](../../StanleyConj/JackTableauRotation.lean) prove the transposition and
  rotation identities on fillings. These identify the generating function
  with [the recursively defined F](../../StanleyConj/JackNonsymmetric.lean).
* The proof of [Theorem 4.10](https://arxiv.org/pdf/q-alg/9610016#page=11)
  uses the orbit space, the span of the nonsymmetric polynomials indexed by the
  rearrangements of one composition. Its symmetric elements form a line. Lean constructs this space
  using [Knop's interpolation polynomials](https://arxiv.org/abs/q-alg/9603028)
  and the library's [Jack limit](../../StanleyConj/JackOrbitLimit.lean).
  The [monic limit](../../StanleyConj/JackOrbitMinimum.lean) gives `F` divided
  by the product of its twisted hooks. The [dimension bound](../../StanleyConj/JackOrbitBasis.lean)
  follows by specializing determinants of coefficient matrices.
* The [hook comparison](../../StanleyConj/JackOrbitHooks.lean) for the increasing
  rearrangement and the [squarefree count](../../StanleyConj/JackOrbitSquarefree.lean)
  give the coefficient `d!` in degree `d` ([Corollary 4.9](../../StanleyConj/JackOrbitNormalization.lean)).
  In Lean this fixes the scalar for the ordinary tableau sum in `d` variables.
  Stability gives the [symmetric identity](../../StanleyConj/JackCompositionTableau.lean)
  in any finite alphabet. Restricting the labels in the nonsymmetric sum then
  gives [Theorem 4.10 in coefficient form](../../StanleyConj/JackTailSpecialization.lean).
* For [Theorem 1.1](../../StanleyConj/JackIntegrality.lean), relabelling by
  permutations preserving the content gives [orbits](../../StanleyConj/JackTableau.lean)
  of size `u_μ` and preserves every critical cell. Summing one weight per
  orbit gives the polynomial in `ℕ[α]` after division by `u_μ`. The
  [vertical Pieri criterion](../../StanleyConj/JackTableauPieri.lean)
  gives the recurrence for the normalized tableau sums.

Lapointe–Vinet's Theorem 2 also has a proof from their Rodrigues identity (Theorem 1,
equation (14)). Lean constructs their creation operators over `ℤ[α]` and proves that
evaluating at the Jack parameter commutes with their ordered product. The theorem
`monomial_integral_of_rodrigues` takes equation (14) as an explicit hypothesis for
the given partition. See [JackRodrigues.lean](../../StanleyConj/JackRodrigues.lean).

Coefficientwise nonnegativity of the pairing is the additional claim in Stanley's
Conjecture 8.3. The Ben Dali–D'Adderio conjecture asks for nonnegative integer
coefficients of the normalized Macdonald coefficient. For arbitrary inputs Lean proves
polynomiality over `ℚ`. For [the L family](../hook_family/hook_family_nonnegativity.md)
Lean also proves the nonnegative integer coefficients. See
[Stanley, Conjecture 8.3](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=35) and
[Ben Dali–D'Adderio, Conjecture 3](https://arxiv.org/html/2404.03904v2#S5.SS2).

The [progress record](../progress/jack_integrality.md) lists the declarations, the commits and
the checks.
