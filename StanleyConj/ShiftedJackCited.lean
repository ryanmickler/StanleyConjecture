import StanleyConj.ShiftedJackBar
import StanleyConj.ShiftedJackCharacters

/-!
# Published inputs for the two proofs of shifted Jack integrality

The interpolation argument uses Lassalle and Naqvi–Sahi–Sergel. The character
argument uses Ben Dali. All three hypotheses and the proofs using them are defined
in the imported modules, independently of these citations.
-/

open SymFun

noncomputable section

namespace ShiftedJack

/-- **Cited theorem.** Lassalle's shift takes a homogeneous symmetric function to a shifted
symmetric function with that leading term. On a power sum of type `ρ` its values are
`α^(ℓ(ρ)−|ρ|) z_ρ Θ_ρ`, with the unscaled character `Θ_ρ` of `character`.

**Source.** M. Lassalle, *A positivity conjecture for Jack polynomials*, Math. Res. Lett. 15
(2008), 661–681, [arXiv:math/0703487v2](https://arxiv.org/pdf/math/0703487v2#page=7),
§2.2, p. 6, §3, unnumbered Theorem after (3.1), p. 7, and Proposition 2, (3.2), p. 8.
Lassalle explains the theorem using (2.3) and (2.4) and omits a direct proof.

On 12 December 2026 the v2 PDF and TeX were checked for the shift, the leading term,
the binomial factor for repeated ones and the normalization of the power sums. We take
the finite-variable restriction in rank `N ≥ d`, with `N > 0`, extending coefficients
to `ℚ(α)` by linearity. Adding `N/α` to all of Lassalle's variables `x_i - i/α` gives
`node` with zero-based row indices. This common translation preserves symmetry and the top
part. Equation (3.1) gives zero below size. We require the values only for diagrams
of length at most `N` and do not use surjectivity of the shift. -/
theorem lassalle_math_0703487v2_sec_3_shift_top_part
    {P : YoungDiagram → SymFun (RatFunc ℚ)} (hP : IsJackP jackAlpha P) :
    HasShiftPolynomial P := by
  sorry

/-- **Cited theorem.** The dehomogenization operator `Ξ` sends an ordinary monomial to a
polynomial over `ℕ[r]`. On symmetric homogeneous inputs `Ψ = S Ξ S` is characterized by
symmetry, the given top part and vanishing at the smaller positive nodes.

**Source.** Y. Naqvi, S. Sahi and E. Sergel, *Interpolation polynomials, bar monomials,
and their positivity*, IMRN 2023 (8), 6809–6844, [doi:10.1093/imrn/rnac049](https://doi.org/10.1093/imrn/rnac049).
In [arXiv:2104.08598v1](https://arxiv.org/pdf/2104.08598v1#page=8), see Definition 3.1
and the definition of `Ψ`, p. 8, Proposition 3.5, p. 9, Definition 3.10, p. 10, and
Theorem C, pp. 2 and 11, proved in §4.3, p. 16.

On 12 December 2026 the v1 PDF was checked for the sign, the characterization in
Proposition 3.5 and the proof of Theorem C by bar games. The field `ℚ(r) = ℚ(α)` has
`r = 1/α`, and the exponent vectors have zero-based indices. We use only the implication
from the three interpolation properties to equality with `Ψ f`. For a zero top part
this is uniqueness on nodes of smaller size, Theorem 2.2. We omit the degree estimate
in `r` and the explicit combinatorial formula. The conversion of the matrix coefficients
to the positive-node convention is proved in `hasBarOperator_of_barMonomials`. -/
theorem naqvi_sahi_sergel_2104_08598v1_thm_c_bar_monomials : BarMonomialTheorem := by
  sorry

/-- **Cited theorem.** The structure coefficients for pointwise multiplication of
unscaled Jack characters are integer polynomials in `b = α - 1`.

**Source.** H. Ben Dali, *Differential equations for the series of hypermaps with control
on their full degree profile*, [arXiv:2402.14668v2](https://arxiv.org/pdf/2402.14668v2#page=14),
§§1.3–1.4, pp. 5–6, (3) and (5), and Corollary 3.6, p. 14. In the published version,
[Combinatorial Theory 5 (1), 2025, #18](https://escholarship.org/uc/item/6362t7q9),
the result is Corollary 3.7, p. 17.

On 12 December 2026 the v2 definition of the character, the multiplication formula,
the proof following Corollary 3.6 and the published corollary were checked in the PDFs.
The characters in (3) use no `z_ρ` factor. A partition index is stored by positive part
multiplicities, and the product in the function space is pointwise on diagrams.
The finite expansion is expressed by a finite index set and integer polynomials
evaluated at `α - 1`. No assertion about their signs is used. -/
theorem ben_dali_2402_14668v2_cor_3_6_character_integrality
    {P : YoungDiagram → SymFun (RatFunc ℚ)} (hP : IsJackP jackAlpha P) :
    IntegralCharacterProducts P := by
  sorry

end ShiftedJack
