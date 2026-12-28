import StanleyConj.ShiftedJackCited
import StanleyConj.ShiftedJackBound
import StanleyConj.ShiftedJackTop

/-!
# Two proofs of integer Laurent polynomiality for shifted Jack products

In the notation of Alexandersson–Féray, *A positivity conjecture on the structure
constants of shifted Jack functions*, [arXiv:1912.05203v1](https://arxiv.org/pdf/1912.05203v1#page=3),
§4, (4)–(5), `pairing P μ ν lam` is their norm-cleared `g^λ_{μν}`. We prove the integer
part of Conjecture 1. The sign of the coefficients remains open. The formal arguments
are in `ShiftedJackInterpolation` and `ShiftedJackCharacters`. The published results used
to discharge their hypotheses are in `ShiftedJackCited`. Those of the interpolation proof
are proved in this library, and that of the character proof is admitted.
-/

open SymFun MacCongruence

noncomputable section

namespace ShiftedJack

local notation "K" => RatFunc ℚ
local notation "α" => jackAlpha

variable {P : YoungDiagram → SymFun K}

/-- Interpolation proof. The norm-cleared coefficient is an integer Laurent polynomial
for every triple. The proof uses the shift theorem of Lassalle, proved in
`ShiftedJackLassalleProof`, and the bar monomial theorem of Naqvi, Sahi and Sergel, proved
in `ShiftedJackNSSProof`. It has no admitted result. -/
theorem pairing_laurent_by_interpolation (hP : IsJackP α P) (μ ν lam : YoungDiagram) :
    pairing P μ ν lam ∈ laurent :=
  pairing_laurent_of_interpolation hP (lassalle_math_0703487v2_sec_3_shift_top_part hP)
    (hasBarOperator_of_barMonomials naqvi_sahi_sergel_2104_08598v1_thm_c_bar_monomials) μ ν lam

/-- Character proof of the same all-triples assertion. Uses Ben Dali's Corollary 3.6, which
is admitted, and the ordinary Jack power-sum lattice. -/
theorem pairing_laurent_by_characters (hP : IsJackP α P) (μ ν lam : YoungDiagram) :
    pairing P μ ν lam ∈ laurent :=
  pairing_laurent_of_character_products hP
    (ben_dali_2402_14668v2_cor_3_6_character_integrality hP) μ ν lam

/-- Strengthening over the integers of Alexandersson–Féray,
[arXiv:1912.05203v1](https://arxiv.org/pdf/1912.05203v1#page=4), §5, Proposition 2, p. 4.
For nonempty inputs and size defect `d`, the product `α^(d-2) g^λ_{μν}` is an integer
polynomial. The original proposition gives rational coefficients. The restriction on
empty inputs is as in Mickler, [arXiv:2606.17822v3](https://arxiv.org/html/2606.17822v3#S1.SS1.SSS1),
§1.1.1, p. 3. -/
theorem alexandersson_feray_1912_05203v1_prop_2_integer_strengthening
    (hP : IsJackP α P) {μ ν : YoungDiagram} (hm : 0 < μ.size)
    (hn : 0 < ν.size) (lam : YoungDiagram) :
    ∃ f : Polynomial ℤ, Polynomial.aeval α f =
      α ^ ((μ.size : ℤ) + ν.size - lam.size - 2) * pairing P μ ν lam :=
  pairing_polynomial_of_character_products hP
    (ben_dali_2402_14668v2_cor_3_6_character_integrality hP) hm hn lam

/-- The norm-cleared coefficient vanishes above the product degree. -/
theorem pairing_eq_zero_of_size_lt (hP : IsJackP α P) {μ ν lam : YoungDiagram}
    (hlt : μ.size + ν.size < lam.size) : pairing P μ ν lam = 0 := by
  rw [pairing_of_shift hP (lassalle_math_0703487v2_sec_3_shift_top_part hP) hlt.le,
    if_neg hlt.ne]

/-- The product in the integral shifted Jack basis has the coefficients extracted by
our projections, divided by the output norm. This is the multiplication convention of
Alexandersson–Féray, §4, equation (4). -/
theorem shiftedJ_mul (hP : IsJackP α P) (μ ν : YoungDiagram) :
    shiftedJ P μ * shiftedJ P ν =
      ∑ κ ∈ sizeLE (μ.size + ν.size), lrCoeff P μ ν κ • shiftedJ P κ :=
  expand_of_support hP μ ν (fun _ h => pairing_eq_zero_of_size_lt hP h)

/-- When the input sizes sum to the output size, the normalized shifted coefficient
agrees with `SymFun.jackPair`. This verifies the top-degree normalization in
Alexandersson–Féray, §4, after equation (5). -/
theorem pairing_eq_jackPair (hP : IsJackP α P) {μ ν lam : YoungDiagram}
    (he : μ.size + ν.size = lam.size) :
    pairing P μ ν lam = jackPair α P μ ν lam := by
  rw [pairing_of_shift hP (lassalle_math_0703487v2_sec_3_shift_top_part hP) he.le,
    if_pos he]

/-- The same finite product identity follows independently from the filtration
bound in Ben Dali, §1.4, using the character proof of vanishing. -/
theorem shiftedJ_mul_by_characters (hP : IsJackP α P) (μ ν : YoungDiagram) :
    shiftedJ P μ * shiftedJ P ν =
      ∑ κ ∈ sizeLE (μ.size + ν.size), lrCoeff P μ ν κ • shiftedJ P κ :=
  expand_of_support hP μ ν fun _ h => pairing_zero_of_character_products hP
    (ben_dali_2402_14668v2_cor_3_6_character_integrality hP) h

end ShiftedJack
