# Jack integrality and the Knop–Sahi tableau formula

## Check-in on 2026-12-11

The branch `codex/jack-tableaux-integrality` starts at `ca78e9e` on `main`.
The goal is to formalize the Jack tableau formulas and the integrality
of the Jack pairing and the Macdonald coefficient without admissions. This branch owns
the tableau, orbit and integrality modules, the column and Pieri lemmas,
their documentation and their dependency checks.

The code for all results below is available at
`b60d9cadd5de573e37e730eab5b09b6916ae3967`. The Pieri lemmas
are in `8d42faf71405d5020a71dc986b9e0b919fb45821`. The Macdonald
coefficient, integral lifts and creation operators are in
`d41fa1d93f8dd23b0277a1639a9f1a549b4f8709`.

Lean proves both identities for arbitrary compositions in Knop–Sahi,
*A recursion and a combinatorial formula for Jack polynomials*, Theorem 5.1.
[Preprint, pp. 13–15](https://arxiv.org/pdf/q-alg/9610016#page=13).

| Lean declaration | Import | Verified scope |
| --- | --- | --- |
| `SymFun.macJ_monomial_integral` | `StanleyConj.MacPairIntegral` | Integer monomial coefficients in any finite alphabet |
| `SymFun.bddPair_polynomial_with_jack_specialization` | `StanleyConj.BddPairPolynomial` | A polynomial over the rationals with the Jack pairing as constant term in the deformation parameter |
| `SymFun.macPair_integral` | `StanleyConj.MacPairIntegral` | Integer coefficients in both parameters for every triple |
| `SymFun.lapointe_vinet1995_thm_2_monomial_integral` | `StanleyConj.JackIntegrality` | Integer Jack monomial coefficients in matching degree |
| `SymFun.jackPair_integral` | `StanleyConj.JackIntegrality` | Integer Jack pairing for every triple |
| `SymFun.KnopSahi.knop_sahi1996_lem_5_2_empty_row_swap` | `StanleyConj.JackTableauRecursion` | Adjacent transposition of an empty row and a positive row |
| `SymFun.KnopSahi.knop_sahi1996_lem_5_3_tableau_rotation` | `StanleyConj.JackTableauRotation` | Creation of one box by rotation |
| `SymFun.KnopSahi.knop_sahi1996_thm_5_1_nonsymmetric` | `StanleyConj.JackNonsymmetric` | The 0-admissible sum equals the recursively defined F |
| `SymFun.KnopSahi.nonsymF_monic_limit` | `StanleyConj.JackOrbitMinimum` | The monic interpolation limit equals F divided by its twisted hooks |
| `SymFun.KnopSahi.knop_sahi1996_cor_4_9_squarefree` | `StanleyConj.JackOrbitNormalization` | The squarefree coefficient of the integral Jack form is d! |
| `SymFun.KnopSahi.knop_sahi1996_thm_4_10_specialization` | `StanleyConj.JackTailSpecialization` | Restriction of F to variables beyond the original rows gives J on that alphabet |
| `SymFun.KnopSahi.knop_sahi1996_thm_5_1_symmetric` | `StanleyConj.JackCompositionTableau` | Ordinary fillings of any composition, with any number of labels |
| `SymFun.KnopSahi.knop_sahi1996_thm_5_1_tableau_formulas` | `StanleyConj.JackTableau` | Both polynomial identities in the paper's common alphabet |
| `SymFun.KnopSahi.knop_sahi1996_thm_5_1_tableau_coeff` | `StanleyConj.JackTableau` | Every pair of partitions of the same size |
| `SymFun.KnopSahi.tableauP_vertical_pieri` | `StanleyConj.JackTableau` | Vertical Pieri for the normalized tableau sums |
| `SymFun.knop_sahi1996_thm_1_1_augmented_monomial` | `StanleyConj.JackIntegrality` | Positivity after division by the product of multiplicity factorials |

## Proof

The elementary moves in Knop–Sahi §5 define F independently of fillings.
The two tableau recurrences prove the nonsymmetric identity. For the
algebraic step in [Theorem 4.10](https://arxiv.org/pdf/q-alg/9610016#page=11)
we use the existing [Knop interpolation theory](https://arxiv.org/abs/q-alg/9603028)
and Jack limit. `JackOrbitLimit` lifts both moves to interpolation
polynomials. `JackOrbitSpace` proves stability under permutation and
restriction. `JackOrbitBasis` specializes determinants to bound the
dimension. The increasing rearrangement in Theorem 4.8 gives a diagonal
coefficient matrix on the orbit. `JackOrbitSquarefree` counts the free
labelings and `JackOrbitHooks` compares the two hook products. Corollary
4.9 fixes the scalar on the symmetric line.

`JackCompositionTableau` applies that argument to the ordinary tableau
sum in degree `d` with `d` variables. Stability gives the symmetric formula
in any finite alphabet. `JackTailSpecialization` then deduces Theorem 4.10
in coefficient form. `JackTableauSpecialization` extracts coefficients
of partition content. The algebraic argument does not formalize the
paper's differential Cherednik operators. The independent integrality proofs use
Macdonald VI (6.13), (6.19), and (6.24)(iv), then take the Jack limit.
[Proofs and references](../../HIGHLIGHTS.md#polynomiality-for-all-triples).

## Documentation review

The review covered all 261 new or revised declarations across 24 Lean
files. The docstrings distinguish Knop and Sahi's statements from the
interpolation argument here and specify where the alphabet size or the
choice of normalization matters.

The Jack identities take a family satisfying `IsJackP jackAlpha P`.
The library proves existence and uniqueness of this family.
`SymFun.LapointeVinet.monomial_integral_of_rodrigues` in
`StanleyConj.JackRodrigues` assumes equation (14) for the given shape.
The proof of Theorem 2 in `StanleyConj.JackIntegrality` is independent
of that assumption.

## Verification

`lake build StanleyConj.JackIntegrality StanleyConj.JackRodrigues`
and `lake build` passed. The strict report from `scripts/sorry_report.py`
classified all 13 existing admissions in the library. The `#print axioms` and `#sorry_deps` checks covered the 24
highlighted results from `macPair_is_polynomial` through `jackPair_integral`
plus the sorted-shape identity and the partition specialization.
All 26 have no transitive admissions and use only `propext`,
`Classical.choice` and `Quot.sound`. The checks used the command
from `tools/SorryDeps.lean` with the two imports above.

`bash scripts/audit.sh`, `bash tools/check_layers.sh` and
`git diff --check origin/main` passed. No new admissions are present.

## Proposed catalog entries

After merge, pin the declaration links in `RESULTS.md` to the reviewed
commit on `main`. The table above gives the declarations and modules.

- Knop–Sahi Theorem 5.1 for compositions and Theorem 1.1 for augmented monomials.
- Lapointe–Vinet Theorem 2 and integrality of the Jack pairing and the Macdonald coefficient for all triples.
- Rational polynomiality in the Ben Dali–D'Adderio parameters and the Jack specialization.
  The nonnegativity claims remain open in general.

The next step is to review the interpolation normalization and the
order of the deductions in Theorems 4.10 and 5.1 in the draft PR.
