# Shifted Jack Laurent integrality

**12 December 2026.** The branch `codex/shifted-jack-integrality` starts
from `a81c246` on main. The proof commit is
`3262c0d99fb5112ff7b1300f02e519d258c9ca2a`. This effort owns the nine
`StanleyConj/ShiftedJack*.lean` modules, the new power-sum lemma in
`StanleyConj/JackIntegrality.lean`, the umbrella import, the shifted Jack
section of `HIGHLIGHTS.md` and its proof-dependency checks in `scripts/`.
The goal is to prove integer Laurent polynomiality by interpolation and
independently by Jack characters.

## Results and scope

Import `StanleyConj.ShiftedJackMain`. Fix any family satisfying
`SymFun.IsJackP SymFun.jackAlpha P`. For the product of two integral
shifted Jack functions, `ShiftedJack.pairing P μ ν lam` multiplies the
coefficient in the integral basis by the output norm. This is the
normalization of [Alexandersson–Féray, v1, §4, (4)–(5)](https://arxiv.org/pdf/1912.05203v1#page=3).

| Result | Scope | Cited inputs |
| --- | --- | --- |
| `SymFun.jackJ_powerSumCoeff_integral` | Every ordinary Jack power-sum coefficient is an integer polynomial. | None |
| `ShiftedJack.pairing_of_expansion` | Any finite product expansion gives the same norm-cleared coefficient. | None |
| `ShiftedJack.pairing_laurent_by_interpolation` | Every triple, including empty inputs | Naqvi–Sahi–Sergel |
| `ShiftedJack.pairing_laurent_by_characters` | Every triple, including empty inputs | Ben Dali |
| `ShiftedJack.shiftedJ_mul` and `ShiftedJack.shiftedJ_mul_by_characters` | The actual finite product expansion, independently by each method | None (`shiftedJ_mul`); Ben Dali (`shiftedJ_mul_by_characters`) |
| `ShiftedJack.pairing_eq_jackPair` | Top degree gives the ordinary pairing. | None |
| `ShiftedJack.alexandersson_feray_1912_05203v1_prop_2_integer_strengthening` | For nonempty inputs the exponent of Proposition 2 gives an integer polynomial. | Ben Dali |

The first proof implements the projection in [Mickler, *Congruences*,
v3, §§2.1–2.3](https://arxiv.org/html/2606.17822v3#S2.SS1) by successive
subtractions on a finite monomial lattice. The second uses the
unscaled character structure coefficients. Its exponent bound uses the
positive length of both input indices. The variant
`ShiftedJack.pairing_polynomial_of_interpolation` assumes the rational
polynomial bound of [Alexandersson–Féray, v1, Proposition 2](https://arxiv.org/pdf/1912.05203v1#page=4)
as an explicit hypothesis.

## Admissions and checks

Two direct admissions remain in [ShiftedJackCited.lean](../../StanleyConj/ShiftedJackCited.lean).
Both are external published results.

* `ShiftedJack.naqvi_sahi_sergel_2104_08598v1_thm_c_bar_monomials` gives
  the monomial coefficients and symmetric interpolation characterization.
* `ShiftedJack.ben_dali_2402_14668v2_cor_3_6_character_integrality` gives
  integer character products and the size bound.

The third result in that file,
`ShiftedJack.lassalle_math_0703487v2_sec_3_shift_top_part`, gives the
finite-variable shift with prescribed leading term. It was admitted until
27 December 2026 and is now proved in
[ShiftedJackLassalleProof.lean](../../StanleyConj/ShiftedJackLassalleProof.lean).
The [proof note](../shifted_jack/shifted_strong_stanley.md) outlines the
argument.

The implication proofs `ShiftedJack.pairing_laurent_of_interpolation` and
`ShiftedJack.pairing_laurent_of_character_products` take those inputs in
the form of explicit hypotheses and have no direct or transitive admissions.
The same holds for the two conditional exponent bounds.
The dependency lists above were checked with `#print axioms` and the
`#sorry_deps` command from `tools/SorryDeps.lean`.

The proof and integration files match the local research checkout.
The larger research note and exploratory checks are excluded from this PR.

* `lake build StanleyConj.ShiftedJackMain` and `lake build` passed with the pinned Lean 4.33.1 toolchain.
* `lake env leanchecker` replayed the nine shifted modules and `StanleyConj.JackIntegrality`.
  The `#print axioms` and `#sorry_deps` checks confirmed the disjoint lists of external inputs.
* `bash scripts/audit.sh`, `bash tools/check_layers.sh` and `git diff --check` passed.
  The layer check found zero offending imports.
* `python3 scripts/sorry_report.py --strict` classified all 22 direct admissions.
  All three new entries are cited external results.
* `lake env lean scripts/Highlights.lean` matched `scripts/highlights.expected`.
  Only the new declarations were added to the snapshot.

## Next step

The general positivity assertion of Alexandersson–Féray is still open.
The two results still admitted in `ShiftedJackCited.lean` concern the
coefficient ring of the bar operator (Naqvi–Sahi–Sergel) and the integer
structure coefficients of unscaled characters (Ben Dali).
