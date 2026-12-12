# Classical Littlewood–Richardson coefficients in StanleyConj

The goal of `codex/stanley-ec-integration` is to use Axiom Math’s
[EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics/tree/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa)
for classical Schur coefficients and tableaux and remove two admissions
from the proof of Stanley 8.5. The branch starts at `a81c246` and includes
the documentation updates through `a048580` on `main`.

## Dependency and conventions

Commit `2e7255a949d159e300808083bf64e1100962a376` pins the package at
`21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` in `lakefile.toml` and
`lake-manifest.json`. Upstream uses Lean 4.33.0. We keep Lean and Mathlib
4.33.1 and all nine previous dependency revisions. We import the library
modules that prove the results below. No challenge statements enter the build.

Commit `6d1e43fba97de4d8d0980a1d30b35ca83578b035` owns the comparison,
the shared coefficient and the compatibility changes. In
[`StanleyConj.Schur`](../../StanleyConj/Schur.lean), `lrCoeff μ ν lam`
is definitionally `EnumerativeCombinatorics.lrCoeff lam μ ν`. Use
`rw [lrCoeff_eq_hallForm]` to recover the old power-sum formula.
The Jack and Macdonald functions, their scalar products, and the
argument order of the conjectures are unchanged.

In [`StanleyConj.SchurComparison`](../../StanleyConj/SchurComparison.lean),
`PowType.partitionEquiv` sends the multiplicities of positive parts to
a partition with its degree. The factors in `PowType.zee_partitionEquiv`
agree part by part. In Stanley, *Enumerative Combinatorics*, Vol. 2 (1999),
[Corollary 7.7.2, p. 298](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basis/PowerSum.lean#L308-L313),
the power sums freely generate the rational symmetric functions.
`SymFun.powerSumEquiv` uses this equivalence. Newton’s recurrence identifies
the complete functions. Jacobi–Trudi with empty inner shape gives
`SymFun.toSeries_schur`, and bilinearity on the power sums gives
`SymFun.hallInner_toSeries`. This proves `lrCoeff_eq_hallForm` over ℚ.
The same module identifies dominance at fixed size and the ordinary
hook length on each cell.

[`StanleyConj.SchurLittlewoodRichardson`](../../StanleyConj/SchurLittlewoodRichardson.lean)
uses the following results from the pinned library.

| Lean declaration | Mathematical statement and source in Stanley, Vol. 2 |
| --- | --- |
| `SchurFacts.lrCoeff_eq_card_tableaux` | The coefficient counts tableaux of shape λ/μ and content ν with lattice reverse reading word (Theorem A1.3.3, p. 432). The entry 0 represents the first part of ν. |
| `SchurFacts.lrCoeff_eq_one_iff_unique_tableau` | A count of one is equivalent to a unique element of `SchurFacts.LRTableaux μ ν lam`. |
| `SchurFacts.lrCoeff_transpose` | The Hall isometry sends each Schur function to the one for its transpose (Proposition 7.9.5 and Theorem 7.14.5). |
| `SchurFacts.BZ.lrCoeff_eq_card_patterns` | For matching sizes we use Theorem A1.3.11, p. 437, at any rank at least the output size. This suffices to pad all three partitions. |
| `SchurFacts.lrCoeff_le_of_rowLen_add` | Fix a pattern of a second nonzero triple. Addition of that pattern injects the patterns of the first triple into those of the row sum. All line sums add, the partial sums stay nonnegative and cancellation proves injectivity. |

The last step proves the first inequality of Gutschwager,
[*Generalised Stretched Littlewood-Richardson Coefficients*, v3, Lemma 3.1, p. 4](https://arxiv.org/pdf/0904.4778v3#page=4).
Conjugation gives the second because multiset union of rows adds column lengths.

## Integration checks on 12 December 2026

`lake exe cache get` and `lake build StanleyConj.SchurLittlewoodRichardson`
passed. `lake env leanchecker -v StanleyConj.SchurComparison StanleyConj.SchurLittlewoodRichardson StanleyConj.SchurFacts`
replayed all three modules. `#print axioms` and the `#sorry_deps` command
from [`tools/SorryDeps.lean`](../../tools/SorryDeps.lean) found only
`propext`, `Classical.choice` and `Quot.sound` and no admissions in
the comparisons and LR results above.
