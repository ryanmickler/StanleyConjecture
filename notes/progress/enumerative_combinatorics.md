# Classical Littlewood–Richardson coefficients in StanleyConj

The goal of `codex/stanley-ec-integration` is to use Axiom Math’s
[EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics/tree/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa)
for classical Schur coefficients and tableaux and remove two admissions
from the proof of Stanley 8.5. The branch starts at `a81c246` and includes
the shifted Jack and Ben Dali–D’Adderio hook results through `bea58f3` and the API guide at `7d4544d` on `main`.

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

## The coefficient fields of the Jack and Macdonald functions

Commit `de982e4aae0a8b5cff8e10520af015acb590e18a` adds
[`StanleyConj.SymFunComparison`](../../StanleyConj/SymFunComparison.lean).
We keep `SymFun F` as the polynomial ring in power sums. For every field
of characteristic zero, `SymFun.seriesEquiv F` is an algebra isomorphism
from that ring to `EnumerativeCombinatorics.symmetricFunctions F`.
`SymFun.seriesEquiv_rat` identifies its rational specialization with
`SymFun.powerSumEquiv`. No parameter or integral normalization changes.

`SymFun.map_hallInner` shows that the Hall pairing of a symmetric series
with a second series commutes with a change of coefficients. Each Gram
matrix is invertible over the original ring, and the degree bound on the
first series makes the sum finite. Thus Stanley, Proposition 7.9.3, (7.34),
p. 306, extends from ℚ to the parameter fields.
`SymFun.hallInner_seriesEquiv` identifies the Hall forms.
`SymFun.coeff_seriesEquiv_symm` extracts each coefficient by pairing
with the corresponding power sum and dividing by its norm. This proves
injectivity. Newton's identities give all complete functions in the image.
These generate by [Stanley, Corollary 7.6.2, p. 297](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Omega/Involution.lean#L198-L205).
Jacobi–Trudi with empty inner shape gives `SymFun.seriesEquiv_schur`.

```lean
import StanleyConj.SymFunComparison
import StanleyConj.Jack
import StanleyConj.Macdonald

#check SymFun.seriesEquiv (RatFunc ℚ)
#check SymFun.seriesEquiv QQt
#check (SymFun.seriesEquiv QQt).symm
```

## Smoothness, the canonical diagram and the hook theorem

Commit `38dd785d40711de1f14b3f7d69475e65c4eb70c1` replaces the two
Gutschwager admissions. In `StanleyConj.SmoothHornDilation` the declaration
`UnionCorr.StanleySmooth.Horn.gutschwager2011_sec_2_conjugation`
uses `SchurFacts.lrCoeff_transpose`. In `StanleyConj.SmoothHornInduction`
the declaration `UnionCorr.StanleySmooth.Horn.gutschwager2011_lem_3_1_row_union`
uses the pattern injection on the three transposes. The same file deduces
integrality from the LR tableau count. These steps have no admissions.

For `StanleyConj.HoneycombProduct`, uniqueness of the LR tableau now suffices
as the hypothesis of `UnionCorr.StanleySmooth.Honeycomb.honeycomb_formula_of_unique_tableau`.
It gives the same diagram as `honeycomb_formula`. Its calculation uses the
three boundary partitions. The theorem does not extract binary cuts from
the entries of a supplied tableau. In `StanleyConj.HoneycombCuts`,
`UnionCorr.StanleySmooth.Honeycomb.Split.bounds` uses the pattern injection
in both orders.

The upstream definitions import Mathlib. The compatibility changes at
`1d3f618` and `a025c78` specify the intended algebra and scalar actions in
the geometric proofs. In particular the local instance in
`StanleyConj.UnionFKLocalRestriction` uses the module action of the ring on
itself. In the [merge of the hook theorem](https://github.com/ryanmickler/StanleyConjecture/pull/20)
at `9253481` on this branch, `StanleyConj.Hook21Schur` uses
`lrCoeff_eq_hallForm` before the Pieri calculation.

## Integration checks on 12 December 2026

`lake exe cache get` and `lake build StanleyConj.SchurLittlewoodRichardson`
passed. `lake env leanchecker -v StanleyConj.SchurComparison StanleyConj.SchurLittlewoodRichardson StanleyConj.SchurFacts`
replayed all three modules. `#print axioms` and the `#sorry_deps` command
from [`tools/SorryDeps.lean`](../../tools/SorryDeps.lean) found only
`propext`, `Classical.choice` and `Quot.sound` and no admissions in
the comparisons and LR results above.

At `658aa813e46fe5e080885442c2c55010e675bbf0`, the code includes all four
merged PRs [#22](https://github.com/ryanmickler/StanleyConjecture/pull/22),
[#24](https://github.com/ryanmickler/StanleyConjecture/pull/24),
[#26](https://github.com/ryanmickler/StanleyConjecture/pull/26) and
[#20](https://github.com/ryanmickler/StanleyConjecture/pull/20), plus the
[API index](https://github.com/ryanmickler/StanleyConjecture/pull/25).
This effort owns the package pins, the two Schur comparison modules, the
LR callers and compatibility changes, the proof status in the reader guides
and API index, and the dependency snapshot.

- `lake build` completed all 9,526 jobs. `lake env leanchecker -v` replayed
  all 53 changed component modules in three batches.
- `scripts/audit.sh` found no user-declared axioms or absolute local paths.
  `tools/check_layers.sh` found zero offending imports. The strict report
  `python3 scripts/sorry_report.py --strict` classified 20 direct admissions,
  17 external and three published with a local argument. This removes two
  from the 22 on the integrated base, which includes the three shifted Jack inputs.
- `lake env lean scripts/Highlights.lean > highlights.out` and
  `diff -u scripts/highlights.expected highlights.out` passed for 170 entries.
  Ten existing entries lose precisely the two Gutschwager dependencies.
  Six new entries have no admissions. The new tableau formulation of the
  canonical diagram has the same six inputs as the original product.
- `#print axioms` and `#sorry_deps` also checked the two Gutschwager
  declarations, `UnionCorr.StanleySmooth.Horn.FixedSplit.coeff_bounds`,
  `UnionCorr.StanleySmooth.Honeycomb.Cuts.positive` and the final products.
  The coefficient bound and cut positivity have no admissions.
  All 103 distinct Lean names in `scripts/docs_index.html` passed `#check`.

## Verification over the parameter fields

`lake build StanleyConj.SymFunComparison` and `lake build` passed at
`de982e4`. The kernel replay `lake env leanchecker -v StanleyConj.SymFunComparison`
passed. Lean elaborated the equivalence over `RatFunc ℚ` and `QQt` and
checked a round trip in each field. The 18 public declarations in the
module have no transitive admissions. `#print axioms` and `#sorry_deps`
reported only `propext`, `Classical.choice` and `Quot.sound`.

After integrating [#27](https://github.com/ryanmickler/StanleyConjecture/pull/27)
and [#29](https://github.com/ryanmickler/StanleyConjecture/pull/29) through
`284fafc`, the full build passed all 9,544 jobs. The audit and layer checks
passed. `python3 scripts/sorry_report.py --strict` on the build log classified
21 direct admissions, 18 external and three published with a local argument.
`lake env lean scripts/Highlights.lean` reproduced all 184 entries in
`scripts/highlights.expected`. Twelve results from the integrated base
lose exactly the two Gutschwager dependencies. These include
`ShiftedJack.Incidence.simultaneous` and the
[shifted strong Stanley theorem](shifted_strong_stanley.md#published-inputs).
We also checked their six and eight transitive admissions respectively
with `#sorry_deps`. The shifted theorem adds Molev and Lassalle to the
six ordinary inputs. `lake env leanchecker -v StanleyConj.ShiftedStrongStanley`
passed.

## Integration with the documentation branches

The integration at `93a1bf2` includes #29 and the README layout from #30.
The [smoothness guide](../smoothness_horn_resolvent.md) uses the same
reference to the published inputs as #16. The [API builder](../../scripts/build_docs.py)
routes the eight direct EnumerativeCombinatorics imports to their Lean
sources at the revision in `lake-manifest.json`. It checks that each
file exists in the package before writing its redirect. The Mathlib
documentation only covers the other imports.

After building the library, run `python3 scripts/build_docs.py` with
the pinned doc-gen4 binary and a new output directory. Check the
redirect for `docs/EnumerativeCombinatorics/Definitions.html` against
the package revision. The guide links to the updated proof reports
and can be combined with the [expanded index in #31](https://github.com/ryanmickler/StanleyConjecture/pull/31).

## Handoff

The [six remaining inputs](smoothness_clifford.md#remaining-admissions)
are Haiman’s two theorems, Stacks 00TS, Fulton’s Horn criterion,
Belkale’s flag sections and Knutson–Tao–Woodward’s stretching theorem.
The linked list gives their full names and sources. All are external.
They occur in (S), both forms of 8.5, the canonical diagram and the
[Ben Dali–D’Adderio hook proof](bdd_hook21.md#proof-dependencies-and-checks).
The independent Jack hook proof still uses nine admissions. There are
no new admissions or unresolved hypotheses from the comparison.

Review the input order, the reversed output gaps in the pattern count,
and the use of the size bound for the common rank. For a later upgrade
of EnumerativeCombinatorics, rerun the proof snapshot against the pinned
Mathlib version.
