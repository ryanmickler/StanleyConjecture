# Statement (S) and Stanley's Conjecture 8.5

**11 December 2026.** Commit `91c165e78a0bd69ff3a51864e7f3de4ca58ca13f` on
`codex/statement-s-pr` proves the general smoothness statement and its product
consequences up to eight published inputs. This branch includes the merged
[proof of Statement F_K](https://github.com/ryanmickler/StanleyConjecture/pull/7).
The [proof note](../smoothness_horn_resolvent.md) explains the argument and the
scope of the algebraic versions of Lemmas 2, 4 and 5.

## Results and ownership

Import `StanleyConj.SmoothHornFinal` for all five results at this commit.

- `UnionCorr.StanleySmooth.statementS_holds` proves the existing `StatementS` for every triple of Schur multiplicity one. The witness for `KTT.SmoothAtDim` is twice the output size.
- `UnionCorr.StanleySmooth.macdonald_c1_diagram_value_exists_holds` realizes the norm-cleared Macdonald pairing as a Stanley diagram value.
- `UnionCorr.StanleySmooth.stanley1989_conj_8_5_c1_hook_product_holds` proves both clauses of [Stanley (1989), Conjecture 8.5, (58), p. 111](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=36). The integral Jack pairing has one hook per box of the three diagrams. The number of upper hooks and the number of lower hooks each equal the output size.
- `UnionCorr.StanleySmooth.stanley_conj_8_5_macdonald_c1_common_diagram_exists_holds` gives one diagram of weight zero for both pairings.
- `UnionCorr.StanleySmooth.mickler_2401_01582v3_conj_1_5_c1_diagram_exists_holds` proves the equivalent formulation in [Mickler v3, Conjecture 1.5](https://arxiv.org/pdf/2401.01582v3#page=3).

This effort owns `SmoothUnionGraph`, `SmoothTangentCriterion`, the `SmoothHorn*`
modules, the proof note and the corresponding updates to the library import,
result catalog, dependency graph and proof snapshot. The earlier worktree on
`codex/smoothness-clifford` retains the preliminary investigations.

## Remaining admissions

Each final declaration uses these eight published inputs. The first three
come from the [F_K proof](fk.md). No unpublished result is admitted.

- [Haiman v2, Theorem 1 and §5.1](https://arxiv.org/pdf/math/0010246v2#page=57) gives flatness on the ordered chart.
  The admitted declaration is `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`.
- [Haiman v2, Theorem 2 and §3.9, (53), (55)–(56)](https://arxiv.org/pdf/math/0010246v2#page=22) gives the monomial fibre character.
  The admitted declaration is `UnionCorr.haiman2001_theorem_2_monomial_fibre`.
- [Stacks Project, Lemma 10.140.2, (1) ⇒ (4)](https://stacks.math.columbia.edu/tag/00TS) gives a smooth neighborhood at a regular closed point.
  The admitted declaration is `UnionCorr.WGA.stacks_00ts_lem_part_1_imp_4_smooth_principal_open_of_regular_local_holds`.
- [Fulton v3, (10), Theorems 11–12 and (18)](https://arxiv.org/pdf/math/9908012v3#page=14) characterizes Schur positivity by the Horn inequalities.
  The admitted declaration is `UnionCorr.StanleySmooth.Horn.fulton2000_thm_11_12_horn`.
- [Belkale v1, Definition 2.4, (2.2) and §3.5](https://arxiv.org/pdf/math/0511664v1#page=6) gives the sections, the incidence test and diagonal evaluations. The matrix formulation uses [Fulton v3, (21)–(23) and Proposition 3](https://arxiv.org/pdf/math/9908012v3#page=16) for the Schur multiplicity.
  The admitted declaration is `UnionCorr.StanleySmooth.Horn.Flags.belkale_0511664v1_sec_3_5_sections`.
- [Knutson, Tao and Woodward v2, §6.1](https://arxiv.org/pdf/math/0107011v2#page=26) proves preservation of multiplicity one under positive stretching.
  The admitted declaration is `UnionCorr.StanleySmooth.Horn.knutson_tao_woodward2004_sec_6_1_stretch`.
- [Gutschwager v3, §2, p. 3](https://arxiv.org/pdf/0904.4778v3#page=3) records conjugation symmetry as a known identity without proof.
  The admitted declaration is `UnionCorr.StanleySmooth.Horn.gutschwager2011_sec_2_conjugation`.
- [Gutschwager v3, Lemma 3.1](https://arxiv.org/pdf/0904.4778v3#page=4) bounds the coefficient of each positive summand by that of the row union.
  The admitted declaration is `UnionCorr.StanleySmooth.Horn.gutschwager2011_lem_3_1_row_union`.

## Verification and next step

- `lake build` passed all 9,242 jobs. `lake env leanchecker -v StanleyConj` replayed the library successfully.
- `#print axioms` and `#sorry_deps` from `tools/SorryDeps.lean` found exactly the eight inputs above and the standard axioms `propext`, `Classical.choice` and `Quot.sound` in addition to `sorryAx`. The separation, fixed-point decomposition, translation to the origin and étale splitting results use no admissions.
- `scripts/audit.sh`, `tools/check_layers.sh` and `python3 scripts/sorry_report.py --strict` passed. The strict report classifies all 19 library admissions. The output of `lake env lean scripts/Highlights.lean` matches `scripts/highlights.expected`.
- `lake env lean tools/DepGraph.lean` generated the graph and Graphviz `tred` processed it successfully.

No local proof obligation remains for (S). The next step is PR review of
the eight cited statements, in particular the flag conventions in
`SmoothHornSections`, and the CI checks.
