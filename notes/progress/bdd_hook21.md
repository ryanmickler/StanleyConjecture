# BDD for the hook input

**12 December 2026 · `codex/bdd-hook21` · Lean through `053c9c8ea46affa28cef1d26b80c68d9a6909a4a`**

The goal is [Ben Dali and D'Adderio, *Macdonald characters from a new
formula for Macdonald polynomials*, arXiv:2404.03904v2, Conjecture 3,
p. 19](https://arxiv.org/pdf/2404.03904v2#page=19) for pairs of inputs
$\mu,(2,1^k)$, all $k\ge0$ and every output $\lambda$. Equations (35)–(36)
on p. 18 set $q=1+\alpha\gamma$ and $t=1+\gamma$. Each integral form
is divided by $(1-t)^{|\rho|}$. The general-triple investigation on
`codex/stanley-83` is paused.

**Proved in Lean up to three cited results.** Import
[`StanleyConj.Hook21BddTarget`](../../StanleyConj/Hook21BddTarget.lean)
for `UnionCorr.Zeta.bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_nu_eq_2_1k_holds`.
The [input exchange](../../StanleyConj/Hook21BddTarget.lean#L83) is
`UnionCorr.Zeta.bddNonneg_hook21_first`. Neither theorem takes a window
or cone hypothesis. The [Pieri calculation](../hook_family/double_pieri.md) uses the
hook size as its parameter, so its $k$ is Lean's `k + 2`. The
[proof map](../hook_family/hook_family_nonnegativity.md#lean-proof-map) lists the lattice steps.

## Comparing the two proofs

The [comparison guide](../hook_family/examples.md) follows the same
triple through the Macdonald normalization and Jack specialization.
It includes a six-hook coefficient table, the five cases, a proof
diagram and a three-column count. The two-plane calculation explains
why multidegree additivity alone cannot establish the higher signs.
The independent Jack proof uses five admissions, all at higher
multiplicity: two external results and three with local arguments.
The [source list](../hook_family/examples.md#published-inputs-of-the-independent-jack-proof)
identifies all five. The [combined proof](hook_proof_and_00ts.md) uses none.
The general specialization theorem
`SymFun.bddPair_polynomial_with_jack_specialization` uses no admissions.

At `7292249` the branch incorporates main through #24. The documentation
pass revises module introductions and docstrings in `BddNonneg`,
`Hook21Target`, `ZetaTarget` and the BDD modules for the window,
residues, labels, partition, balance, cone calculation and family theorem.
Comparison with `48dbb74` confirms that all ten Lean files are identical
outside documentation. The proof statements and dependencies are unchanged.

The final `lake build` and `lake env leanchecker -v` replay on the ten
edited modules passed. The 22 BDD dependency checks reproduced their
previous output. Twelve further `#print axioms` and `#sorry_deps` checks
cover the two Jack endpoints, the Pieri cases, the specialization,
the binomial and cone calculations and the two Macdonald reductions.
Lean's `ring` tactic checked the six-hook expansion and the two-plane
numerator in temporary examples. The geometric illustration remains
a written calculation. The audit, layer check, strict admission report
and highlights comparison passed again.

GitHub's Markdown preview preserved all 759 expressions in the three
hook guides and the first 37 in `HIGHLIGHTS.md` through the six-hook
example. The check used `source_math` and `compare` from
`scripts/check_markdown_math.py` at `b8ee4da` on the output of
`gh api markdown` in GFM mode. It checks the TeX supplied to the
browser. It does not evaluate the client-side math or diagram layout.

## Owned files and verified interfaces

The first set of results is at `baaa2b0582638ee5a1637be96c295af0e56cdb83`.
The generating function and interpolation results are at
`25f3b28b793fe89fe113a9306647d1bf8002f251`. The support and edge results are at
`297b6638ed0e30271be90d11107f7d0e391d690b` after integration of main at
`423f42d`. The rational sums, projection and matched power series are at
`0ea84f668ebdb09d95822ac8cd860953c5a32344`. The physical graph theorem is
at `d3e0367d9c75975e52c5ac909e7394acf794d696`. After the integration at
`328c68b`, the integral minima and the rational support theorems are at
`7f85a4251a0695bf0844356df7b1fb38a90466ff`. The rational hook minimizer and both
cost identities are at `adf5a8eea1de5e5d0a79c2b387d6ba0a2cb0d5d5`.
The finite rational expansion is at `ec11f507148fe26b429c17f8804678258bddfd03`.
The final proof commit `053c9c8` adds the balance lemma and the family theorem.
The only edits to existing
Lean modules generalize `UnionCorr.Hook21Mac.sum_rho` to an additive
commutative monoid and include the new modules in `StanleyConj.lean`.
The two linked notes and this check-in accompany the code. The result
also appears in `README.md`, `HIGHLIGHTS.md`, `RESULTS.md`,
`formalization.yaml` and the checked `scripts/Highlights.lean` list.

| Import under `StanleyConj` | Result and scope |
| --- | --- |
| `BddNonneg` | `SymFun.BddNonneg.diagram` normalizes every hook of a Stanley diagram. |
| `BddSmallMultiplicity` | `UnionCorr.StanleySmooth.bddNonneg_of_lrCoeff_zero_or_one` proves the BDD sign for arbitrary inputs at Schur multiplicity zero or one. |
| `Hook21Schur` | `UnionCorr.Hook21.one_lt_lrCoeff_hook21_iff` identifies the multiplicities above one as the vertical strips in at least three columns. |
| `Hook21BddPieri`, `Hook21BddRows`, `Hook21BddSquare`, `Hook21BddResidue` | `UnionCorr.Hook21Mac.PieriResidue_holds` and `UnionCorr.Hook21Mac.macPair_hook21_eq_window` prove the residue identity and the full physical product on the L-shaped triples. |
| `Hook21BddExterior` | `UnionCorr.Zeta.exteriorObserverCount_add_window` counts the ordinary hooks with the separate observer convention of `MacLink`. |
| `Hook21Bdd` | `UnionCorr.Zeta.bddNonneg_hook21_of_not_lShaped` proves the remaining shapes. `UnionCorr.Zeta.bdd_hook21_iff_pieri` gives a direct equivalent sign question. `UnionCorr.Zeta.bdd_hook21_of_window` requires only the window sign. |
| `Hook21BddPath`, `Hook21BddEndpoint` | `UnionCorr.Zeta.HookFan.Path.identities`, `cover_iff` and `single_coefficient` prove (5), the exact cover interval and the cancellation starting from (8) for integer demands. |
| `Hook21BddSeries` | `UnionCorr.Zeta.HookFan.Path.fullPath_series` proves (6) coefficientwise after clearing the denominator. `UnionCorr.Zeta.HookFan.Path.fullPath_single_coefficient` computes the corrected coefficient directly from the full path. The family theorem uses neither. |
| `Hook21BddSupport` | `UnionCorr.Zeta.HookFan.Path.fullPath_unique` proves uniqueness after clearing the denominator on arrays of Laurent series with the demand and degree bounds. The family theorem does not use it, and `Hook21BddTarget` does not import this module. |
| `Hook21BddEdges` | `UnionCorr.Zeta.HookFan.Path.fullSeries_mul_edges` and `UnionCorr.Zeta.HookFan.Path.weightedCoefficient_eq` compute the individual vertex factors after multiplying by the edge denominator and taking the endpoint differences. |
| `Hook21BddConstantTerm` | `UnionCorr.Zeta.HookFan.weightedIntegrand_split` gives the rational decomposition of (7) over a field. `UnionCorr.Zeta.HookFan.pathSeries_split` identifies the corrected constant at the physical dictionary. The family theorem uses neither. |
| `Hook21BddTotal`, `Hook21BddProject` | `UnionCorr.Zeta.HookFan.HasTotal.unique` and `UnionCorr.Zeta.HookFan.HasTotal.project_eq` prove uniqueness of rational sums and invariance under affine projection with finite contributing fibers. |
| `Hook21BddEqualDegree`, `Hook21BddDegreeTotal`, `Hook21BddFiber` | `UnionCorr.Zeta.HookFan.Degree.matched_value` evaluates the series of matched coefficients by partial fractions. `UnionCorr.Zeta.HookFan.vertexArray_value` determines any rational sum of the weighted vertex array. |
| `Hook21BddCoordinates`, `Hook21BddOrder`, `Hook21BddEndpointTotal` | `UnionCorr.Zeta.HookFan.Lattice.endpoint_total` proves (7) for the endpoint array with a rational sum. The two preceding modules implement the edge differences and their order. |
| `Hook21BddExact`, `Hook21BddPivot` | `UnionCorr.Zeta.HookFan.Lattice.covers_total`, `UnionCorr.Zeta.HookFan.Lattice.even_total` and `UnionCorr.Zeta.HookFan.Lattice.pivot_total` sum the covers and both corrections. |
| `Hook21BddGraph`, `Hook21BddPhysical` | `UnionCorr.Zeta.HookFan.Lattice.graph_total` and `UnionCorr.Zeta.HookFan.physicalGraph_total` determine any rational sum of (4), first over a field and then at the physical parameters. |
| `Hook21BddCosts`, `Hook21BddGreedy` | `UnionCorr.Zeta.HookFan.Path.pivot_lower`, `pivot_first` and `greedy` bound the two costs after removing pivots and construct a minimum integer edge cover. |
| `Hook21BddFeasible`, `Hook21BddGenerators`, `Hook21BddAttain`, `Hook21BddLift` | `UnionCorr.Zeta.HookFan.Lattice.Feasible.bounds`, `attain` and `exists_lift` give the simultaneous integral minima for an arbitrary projected demand. |
| `Hook21BddObjective`, `Hook21BddOptimal` | `UnionCorr.Zeta.HookFan.Subdivision.exists_optimal`, `Optimal.unique`, `Optimal.independent` and `Optimal.restrict` prove the existence, uniqueness and support properties of the rational minimizer. |
| `Hook21BddRational`, `Hook21BddChoice` | `UnionCorr.Zeta.HookFan.Lattice.minimizing` gives a representation of every rational hook demand. `UnionCorr.Zeta.HookFan.Lattice.minimizing_costs` proves its two costs for integral demands. |
| `Hook21BddFan`, `Hook21BddLabels` | `UnionCorr.Zeta.HookFan.PMacF_eq_pathSeries` proves (3) in ordinary signs. `UnionCorr.Zeta.HookFan.ConeSum.nonneg` and `UnionCorr.Zeta.HookFan.window_of_expansion` prove the finite sign step. `UnionCorr.Zeta.HookFan.bdd_hook21_of_expansion` takes the expansion as input. |
| `Hook21BddSupportSpace`, `Hook21BddCells`, `Hook21BddCut` | `UnionCorr.Zeta.HookFan.Subdivision.exists_assigned`, `Assigned.unique`, `Generic.card` and `cut_insert` assign boundaries to full cells and describe clearing a ray. |
| `Hook21BddRealization`, `Hook21BddPieces`, `Hook21BddMonomial` | `UnionCorr.Zeta.HookFan.Lattice.Realizes.evaluate`, `unique_piece`, `finite_piece` and `lift_exponents` prove that every term has the required integral exponents and the representative set is finite. |
| `Hook21BddConeTotal`, `Hook21BddPartition` | `UnionCorr.Zeta.HookFan.Lattice.portion_total` sums a cone. `UnionCorr.Zeta.HookFan.Lattice.pathSeries_expansion` proves the rational identity on all L-shaped triples. |
| `Hook21BddExchange`, `Hook21BddExclusions`, `Hook21BddPivotExchange` | `UnionCorr.Zeta.HookFan.Lattice.Balance.Valid.swap`, the four edge exclusions, `Valid.no_pivot` and `Valid.missing_even` restrict the possible labels. |
| `Hook21BddRank`, `Hook21BddMatching`, `Hook21BddBalance` | `UnionCorr.Zeta.HookFan.Lattice.Balance.positive_card` and `negative_card` give both upper bounds. `UnionCorr.Zeta.HookFan.Lattice.signCounts_holds` proves equality on full supports. |
| `Hook21BddTarget` | `UnionCorr.Zeta.HookFan.WindowExpansion_holds` proves the expansion. `UnionCorr.Zeta.BddHook21Window_holds` and `UnionCorr.Zeta.bddNonneg_hook21_of_lShaped` prove the higher-multiplicity case. The family theorem combines this with the zero and one cases. |

The main reduction uses the combined product `outsideProduct` in equation
(4) of the Pieri calculation. It directly selects the top box in each
component. It does not establish the separate reassignment of hooks
in `UnionCorr.Zeta.MacLink` and does not need that statement.

## Proof dependencies and checks

`lake build` passed (9,356 jobs). `lake env leanchecker -v` passed on all
55 affected component modules in batches. `scripts/audit.sh`, `tools/check_layers.sh`
and `python3 scripts/sorry_report.py --strict` passed. The inventory has
19 direct admissions, unchanged, and the layer check found zero offending
imports. `lake env lean scripts/Highlights.lean` matched `scripts/highlights.expected`.
The extra `#print axioms` and `#sorry_deps` checks used the command from
`tools/SorryDeps.lean` on 119 declarations across the proof batches.
Two additional Lean examples unfolded the result to the explicit
`MvPolynomial (Fin 2) ℕ` witness for each input order.

The Schur count, direct Pieri calculation, normalized products, path
identities, rational expansion, balance lemma and L-shaped theorem use only
`propext`, `Classical.choice` and `Quot.sound`. The geometric small-multiplicity
argument and both orders of the full Macdonald hook theorem depend on three
[external results](../../HIGHLIGHTS.md#stanleys-conjecture-85). The strict report
classifies each as cited.

- `UnionCorr.haiman2001_theorem_2_monomial_fibre`
- `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`
- `UnionCorr.StanleySmooth.Horn.Flags.belkale_0511664v1_sec_3_5_sections`

The [classical LR integration](enumerative_combinatorics.md) proves both
Gutschwager statements used in the original verification above. The
[hive and puzzle proofs](../hive_library/hives_and_puzzles.md) replace two further
inputs, the Horn criterion and the stretching theorem.

## Handoff

The hook proof has no remaining local hypotheses. [PR #20](https://github.com/ryanmickler/StanleyConjecture/pull/20)
includes the two headline results from #22. The README and results catalog
distinguished the five cited BDD inputs at that time from the eight admissions of the
earlier Jack proof. The highlight checks include the expansion, higher
multiplicities and the full BDD theorem. The next step is review and CI.
Arbitrary non-hook inputs are outside this effort.
