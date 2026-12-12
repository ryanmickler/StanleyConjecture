# BDD for the hook input

**12 December 2026 · `codex/bdd-hook21` · Lean through `297b6638ed0e30271be90d11107f7d0e391d690b`**

The goal is [Ben Dali and D'Adderio, *Macdonald characters from a new
formula for Macdonald polynomials*, arXiv:2404.03904v2, Conjecture 3,
p. 19](https://arxiv.org/pdf/2404.03904v2#page=19) for pairs of inputs
$\mu,(2,1^k)$, all $k\ge0$ and every output $\lambda$. Equations (35)–(36)
on p. 18 set $q=1+\alpha\gamma$ and $t=1+\gamma$. Each integral form
is divided by $(1-t)^{|\rho|}$. The general-triple investigation on
`codex/stanley-83` is paused.

**The full hook claim remains open in Lean.** Its [written proof](../bdd_hook_fan.md)
uses a finite expansion of the path series. The remaining Lean statement
is `UnionCorr.Zeta.HookFan.WindowExpansion` in
[`StanleyConj.Hook21BddLabels`](../../StanleyConj/Hook21BddLabels.lean).
It is an explicit hypothesis, with no admission. The [Pieri calculation](../bdd_hook.md)
uses the hook size as its parameter, so its $k$ is Lean's `k + 2`.

## Owned files and verified interfaces

The first set of results is at `baaa2b0582638ee5a1637be96c295af0e56cdb83`.
The generating function and interpolation results are at
`25f3b28b793fe89fe113a9306647d1bf8002f251`. The last Lean commit adds
the support and edge calculations after integration of main at `423f42d`. The only edits to existing
Lean modules generalize `UnionCorr.Hook21Mac.sum_rho` to an additive
commutative monoid and include the new modules in `StanleyConj.lean`.
The two linked notes and this check-in accompany the code.

| Import under `StanleyConj` | Result and scope |
| --- | --- |
| `BddNonneg` | `SymFun.BddNonneg.diagram` normalizes every hook of a Stanley diagram. |
| `BddSmallMultiplicity` | `UnionCorr.StanleySmooth.bddNonneg_of_lrCoeff_zero_or_one` proves the BDD sign for arbitrary inputs at Schur multiplicity zero or one. |
| `Hook21Schur` | `UnionCorr.Hook21.one_lt_lrCoeff_hook21_iff` identifies the multiplicities above one as the vertical strips in at least three columns. |
| `Hook21BddPieri`, `Hook21BddRows`, `Hook21BddSquare`, `Hook21BddResidue` | `UnionCorr.Hook21Mac.PieriResidue_holds` and `UnionCorr.Hook21Mac.macPair_hook21_eq_window` prove the residue identity and the full physical product on the L-shaped triples. |
| `Hook21BddExterior` | `UnionCorr.Zeta.exteriorObserverCount_add_window` counts the ordinary hooks with the separate observer convention of `MacLink`. |
| `Hook21Bdd` | `UnionCorr.Zeta.bddNonneg_hook21_of_not_lShaped` proves the remaining shapes. `UnionCorr.Zeta.bdd_hook21_iff_pieri` gives a direct equivalent sign question. `UnionCorr.Zeta.bdd_hook21_of_window` requires only the window sign. |
| `Hook21BddPath`, `Hook21BddEndpoint` | `UnionCorr.Zeta.HookFan.Path.identities`, `cover_iff` and `single_coefficient` prove (5), the exact cover interval and the cancellation starting from (8) for integer demands. |
| `Hook21BddSeries` | `UnionCorr.Zeta.HookFan.Path.fullPath_series` proves (6) coefficientwise after clearing the denominator. `UnionCorr.Zeta.HookFan.Path.fullPath_single_coefficient` computes the corrected coefficient directly from the full path. |
| `Hook21BddSupport` | `UnionCorr.Zeta.HookFan.Path.fullPath_unique` proves uniqueness after clearing the denominator on arrays of Laurent series with the demand and degree bounds. |
| `Hook21BddEdges` | `UnionCorr.Zeta.HookFan.Path.fullSeries_mul_edges` and `UnionCorr.Zeta.HookFan.Path.weightedCoefficient_eq` compute the individual vertex factors after multiplying by the edge denominator and taking the endpoint differences. |
| `Hook21BddConstantTerm` | `UnionCorr.Zeta.HookFan.weightedIntegrand_split` gives the rational decomposition of (7) over a field. `UnionCorr.Zeta.HookFan.pathSeries_split` identifies the corrected constant at the physical dictionary. |
| `Hook21BddFan`, `Hook21BddLabels` | `UnionCorr.Zeta.HookFan.PMacF_eq_pathSeries` proves (3) in ordinary signs. `UnionCorr.Zeta.HookFan.ConeSum.nonneg` and `UnionCorr.Zeta.HookFan.window_of_expansion` prove the finite sign step. `UnionCorr.Zeta.HookFan.bdd_hook21_of_expansion` takes the expansion as input. |

The main reduction uses the combined product `outsideProduct` in equation
(4) of the Pieri calculation. It directly selects the top box in each
component. It does not establish the separate reassignment of hooks
in `UnionCorr.Zeta.MacLink` and does not need that statement.

## Proof dependencies and checks

`lake build` passed (9,315 jobs). `lake env leanchecker -v` passed on all
18 affected component modules. `scripts/audit.sh`, `tools/check_layers.sh`
and `python3 scripts/sorry_report.py --strict` passed. The inventory has
19 direct admissions, unchanged, and the layer check found zero offending
imports. `lake env lean scripts/Highlights.lean` matched `scripts/highlights.expected`.
The extra `#print axioms` and `#sorry_deps` checks used the command from
`tools/SorryDeps.lean` on 41 declarations, including those above.

The Schur count, direct Pieri calculation, normalized products, path
identities, rational decomposition, finite cone sign and L-shaped implication use only
`propext`, `Classical.choice` and `Quot.sound`. The geometric small-multiplicity
argument and the combined hook reductions depend on eight existing
external results. The strict report classifies each as cited.

- `UnionCorr.haiman2001_theorem_2_monomial_fibre`
- `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`
- `UnionCorr.WGA.stacks_00ts_lem_part_1_imp_4_smooth_principal_open_of_regular_local_holds`
- `UnionCorr.StanleySmooth.Horn.fulton2000_thm_11_12_horn`
- `UnionCorr.StanleySmooth.Horn.Flags.belkale_0511664v1_sec_3_5_sections`
- `UnionCorr.StanleySmooth.Horn.gutschwager2011_lem_3_1_row_union`
- `UnionCorr.StanleySmooth.Horn.gutschwager2011_sec_2_conjugation`
- `UnionCorr.StanleySmooth.Horn.knutson_tao_woodward2004_sec_6_1_stretch`

## Next proof work

1. Prove the [equal-degree summation](../bdd_hook_fan.md#a-coefficientwise-comparison)
   before physical substitution. The full-path array is uniquely determined
   on its support. After multiplication by the edge factors, equal totals
   on the two sides select the desired coefficients. The open step is to
   sum these products of one-variable coefficients and connect the result
   to the rational split, including the exact-cover corrections.
2. Construct the common minimizing subdivision, prove the two sign
   counts, and use half-open representatives to sum its disjoint
   pieces. These are Sections 4–6 of the fan argument.
3. Package the resulting equality as `ConeSum` for `physicalLabel` and
   `pathSeries`. Apply `bdd_hook21_of_expansion` to prove the hook statement.
