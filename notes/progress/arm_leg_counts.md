# Canonical Stanley diagram and hook counts

[PR #12](https://github.com/ryanmickler/StanleyConjecture/pull/12) merged
at `423f42d61ea3d4190967838ed87b3b843b70407f`. It gives a weight-zero
diagram for the Jack and Macdonald integral pairings at every triple of
Schur multiplicity one.
Import `StanleyConj.HoneycombCuts` for
`UnionCorr.StanleySmooth.Honeycomb.honeycomb_formula` and
`UnionCorr.StanleySmooth.Honeycomb.Cuts.diagram_eq`. The second theorem
identifies the same labelled diagram for every valid decomposition.
The [eight inherited admissions](#transitive-admissions) are all cited inputs.
No further Littlewood–Richardson coefficients enter the calculation.

**12 December 2026.** On `codex/stanley-arm-leg`, proof commit
`7b6c8b8be7704658bb1de3880131cf4c306a1005` determines every effective
upper and lower count from the three partitions at Schur multiplicity one.
The [calculation](../stanley_arm_leg_counts.md) uses monomial Gram matrices
and finite polynomial divisions. It applies to common Jack and Macdonald
diagrams. The Jack identity alone is outside the uniqueness claim.

## Integration with main

Commit `21605f20030980548f8319072e375ad1be0ff5ec` uses
`UnionCorr.StanleySmooth.Horn.onUnion_of_one` and
`UnionCorr.StanleySmooth.Horn.FixedSplit.coeff_bounds` from the smoothness
simplification in [#9](https://github.com/ryanmickler/StanleyConjecture/pull/9).
The branch includes `main` through `28375a8`. The binary diagram theorem
and the hypotheses of Statement (S) are unchanged.

- `lake build` completed all 9,298 jobs. The three Lean examples in the
  [proof guide](../stanley_honeycomb_proof.md#what-the-theorem-says) elaborated.
- `#print axioms` and `#sorry_deps` checked the five additions to
  `scripts/Highlights.lean`. The necessity theorem has no admissions.
  The canonical count theorem, the product, independence and the count
  criterion depend on exactly the eight cited results of 8.5.
  `lake env lean scripts/Highlights.lean` matched `scripts/highlights.expected`.
  All earlier entries are unchanged.
- `scripts/audit.sh`, `tools/check_layers.sh` and
  `python3 scripts/sorry_report.py --strict` passed. The inventory has
  17 cited results and two published results with our part. There are
  no unclassified declarations or admissions of our own results.
- The Python and Sage example commands below passed on the five documented
  triples, including the mixed class in the highlight. The links from the
  README, results catalog and highlights were checked.

The kernel replay passed for all 30 proof modules in batches of three.

```sh
lake env leanchecker -v StanleyConj.SmoothHornSeparation \
  StanleyConj.SmoothOneHook StanleyConj.SmoothArmLeg
printf '%s\n' StanleyConj/MacAtZero.lean StanleyConj/HookExponent.lean StanleyConj/Honeycomb*.lean \
  | sed -e 's|/|.|' -e 's/\.lean$//' | lake env xargs -n 3 leanchecker -v
```

The README follow-up in [#22](https://github.com/ryanmickler/StanleyConjecture/pull/22)
and [#20](https://github.com/ryanmickler/StanleyConjecture/pull/20) presents 8.5
and the hook case of 8.3 as the two main results. Integration with `a81c246`
preserves the classification from #19. Six of the nine admissions for 8.3
are external and three include arguments from our notes. Both branches
link to the same [written proof](https://github.com/ryanmickler/StanleyConjecture/blob/942bfa0728c0d6f88589ff4398f6d0d99a1acd02/notes/bdd_hook_fan.md)
and [remaining Lean hypothesis](https://github.com/ryanmickler/StanleyConjecture/blob/942bfa0728c0d6f88589ff4398f6d0d99a1acd02/StanleyConj/Hook21BddLabels.lean#L202).
Neither headline theorem depends on that hypothesis. Check the status
of the Macdonald proof again before merging #20.

## Files and results

This effort owns the Gram system extracted from `StanleyConj/MacAtZero.lean`
at `b1985ab2d00ce12c67f585925b9ca979a946a56b`, the two new proof modules,
the import in `StanleyConj.lean`, the entry in `RESULTS.md` and the proof and
progress notes. No existing theorem statement changed.

Import `StanleyConj.SmoothArmLeg` at the proof commit for the following results.

- `UnionCorr.StanleySmooth.countFromTriple` takes only μ, ν, λ, the arm and leg pair and the hook state. `UnionCorr.StanleySmooth.gramP_eq` verifies monic normalization. `UnionCorr.StanleySmooth.removeBinomials_prod` from `StanleyConj.HookExponent` verifies the exponent calculation.
- `UnionCorr.StanleySmooth.armLegCount_eq_of_macPair_eq_value` proves necessity from a diagram realizing the Macdonald pairing. This theorem, the count definition, the Gram comparison and the binomial calculation have no transitive admissions.
- `UnionCorr.StanleySmooth.macPair_eq_value_iff_armLegCount` gives the converse when the Schur coefficient is one.
- `UnionCorr.StanleySmooth.canonical_arm_leg_counts` proves existence and characterizes all weight-zero common diagrams at multiplicity one. The counts combine all three shapes after flipping the output states.

The [calculation](../stanley_arm_leg_counts.md#building-the-polynomial) specifies the
normalizations of Macdonald (1995), I (2.1), VI (1.5), (4.7), (8.1) and (8.3).
The coefficient formula is ours. The optional formal-series derivation in that
note is a written proof. Lean proves the finite division formula.

## Direct calculation on a single tableau

Code commit `b81675c57110ebbd44078d2131a2ed7db22e4aa3` adds
[`scripts/stanley_tableau_hooks.py`](../../scripts/stanley_tableau_hooks.py)
and [`scripts/check_stanley_tableau_hooks.py`](../../scripts/check_stanley_tableau_hooks.py).
The [proof](../stanley_tableau_splits.md) uses the smooth fixed locus to prove
unique decomposition into primitive LR triangles, then interpolates at two
centers and counts pivots at each collision. No additional LR coefficient is
an input or an intermediate calculation. The algorithm assumes the supplied
filling is the unique LR tableau. This argument is a written proof. It adds
no Lean declaration or admission.

`DOT_SAGE=/private/tmp/arm-hook-sage sage -python -B scripts/check_stanley_tableau_hooks.py 10`
passed for all 5,241 unique tableaux through output size ten. The check covers
transposition, the axis formulas, alternate split choices and the product
at q = 2 and t = 3 against an independent calculation over the rationals.

## Rigid honeycomb formula

Commit `6d4d07781532ceb2626a3105c75036e783792240` gives the
[diagram rule](../stanley_honeycomb_formula.md) for a single pair or a
full physical diagram. It starts with one box, takes sums of intersections
at horizontal splits and uses a signed incidence matrix under duality.
The [interval theorem](../stanley_honeycomb_hooks.md) proves the row
filtration identity and shows how the counts vary with the root densities.
The computation uses no interpolation or other LR coefficients.
The written proofs use the smoothness and Lagrangian arguments.
The [Lean proof status](#lean-formalization-of-the-binary-honeycomb-rule)
below refers to the binary calculation.

The implementation consists of `scripts/stanley_honeycomb_pair.py`
and `scripts/stanley_honeycomb_hooks.py`. The check
`sage -python -B scripts/check_stanley_honeycomb_hooks.py 10` passed
for all 5,241 unique tableaux through size ten. It compared the physical
diagrams and single-pair counts with interpolation, checked the full
homogeneous spaces, and reused the interval rule at new densities.
The local audit, layer check and Markdown checks passed.

The signed trace identity enters the Lean proof of the binary rule.
The simultaneous splitting of all root filtrations belongs to the
written proof of the interval theorem.

## Lean formalization of the binary honeycomb rule

The binary diagram theorem was first complete at Lean commit
`9243ac408fbd3e4fdb5b22e01273cb990eb78333` on `codex/stanley-arm-leg`.
Import `StanleyConj.HoneycombCuts`. The earlier commit
`1c22b52c8ca4806a08b8b15bd6ad3ad29be53b3c` reduced both products
to a single lift. The new proof establishes the lift, both products
and independence of the calculation from the cuts and the padding.
This effort owns the `Honeycomb*.lean` modules and the local refinements
to `SmoothHornSeparation.lean`, `SmoothOneHook.lean` and the umbrella import.
The previous smoothness theorem statements are unchanged.

- `UnionCorr.StanleySmooth.Horn.separated_of_obstruction` obtains a separated
  fixed point without assuming a nonisotropic pair. The proof uses
  stability of the sum of the union and fixed-locus ideals.
- `UnionCorr.StanleySmooth.Honeycomb.tree_exists` proves termination for
  every multiplicity-one boundary by a split in one of the two orientations.
- `UnionCorr.StanleySmooth.Honeycomb.armLegCount_lower` and
  `UnionCorr.StanleySmooth.Honeycomb.armLegCount_upper` prove the greedy
  counts over any field. `UnionCorr.StanleySmooth.Honeycomb.diagram_rat`
  identifies the entire physical diagram over ℚ and ℂ.
- `UnionCorr.StanleySmooth.ktcLinear_with_tangent_counts` retains the tangent
  multiplicities in the one-hook argument.
  `UnionCorr.StanleySmooth.Honeycomb.geometric_dual` proves the signed
  transpose identity on the geometric row relations for every hook class.
  `UnionCorr.StanleySmooth.Honeycomb.geometric_split` uses the fixed total
  lower count and a telescoping dimension bound to deduce equality from
  the collision inclusion and nesting.
- `UnionCorr.StanleySmooth.Honeycomb.rowCollision_of_twoCenterLift` proves
  the passage to the monomial point. The bound on row degrees forces the
  corresponding weight bound on the entire tangent by injectivity of the
  row observations. The proof works by polynomial specialization.
- `UnionCorr.StanleySmooth.Honeycomb.join_tangents` assembles two
  tangents into a tangent on the reduced parent union in compatible
  charts. `UnionCorr.StanleySmooth.Honeycomb.shift_tangent` translates
  a tangent to the second center. Both results are free of admissions.
  `UnionCorr.StanleySmooth.Honeycomb.separate_tangents` verifies chart
  compatibility by monic division for all horizontal cuts.
- `UnionCorr.StanleySmooth.Honeycomb.local_polynomial` constructs the two
  local corrections. `UnionCorr.StanleySmooth.Honeycomb.simultaneous_rows`
  uses Bézout's identity to obtain the row equations from
  [§3 of the honeycomb hooks note](../stanley_honeycomb_hooks.md#3-why-a-sum-gives-intersections-of-flags).
  `UnionCorr.StanleySmooth.Honeycomb.weights_of_rows` obtains the
  weights on both chart matrices by two divisions over the dual numbers.
- `UnionCorr.StanleySmooth.Honeycomb.twoCenterLift_holds` proves the
  earlier open input. `UnionCorr.StanleySmooth.Honeycomb.rowCollision_holds`
  proves the required collision inclusion. The conclusion of
  `UnionCorr.StanleySmooth.Honeycomb.honeycomb_formula` is a weight-zero
  physical diagram realizing the norm-cleared Jack and Macdonald
  products for every Schur multiplicity-one triple.
- `UnionCorr.StanleySmooth.Honeycomb.honeycomb_diagram_eq` proves
  equality of the greedy physical diagrams for two trees with arbitrary
  valid padding bounds, using the same ordered list of labelled boxes.
  `UnionCorr.StanleySmooth.Honeycomb.Cuts.diagram_eq` identifies the
  direct calculation on a tree of cuts with the boundary diagram.
  `UnionCorr.StanleySmooth.Honeycomb.Cuts.counts` gives the two counts.
  `UnionCorr.StanleySmooth.Honeycomb.Cuts.common_iff` characterizes all
  common diagrams. Only the root multiplicity is assumed. The cuts and
  the rational evaluation contain no child LR data. The Lean definitions
  use classical choice and noncomputable linear algebra. See the
  [proof outline](../stanley_honeycomb_formula.md#lean-proof-status).

At `9243ac4`, `lake build` completed all 9,269 jobs.
`lake env leanchecker -v` replayed 24 honeycomb modules and the two
refined smoothness modules. `HoneycombCuts` was added and checked
separately. These commands reproduce the two groups.

```sh
lake env leanchecker -v StanleyConj.SmoothOneHook StanleyConj.SmoothHornSeparation \
  $(printf '%s\n' StanleyConj/Honeycomb*.lean | grep -v HoneycombCuts | \
    sed -e 's|/|.|' -e 's/\.lean$//')
lake env leanchecker -v StanleyConj.HoneycombCuts
```

`scripts/audit.sh`, `tools/check_layers.sh`, the strict admission inventory
and the comparison of `lake env lean scripts/Highlights.lean` with the
snapshot all passed. The inventory still contains 19 declarations,
17 cited and two published with our part. No honeycomb module has
a direct admission. `#print axioms` and `#sorry_deps` from
`tools/SorryDeps.lean` found no admissions in the separation lemma,
tangent multiplicity refinement, greedy counts or rational comparison.
The proof of `UnionCorr.StanleySmooth.Honeycomb.Cuts.positive` uses just
the two Gutschwager inputs. The final product, count criterion and
choice independence use the eight published inputs listed below.
No new axiom was introduced.

## Illustrated examples and proof guide

Documentation commit `aff75946a3c48a95cd39018a88057663ac4a51c5` on
`codex/stanley-arm-leg` explains how to draw the canonical diagram and why
the rational equations compute both pairings. The [worked examples](../stanley_honeycomb_examples.md),
[proof companion](../stanley_honeycomb_proof.md), [interactive page](../stanley_honeycomb_explorer.html),
eight figures in `notes/figures/honeycomb/` and
[example checker](../../scripts/check_stanley_honeycomb_examples.py) belong
to this effort. The README, results index and earlier formula notes link
to the guides.

The five triples are the two one-box inputs with outputs (2) and (1,1),
the two inputs (2,1) with outputs (3,3) and (2,2,2), and the inputs
(2,1) and (2,2) with output (3,3,1). The rectangle example includes the
four dual vertices, their two distinct positions and the three summand
hives. Its proof illustration uses output row zero at weight (2,−1).

- `python3 -B scripts/check_stanley_honeycomb_examples.py` passed. The
  checker enumerated the fillings, verified the rectangle hive calculation,
  compared the binary and primitive component spaces, and checked 22
  nonempty hook classes and 46 physical labels against the tables and
  the interactive data.
- `sage -python -B scripts/check_stanley_honeycomb_examples.py --sage`
  passed. The products of the scanned letters agreed with the symbolic
  Jack and Macdonald scalar products in the power sum basis on all five
  triples. A separate Gram–Schmidt calculation at q = 2 and t = 3 also
  gave the five Macdonald values.
- `lake env lean /private/tmp/StanleyHoneycombDocs.lean` passed on the
  three examples copied from the proof companion. The examples import
  `StanleyConj.HoneycombCuts` at `9243ac408fbd3e4fdb5b22e01273cb990eb78333`.
  No Lean source or hypothesis changed. The theorem still uses the
  [eight published inputs](#transitive-admissions). The simultaneous
  interval rule remains a written extension.
- The desktop and phone layouts were inspected in headless Chrome.
  The interaction check selected the five examples, all 22 classes and
  all 46 boxes and exercised the output reversal. Local Markdown links,
  display spacing, inline lengths and SVG parsing passed. So did
  `scripts/audit.sh`, `tools/check_layers.sh`, `python3 scripts/sorry_report.py --strict`
  and `git diff --cached --check`.

### French notation and typeset figures

The guide, explorer and related tableau notes draw row zero at the bottom,
with legs above the box. The scan, stored row lists and numerical hook
assignments are unchanged. The hive still starts at its apex. This pass
also updates the comments on the Python transposition and the Lean
docstrings in `HoneycombBasis`, `HoneycombDiagram` and `HoneycombNesting`.
The proof and its dependencies are unchanged.

The [figure source](../figures/honeycomb/figures.tex) follows Mickler's
vertical Pieri example in `hidden_structure_2/wall_factorization.tex`
and the typography in `gkm/c3.tex` at research commit `0b204e6`.
`python3 scripts/render_stanley_honeycomb.py` generated the eight SVGs.
The same command with `--fonts` and a Python installation with fontTools
embedded two renamed Latin Modern subsets in the HTML reader.

Both example checks above passed again on the same five triples. Local
Chrome checks at 320, 390 and 1040 pixels covered all 22 classes and
46 boxes, testing the vertical order of the boxes, the tableau and hive
entries, the two hook colours, the output reversal and the position of
the output below the bar. Both fonts loaded offline. `lake build` passed
all 9,269 jobs. The audit, layer check, strict admission inventory,
Markdown and SVG checks passed.

The [highlight](../../HIGHLIGHTS.md#the-canonical-stanley-diagram) states
both pairing identities, the rational recursion, the scan order and the
independence theorem. The checker verifies the two mixed-class equations
for the rectangle and its three physical L labels. The README links to
this construction and the existing Petersen sum in the highlights.

## Bounded changes to the tableau

The [tableau formula](../stanley_tableau_rule.md) gives a written proof
for every hook length. At length $h$ only boundary moves of total cost
at most $h$ enter. A determinant bound shows that sufficiently large
tableau slacks can be truncated for fixed row count and hook length.
The argument uses [Pak and Vallejo, §3, Lemma 3.1](https://www.math.ucla.edu/~pak/papers/liri91.pdf#page=5)
and [Knutson, Tao and Woodward v2, §6.1](https://arxiv.org/pdf/math/0107011v2#page=26).
The tableau argument is separate from the Lean proof and does not change
its dependencies. A future formalization would need the tableau model
and the Schur expansion of the change of scalar product.

## Transitive admissions

The product and geometric comparison theorems use the [smoothness and product theorem](smoothness_clifford.md).
The eight published inputs below are inherited. This work adds no admissions.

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

## Earlier canonical count verification and current scope

- `lake build` completed all 9,244 jobs with the pinned Lean and Mathlib v4.33.1.
- `lake env leanchecker -v StanleyConj.HookExponent StanleyConj.MacAtZero StanleyConj.SmoothArmLeg` replayed the three changed proof modules successfully.
- `scripts/audit.sh` found no user-declared axioms or local paths. `tools/check_layers.sh` found no forbidden imports.
- `python3 scripts/sorry_report.py --strict` found the existing 19 declarations, 17 cited and two published with our part. None was unclassified.
- `lake env lean scripts/Highlights.lean` matched `scripts/highlights.expected` exactly.
- `#print axioms` and `#sorry_deps` from `tools/SorryDeps.lean` gave the dependencies above. The only axioms reported beyond `propext`, `Classical.choice` and `Quot.sound` were instances of `sorryAx` from the listed inputs.

The binary rule and the canonical counts are proved under the listed
inputs. There is no open hypothesis about a collision or a two-center
lift. The separate interval theorem for
simultaneously varying root densities and the extraction of primitive
roots from a hive have written proofs. Formalizing those would require
a representation of the root decomposition and its relation to the
binary cuts. The Python implementation is checked separately.
