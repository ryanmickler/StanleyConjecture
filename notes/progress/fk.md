# Statement F_K

**12 December 2026.** On `codex/fk-readability`, code commit
`707a9712774da8c59750a129c4dd7b901c84f464` simplifies the
[merged proof](https://github.com/ryanmickler/StanleyConjecture/pull/7)
of multiplicativity for arbitrary finitely supported classes. The source is
`union_correspondence_note.tex` (commit `a0b4982`), Appendix C, Proposition C.2
and Appendix F, Theorem F.2 and Corollary F.3. The [proof guide](../haiman_isospectral_product.md)
gives the two coefficients and the [technical reference](../haiman_isospectral_details.md)
records the affine and character calculations.

## Results and imports

This effort owns the general chart interfaces, ordered resolution, character
calculation and finite-jet comparison in the `Union*` modules, the two notes
above, the [deduction of Claim K](../fk_to_claim_k.md) and the corresponding
blueprint proofs and highlight entries.

- Import `StanleyConj.UnionFKDerivedRestriction` for
  `UnionCorr.coefK_eq_shiftedLR_of_tor_restriction`. At one matching triple,
  the Tor comparison on each resolution chart implies equality with the
  top-degree shifted product coefficient. Empty inputs use the diagonal.
  The proof of F_K now goes through this implication, Claim K at every
  matching triple and Proposition C.2(iii) ⇒ (i). The nested-diagram
  equivalence remains available.
- Import `StanleyConj.UnionFKTheorem` for `UnionCorr.union_correspondence_k_product_eq_macdonald_j_product_holds`.
  At matching sizes, `UnionCorr.coefK_eq_shiftedLR` identifies the geometric and
  shifted product coefficients and `UnionCorr.unionMacAll` gives Claim K without
  an incidence hypothesis. `UnionCorr.offUnionVanish` follows independently from
  vanishing of the derived fibre. An equation with nonzero constant term
  gives both an empty tangent cone and the zero local union ring.
- Import `StanleyConj.UnionFKJetComparison` for
  `UnionCorr.UnionResolutionChart.torEuler_eq_corrRestrK`. It identifies the Tor
  character with the normalized tangent-cone restriction on a resolution chart
  at matching sizes with nonempty inputs, including at collisions.
- Import `StanleyConj.StanleySmoothS` for `UnionCorr.StanleySmooth.onUnion_of_lrCoeff`.
  It takes size equality and a nonzero Schur coefficient. See the
  [density and disjoint-chart interfaces](../haiman_isospectral_product.md#interfaces-for-smoothness).

The same code commit includes the following shared results from
`1c4e3a3a34bcfbb9c0d0d2fbef9d373671be8d69`, all free of admissions.

- `StanleyConj.UnionRelativeKernel` gives `UnionCorr.Isospectral.tripleChartRing_finiteType`
  before imposing any union equations.
- `StanleyConj.UnionFixedKernelCharacter` gives
  `UnionCorr.Isospectral.fixedDualHomology_eulerTrace_eq_terms` for the
  permutation average and the jet calculation with the same truncation.
- In `StanleyConj.UnionCycleStrata`, `UnionCorr.Isospectral.sum_grouped_multiplicities`
  now holds over any complex extension field. Explicit applications that supply
  all implicit parameters must omit the `IsAlgClosed` and `CharZero` instances.

## Remaining admissions

The product, coefficient, Claim K, vanishing and membership results use exactly these three inputs.

- `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat` gives ordered-cover flatness
  by [Haiman, Theorem 1 and §5.1](https://arxiv.org/pdf/math/0010246v2#page=57).
- `UnionCorr.haiman2001_theorem_2_monomial_fibre` gives the fibre character
  by [Haiman, §3.9, equations (53), (55)–(56) and Theorem 2](https://arxiv.org/pdf/math/0010246v2#page=22).
- `UnionCorr.WGA.stacks_00ts_lem_part_1_imp_4_smooth_principal_open_of_regular_local_holds`
  supplies smooth neighborhoods at regular closed points of the ambient chart
  by [Stacks Project, Lemma 10.140.2, (1) ⇒ (4)](https://stacks.math.columbia.edu/tag/00TS).

The Tor comparison uses only flatness and the Stacks criterion. The jet-to-cone
identifications have no `sorry` dependencies.

## Checks and next step

At the code commit above, `lake build` passed all 9,242 jobs, including the
[downstream smoothness proof](smoothness_clifford.md). The example in the guide
elaborates with `lake env lean`. Running `#print axioms` and `#sorry_deps`
from `tools/SorryDeps.lean` on 24 declarations confirmed the dependencies
above, including the six chart interfaces in the guide. Both
`UnionCorr.UnionResolutionChart.torEuler_eq_fixedHomology` and
`UnionCorr.UnionResolutionChart.torEuler_eq_corrRestrK_iff_mul_kTS`
use the Stacks input alone.

The kernel check (`lake env leanchecker -v` on the 16 modules under
`StanleyConj/` changed since `51c71ba`) replayed every edited module.
Lean's `findDocString?` found compiled documentation for all 208 named
declarations checked in those modules.

The strict report (`python3 scripts/sorry_report.py --strict` on the build log)
classified all 19 library admissions. Running `lake env lean scripts/Highlights.lean`
gave identical dependency records for the 116 existing highlights.
The snapshot adds `UnionCorr.unionMacAll` and follows the new proof order.

The source audit (`scripts/audit.sh`) and layer check (`tools/check_layers.sh`) passed.
Running `lake env lean tools/DepGraph.lean` produced 655 distinct labels with
all six new blueprint proofs and all 20 of their cross-references. Removing
a duplicate entry for `SymFun.macdonald1995_vi_eq_4_7_exists_unique` preserved
every distinct dependency edge. The six proofs typeset together with `pdflatex`.

The [guide from F_K to Claim K](../fk_to_claim_k.md) follows Proposition C.2
in the forward direction. Its standalone `TangentSpaceProof` example
elaborated with `lake env lean`. With F_K as a hypothesis, `#print axioms`
and `#sorry_deps` confirmed the deduction of `UnionCorr.UnionMacAll` uses
only standard axioms. For Example 2.6, Lean also checked the two scalar
simplifications over a field with the respective nonzero denominators.
The cone polynomial and product coefficient are inputs from the manuscript.

The next step is review of the two uses of the pointwise comparison and
the weaker hypotheses of `sum_grouped_multiplicities`. There is no open
proof obligation specific to this pass.
