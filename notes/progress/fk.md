# Statement F_K

**11 December 2026.** On `codex/prove-fk`, commit `c42a4c9868e4c11dc4435dd34ee14d40f0a0962c`
proves Appendix F, Theorem F.2 of `union_correspondence_note.tex` (manuscript commit
`a0b4982`) up to three published inputs. The goal is multiplicativity for arbitrary
finitely supported fixed-point classes. See the [proof map](../haiman_isospectral_product.md#proof-map-for-statement-f_k).

## Results and imports

This effort owns the general chart interfaces, ordered resolution, character
calculation and finite-jet comparison in the `Union*` modules.

- Import `StanleyConj.UnionFKTheorem` for `UnionCorr.union_correspondence_k_product_eq_macdonald_j_product_holds`.
  At matching sizes, `UnionCorr.coefK_eq_shiftedLR` identifies the geometric and
  shifted product coefficients and `UnionCorr.unionMacAll` gives Claim K without
  an incidence hypothesis. `UnionCorr.offUnionVanish` follows independently from
  vanishing of the derived fibre.
- Import `StanleyConj.UnionFKJetComparison` for
  `UnionCorr.UnionResolutionChart.torEuler_eq_corrRestrK`. It identifies the Tor
  character with the normalized tangent-cone restriction on a resolution chart
  at matching sizes with nonempty inputs, including at collisions.
- Import `StanleyConj.StanleySmoothS` for `UnionCorr.StanleySmooth.onUnion_of_lrCoeff`.
  It takes size equality and a nonzero Schur coefficient. See the
  [density and disjoint-chart interfaces](../haiman_isospectral_product.md#interfaces-for-smoothness).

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

The source audit (`scripts/audit.sh`) and layer check (`tools/check_layers.sh`)
passed on this branch. The source docstring check found documentation for all
1,481 named declarations it checked in the 123 touched library modules.

Before isolation from concurrent work, `lake build` passed and
`lake env leanchecker -v StanleyConj.UnionFKTheorem StanleyConj.UnionFKJetComparison StanleyConj.UnionFKJetEuler`
replayed the three proof modules. The dependency checks used `#print axioms`
and `#sorry_deps` from `tools/SorryDeps.lean`. See the PR for the independent
build and verification of this branch against `main`.

Review the inverse torus convention in `UnionFKHaimanCited` and cancellation
of the ambient numerator in `UnionFKJetComparison` before integration. Smoothness
of the union at multiplicity-one triples is a separate hypothesis for Stanley 8.5.
