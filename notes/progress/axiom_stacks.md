# Axiom Math Stacks integration

Branch `codex/axiom-stacks`, based on `1233e20` of [PR #33](https://github.com/ryanmickler/StanleyConjecture/pull/33).

## Goal and scope

Replace the duplicated commutative algebra proofs and the three remaining
Stacks admissions in the window argument. Preserve its public propositions,
both proofs for the hook in Conjecture 8.3, and the symmetric-function
comparison. This effort owns the dependency pins, their compatibility edits,
the Stacks applications in `StanleyConj/`, the dependency report and related
documentation.

## Dependency check

[Axiom Math Stacks v4.34.0-rc2](https://github.com/AxiomMath/Stacks/tree/012108f61d7f92a6ffc35ec3f263b6da5d438125)
uses Lean 4.34.0-rc2 and Mathlib `16edf57de7933555826307a3d81b4391a3657a09`.
This Mathlib revision keeps the monomial as the first argument of
`MvPolynomial.coeff`. The EnumerativeCombinatorics revision is unchanged.
The Mathlib cache downloaded successfully.

The Stacks package has 642 compiled modules in this worktree. Its imports
include the `StacksCore` umbrella. There are 158 compiled modules from
EnumerativeCombinatorics. The proof sources of both dependencies are unchanged.
We use declarations from `StacksFrontier`, where Axiom Math distinguishes
kernel checking from human review.

`StanleyConj.Uniqueness` imports the moved coefficient lemmas explicitly.
`StanleyConj.MacdonaldOperator` proves antidiagonal membership before applying
the contradiction. `StanleyConj.UnionOrderedDisjointChart` increases the
typeclass search budget only for the comparison on the principal open.
All three modules built with the new pins. The matching doc-gen4 executable
also built, and 27 API redirects were checked against the manifest.

## Proofs

The source is the Stacks Project, *Commutative Algebra*, version ed88ff78,
14 July 2026. The numbered applications and their Lean translations are
documented in the modules below.

- `StanleyConj.WGARegularLocal` applies 00KQ, 00NP and 00NQ. The span of
  each prefix of the ordered list agrees with the indexed span in the
  window argument. The regular quotient is a domain of dimension d − c.
- `StanleyConj.WGASmoothAtRegular` uses 00TS (1) ⇒ (4) at a maximal ideal
  over an algebraically closed field.
- `StanleyConj.WGAFlatStacks` uses 00MG, 00TF and 033B. For 00TF the
  maximality of the contracted prime identifies its residue field with
  the field $R/\mathfrak p$. The induced equivalence of closed fibres identifies
  the two local rings and respects contraction to the given prime.
- `GeoKrullProofs`, `UnionAffineCodimension` and `WGADimLowerBound` apply
  00OJ, 00OK, 00OY, 00P0, 00OS and the dimension equality used for 00P1.
  `UnionTripleChartSmooth` uses 00TT and 07NF. The support and tensor
  arguments in `UnionKernelLocalSupport` and
  `UnionIsospectralDisjointChart` apply 00L5 and 034N.
- `UnionKernelRegularity` applies the regular-sequence theorem directly.
  The Ext vanishing conclusion for degree-zero homology in
  `UnionKernelAcyclicity` goes beyond the upstream statement of 00N0.
  We retain the local theorem.

The seven declarations checked in `scripts/Highlights.lean` are

- `UnionCorr.WGA.Stacks00NQProof.stacks_00np_lem_regular_local_ring_is_domain`
- `UnionCorr.WGA.stacks_00nq_lem_regular_system_of_parameters_regular_sequence_holds`
- `UnionCorr.WGA.stacks_00mg_lem_flat_quotient_regular_sequence_holds`
- `UnionCorr.WGA.stacks_00ts_lem_part_1_imp_4_smooth_principal_open_of_regular_local_holds`
- `UnionCorr.WGA.stacks_00tf_lem_smooth_at_prime_of_flat_and_smooth_fibre_holds`
- `UnionCorr.WGA.stacks_00kq_prop_dim_le_generators_maximal_ideal_holds`
- `UnionCorr.WGA.stacks_033b_lem_smooth_over_reduced_is_reduced_holds`

On this pin, `UnionIsospectralFibre` simplifies coordinate images
before using the tensor comparison. `UnionTripleChartRegularity` uses
`aeval_X` directly. The nested quotient equivalence in `WGAFlatT2`
and the two finite adjugate computations in `UnionYnDetColon3` use
local elaboration budgets.
`HoneycombNormal` rewrites the actions of zero and one as multiplication by
constant polynomials. Each compatibility edit preserves the statement.

## Verification and handoff

- Commit `fbcfea346dac082c7c257caadbf9cca93050ee90` pins the dependencies.
  Commit `8c478da05a5a7db3fbe3636410714365bdd972b6` contains the Stacks
  applications. Commit `ee7615704249d8a54b97facc1062d9dc9531668a` completes
  the compatibility changes.
- `lake build StanleyConj.WGAFlatStacks` and `lake build` passed, the latter
  with 10,337 jobs. `lake env leanchecker -v` replayed all 15 directly
  imported Stacks modules and all 24 changed project modules.
- `#print axioms` and `#sorry_deps` checked 38 declarations. The seven
  applications above, `UnionCorr.WGA.dimLowerBound_proved`, and
  `UnionCorr.Isospectral.regular_tripleChart` have no admissions.
- `lake env lean scripts/Highlights.lean` checked 196 entries. Of the
  original 190 entries, the two geometric hook results and the window germ
  lose exactly the three Stacks admissions. All other entries agree.
- `bash scripts/audit.sh`, `bash tools/check_layers.sh` and
  `python3 scripts/sorry_report.py --strict` on the build log passed.
  Of the 17 direct admissions, 14 are cited results and three include
  local deductions.
- `lake env lean tools/DepGraph.lean` in a scratch directory produced
  662 entries. All 31 references from the introduction resolve.
  `python3 scripts/build_docs.py` generated 682 module pages with 13,533
  declarations. Doc-gen4 timed out computing optional equation displays
  for eight definitions. All eight declaration anchors are present.

### Remaining dependencies

In `StanleyConj.Hook21Combined`,
`UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_of_bdd_and_pieri`
still uses only the standard Lean axioms. The geometric proof
`UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_holds`
in `StanleyConj.Hook21Target` and `UnionCorr.Zeta.jackLink` use five
admissions. Two are the Knutson–Miller multidegree theorems. The other
three combine published results with local deductions on nested charts
(Gangopadhyay–Rasul–Sebastian and Haiman), products of stratum classes
(Costello–Grojnowski) and Jack fixed points (Nakajima). Only the first of
these three remains in `UnionCorr.WGA.windowGermTCw`. The
[highlight snapshot](../../scripts/highlights.expected) lists each dependency
by its declaration name.

Statement (S), both versions of 8.5, the equality
`UnionCorr.StanleySmooth.Honeycomb.Cuts.diagram_eq` and the Macdonald
hook result retain the same five cited inputs. These are Haiman’s
Theorems 1 and 2, Fulton’s Horn theorem, Knutson–Tao–Woodward on
stretching and Belkale on sections. The first two are precisely the
admissions in the proof of $F_{K}$.

## Integration into #28

[PR #34](https://github.com/ryanmickler/StanleyConjecture/pull/34) merged
as `898fa9796e49ae018a9abba93622ef486bc8cc87` into the hook branch after
[PR #33](https://github.com/ryanmickler/StanleyConjecture/pull/33) had merged
into the EnumerativeCombinatorics branch. Commit
`949447c4df74ff35b884a4648075856105a18e0c` applies that squash commit to
`codex/stanley-ec-integration` in [PR #28](https://github.com/ryanmickler/StanleyConjecture/pull/28).
Its tree matches the [tested revision of #34](https://github.com/ryanmickler/StanleyConjecture/actions/runs/49120867794)
exactly. The audit and import-layer checks passed on #28.

The proof guide now reports Haiman’s Theorem 1 for the Tor comparison
and Theorems 1 and 2 for the other three results in the table for
Statement `F_K`, as recorded in `scripts/highlights.expected`.
GitHub’s Markdown renderer preserved all 222 expressions in the corrected
guide. Review the comparison of closed fibres for 00TF and the order of
the parameters for 00NQ. The [checks on #28](https://github.com/ryanmickler/StanleyConjecture/pull/28/checks)
include a fresh build and eight kernel replay jobs.
