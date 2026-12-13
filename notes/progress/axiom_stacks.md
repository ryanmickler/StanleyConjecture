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
  the field R/p. The induced equivalence of closed fibres identifies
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
local elaboration budgets. None changes a hypothesis or conclusion.

## Checks to date

`lake build StanleyConj.WGAFlatStacks` passed. `#print axioms` and
`#sorry_deps` found no admissions in the seven applications or the
dimension bound. `leanchecker -v` replayed all 15 directly imported
Stacks modules and all 23 changed project modules. The geometric hook proof and `UnionCorr.Zeta.jackLink`
use five admissions. Of these, only the nested-pair result occurs in
`UnionCorr.WGA.windowGermTCw`. The full build and the remaining
dependency checks are in progress.
