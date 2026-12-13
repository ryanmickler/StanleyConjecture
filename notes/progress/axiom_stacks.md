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

## Work in progress

The window proofs are uncommitted. The build of `StanleyConj.WGAFlatStacks`
passed. The seven Stacks applications had no admissions under
`#print axioms` and `#sorry_deps` in the initial check. A full build is in
progress with the public helper declarations retained. Next, recheck the
two hook proofs and regenerate the CI proof-dependency snapshot.
