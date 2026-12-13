# Notes

The notes give the statements, proofs and Lean declarations behind the results described in
the [guide](../HIGHLIGHTS.md). Each folder holds the notes for one result area. A main note
is named after its result, and supporting notes (examples, technical lemmas, computations)
sit beside it. Each entry below says whether the result has a Lean proof, a written proof
only, or a computational check.

The folders were created on 13 December 2026 from a flat folder. Notes marked *to be merged*
are still separate files and will be combined with the main note of their folder.

## The K-theoretic Grojnowski union theorem

[`grojnowski_union/`](grojnowski_union/). Convolution along the union correspondence in
equivariant K-theory is multiplication of integral Macdonald polynomials. This is
Grojnowski's result, which he announced in cohomology in 1996. Our notes and the Lean files
call its K-theoretic form Statement F_K. See the [guide's section](../HIGHLIGHTS.md#the-k-theoretic-grojnowski-union-theorem).

- [The K-theoretic Grojnowski union theorem](grojnowski_union/k_theoretic_union_theorem.md): the statement, its relation
  to Grojnowski's theorem, the derivation of Claim K with two worked examples, the steps of
  the Lean proof and the checks. Lean proof, with two admitted results, Theorems 1 and 2 of
  Haiman.
- [Affine calculations](grojnowski_union/affine_calculations.md): the commutative algebra,
  homological, character and jet lemmas used in the proof, the chart interfaces used
  elsewhere, and the lemmas taken from the Stacks Project.

## Statement (S) and Conjecture 8.5

[`stanley_8_5/`](stanley_8_5/). Conjecture 8.5 concerns triples with Schur coefficient one.
See the [guide's section](../HIGHLIGHTS.md#stanleys-conjecture-85).

- [Statement (S) and Conjecture 8.5](stanley_8_5/smoothness_and_8_5.md): the proof that the
  union correspondence is smooth at the fixed point when the Schur coefficient is one, and
  the deduction of 8.5. Lean proof, with five admitted results.

### The canonical Stanley diagram

[`stanley_8_5/canonical_diagram/`](stanley_8_5/canonical_diagram/). The honeycomb rule
constructs the diagram of Conjecture 8.5 from the three partitions. See the
[guide's section](../HIGHLIGHTS.md#the-canonical-stanley-diagram).

- [The canonical Stanley diagram](stanley_8_5/canonical_diagram/canonical_diagram.md): the
  honeycomb rule and its proof. Lean proof, with the five admitted results of 8.5.
- [Proof guide](stanley_8_5/canonical_diagram/proof_guide.md): a guide to the Lean proof.
  *To be merged.*
- [Examples](stanley_8_5/canonical_diagram/examples.md): five worked examples, checked by
  [`check_stanley_honeycomb_examples.py`](../scripts/check_stanley_honeycomb_examples.py).
- [Explorer](stanley_8_5/canonical_diagram/explorer.html): an interactive version of the
  examples.
- [Arm and leg counts](stanley_8_5/canonical_diagram/arm_leg_counts.md): the numbers of upper
  and lower hooks are determined by the triple. Lean proof.
- [Splits and pivots](stanley_8_5/canonical_diagram/tableau_splits.md): an algorithm for the
  diagram, with the atoms and axis counts that other notes cite. Written proof, not in Lean.
- [Interval rule](stanley_8_5/canonical_diagram/interval_rule.md): the hook counts as
  functions of root densities. Written proof and computation, not in Lean.
- [Truncation bound](stanley_8_5/canonical_diagram/truncation_bound.md): a bound for the
  counts. Written proof, not in Lean.
- [Figures](stanley_8_5/canonical_diagram/figures/): the TeX source and the exported SVG
  files.

Notes on the cases of 8.5 formalized before the general proof (the Pieri case, rectangular
output, union with a rectangle, Matveev–Wei and maximal filling) are to be written in
`stanley_8_5/cases/`. Until then, see the guide and the progress notes on
[Cai–Jing](progress/cai_jing.md) and [rectangular unions](progress/rectangular_union.md).

## Conjecture 8.3 and Ben Dali–D'Adderio for ν = (2, 1^k)

[`hook_family/`](hook_family/). See the guide's sections on
[Conjecture 8.3](../HIGHLIGHTS.md#conjecture-83-for-ν--2-1k) and on
[Macdonald nonnegativity](../HIGHLIGHTS.md#macdonald-nonnegativity-for-the-hook-family).

- [Nonnegativity for the hook family](hook_family/hook_family_nonnegativity.md): the case
  of Schur coefficient at least two, through the path identity, the cones and the half-open
  partition. Lean proof, with no admitted results.
- [Double Pieri reduction](hook_family/double_pieri.md): the reduction of the pairing to the
  window. Lean proof, with no admitted results. *To be merged.*
- [Examples](hook_family/examples.md): the normalization, the six-hook example and a
  comparison of the Jack and Macdonald proofs, checked by
  [`check_bdd_hook_comparison.py`](../scripts/check_bdd_hook_comparison.py).

## Shifted Jack functions

[`shifted_jack/`](shifted_jack/). See the
[guide's section](../HIGHLIGHTS.md#shifted-jack-products).

- [The shifted strong Stanley conjecture](shifted_jack/shifted_strong_stanley.md):
  Alexandersson and Mickler, Conjecture 4.1, proved by deleting a common corner. Lean proof,
  with seven admitted results.

A note on the integer strengthening of Alexandersson and Féray, Proposition 2, is to be
written. Until then, see the [progress note](progress/shifted_jack_integrality.md).

## Geometric symmetries

[`geometric_symmetries/`](geometric_symmetries/). See the
[guide's section](../HIGHLIGHTS.md#geometric-symmetries).

- [The hook matrix cone](geometric_symmetries/hook_matrix_cone.md): the symmetry group of the
  cone for C ≥ 3. Lean proof; the note states the scope.
- [Quadratic models](geometric_symmetries/quadratic_models.md): the quadratic models of 159
  triples and the computer-assisted identification of 39 full tangent cones. Computation, not
  in Lean.
- [Symmetry groups](geometric_symmetries/symmetry_groups.md): the symmetry group of each of
  the 18 types of model. Computation with written arguments, not in Lean. *To be merged.*
- [Three alternating tangent cones](geometric_symmetries/alternating_tangent_cone.md): a
  computer-assisted identification of one tangent cone and its symmetry group. Not in Lean.
- [Orbit rank](geometric_symmetries/orbit_rank.md): the orbit-rank criterion for Jack
  nonnegativity, with a Lean proof, and further research on positivity.

## Work in progress and records

- `inprogress/` holds one folder per unfinished effort, with a `progress.md` as
  [AGENTS.md](../AGENTS.md#progress-and-handoffs) describes.
- [`progress/`](progress/) holds the records of finished efforts. Their remaining content
  moves into the notes above, after which they are deleted.
