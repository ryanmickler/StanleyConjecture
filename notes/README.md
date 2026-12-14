# Notes

The notes give the statements, proofs and Lean declarations behind the results described in
the [guide](../HIGHLIGHTS.md). Each folder holds the notes for one result area. A main note
is named after its result, and supporting notes (examples, technical lemmas, computations)
sit beside it. Each entry below says whether the result has a Lean proof, a written proof
only, or a computational check.

The folders were created on 13 December 2026 from a flat folder. Notes marked *to be merged*
are still separate files and will be combined with the main note of their folder.

## The K-theoretic Grojnowski union theorem

[`grojnowski_union/`](grojnowski_union/). The union correspondence on the Hilbert schemes
of points of the plane is the closure of the set of triples $(Z_1,Z_2,Z_1\cup Z_2)$ of
subschemes with $Z_1$ and $Z_2$ disjoint. When Haiman's identification sends the classes of
the torus-fixed points to normalized integral Macdonald polynomials, convolution along the
union correspondence in equivariant K-theory becomes multiplication of symmetric functions.
This is Grojnowski's result, which he announced in cohomology in 1996. Our notes and the
Lean files call its K-theoretic form Statement F_K. See the
[guide's section](../HIGHLIGHTS.md#the-k-theoretic-grojnowski-union-theorem).

- [The K-theoretic Grojnowski union theorem](grojnowski_union/k_theoretic_union_theorem.md): the statement, its relation
  to Grojnowski's theorem, the derivation of Claim K (the Macdonald pairing of a triple as
  a K-polynomial of the tangent cone of the union correspondence) with two worked examples,
  the steps of the Lean proof and the checks. Lean proof, with two admitted results, Theorems 1 and 2 of
  Haiman.
- [Affine calculations](grojnowski_union/affine_calculations.md): the lemmas on Haiman's
  charts of the Hilbert schemes used in the proof (commutative algebra, resolutions, torus
  characters and finite jets), the chart lemmas that other proofs use, and the lemmas taken
  from the Stacks Project.

## Statement (S) and Conjecture 8.5

[`stanley_8_5/`](stanley_8_5/). Conjecture 8.5 concerns the triples $(\mu,\nu;\lambda)$
whose Schur Littlewood–Richardson coefficient $c^\lambda_{\mu\nu}$ is one. It says that the
Jack pairing is then a product of one upper or lower hook for each box. See the
[guide's section](../HIGHLIGHTS.md#stanleys-conjecture-85).

- [Statement (S) and Conjecture 8.5](stanley_8_5/smoothness_and_8_5.md): the proof that the
  union correspondence is smooth at the torus-fixed point of the triple when the Schur
  coefficient is one, and the deduction of 8.5. Lean proof, with five admitted results.

### The canonical Stanley diagram

[`stanley_8_5/canonical_diagram/`](stanley_8_5/canonical_diagram/). A Stanley diagram of a
triple makes a hook choice, L (lower hook) or U (upper hook), at each box of the three
partitions. The honeycomb rule constructs, from the three partitions alone, a Stanley
diagram whose hooks multiply to the Jack pairing, and whose Macdonald hooks multiply to the
Macdonald pairing. The rule is computed from the rigid Knutson–Tao honeycomb of the triple.
See the [guide's section](../HIGHLIGHTS.md#the-canonical-stanley-diagram).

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
- [Splits and pivots](stanley_8_5/canonical_diagram/tableau_splits.md): an algorithm that
  computes the numbers of upper and lower hooks by splitting the unique
  Littlewood–Richardson tableau of the triple. Written proof and Python implementation, not
  in Lean.
- [Interval rule](stanley_8_5/canonical_diagram/interval_rule.md): a formula for the same
  numbers read directly from the rigid honeycomb. Written proof and Python implementation,
  not in Lean.
- [Truncation bound](stanley_8_5/canonical_diagram/truncation_bound.md): a recursion on the
  Littlewood–Richardson tableau for the same numbers, with a bound used in it. Written
  proof, not in Lean.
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

- [Nonnegativity for the hook family](hook_family/hook_family_nonnegativity.md): the proof
  of Ben Dali and D'Adderio's conjecture for $\nu=(2,1^k)$ when the Schur coefficient is at
  least two. The pairing is written as a sum over the lattice points of disjoint cones, each
  contributing a polynomial with nonnegative coefficients. Lean proof, with no admitted
  results.
- [Double Pieri reduction](hook_family/double_pieri.md): when $\lambda/\mu$ is a vertical
  strip in at least three columns, two applications of the vertical Pieri rule write the
  Macdonald pairing with input $(2,1^k)$ as a product of hooks times a factor, the window,
  determined by the columns and rows that meet the strip. Lean proof, with no admitted
  results. *To be merged.*
- [Examples](hook_family/examples.md): the normalization, the six-hook example and a
  comparison of the Jack and Macdonald proofs, checked by
  [`check_bdd_hook_comparison.py`](../scripts/check_bdd_hook_comparison.py).

## Shifted Jack functions

[`shifted_jack/`](shifted_jack/). See the
[guide's section](../HIGHLIGHTS.md#shifted-jack-products).

- [The shifted strong Stanley conjecture](shifted_jack/shifted_strong_stanley.md):
  Alexandersson and Mickler, Conjecture 4.1, the analogue of Conjecture 8.5 for shifted Jack
  functions. When $|\lambda| < |\mu|+|\nu|$, multiplicity one gives a unique box removable
  from all three partitions, and deleting it reduces the claim to an ordinary triple with
  Schur coefficient one. Lean proof, with seven admitted results.

A note on the integer strengthening of Alexandersson and Féray, Proposition 2, is to be
written. Until then, see the [progress note](progress/shifted_jack_integrality.md).

## Geometric symmetries

[`geometric_symmetries/`](geometric_symmetries/). See the
[guide's section](../HIGHLIGHTS.md#geometric-symmetries).

- [The hook matrix cone](geometric_symmetries/hook_matrix_cone.md): the symmetry group of the
  tangent cone of a triple with $\nu=(2,1^{s-2})$ and $\lambda/\mu$ a vertical strip, when
  its Schur coefficient C is at least three. Lean proof; the note states the scope.
- [Quadratic models](geometric_symmetries/quadratic_models.md): the quadratic models of 159
  triples and the computer-assisted identification of 39 full tangent cones. Computation, not
  in Lean.
- [Symmetry groups](geometric_symmetries/symmetry_groups.md): the symmetry group of each of
  the 18 types of model. Computation with written arguments, not in Lean. *To be merged.*
- [An alternating tangent cone](geometric_symmetries/alternating_tangent_cone.md): a
  computer-assisted proof that three triples have isomorphic tangent cones, cut out by
  Pfaffians of two alternating $7\times 7$ matrices, and a computation of their symmetry
  group. Not in Lean.
- [Orbit rank](geometric_symmetries/orbit_rank.md): a sufficient condition for the Jack
  pairing to be a nonnegative sum of hook products, in terms of the ranks of torus orbits on
  the parts of the tangent cone where a one-parameter subgroup has positive or negative
  weights. The rank bound has a Lean proof. The note also records further research on
  positivity.

## Macdonald flow polytopes and the geometry of the union

Start with [Three ways to compute a Macdonald pairing](inprogress/flow-geometry/guide.md).
Its diagrams follow the three corners from physical cells to
the flow polytope and the Plücker cone. The
[Lean triangle](inprogress/flow-geometry/triangle.md) distinguishes
the two lattice sums. The [edge and block proof](inprogress/flow-geometry/triangle.md#from-edges-to-shifts)
evaluates the signed lattice formula for every triple and gives
both wall restrictions. It determines the relative K-polynomial
in the original tangent space via Claim K. For nonempty inputs on
Schur support, the [ambient theorem](inprogress/flow-geometry/triangle.md#constructing-the-presentation)
constructs graded coordinates for the same cone in which the
cleared numerator gives its K-polynomial up to a monomial.

The [hook resolution](inprogress/flow-geometry/hook-resolution.md) constructs
a free resolution for every supported triple with first input
$(2,1^{k-2})$ of size k, including the diagonal case.

[Flow polytopes and positivity](inprogress/flow-geometry/literature.md)
relates the signed sum to generalized chessboard complexes and
Segre syzygies. It gives a cubical resolution for the direct masks,
a regular unimodular triangulation and exact tests of sign and
log-concavity.

The [capacity-two resolution](inprogress/flow-geometry/chessboard-resolution.md)
gives the tangent-cone ideal and a free resolution for a vertical
strip with three growing columns of heights at least two. It
also describes the relative chessboard algorithm for the other
shapes and identifies two copies of the hook syzygies for every
tall vertical strip.

For [four tall columns](inprogress/flow-geometry/four-columns.md)
the residual cone has 184 independent quadrics and 52 minimal
cubics. The calculation determines the ideal through degree three.

The [correspondence](inprogress/flow-geometry/correspondence.md) compares
the algebraic shift coefficients, the two combinatorial sums and the
geometry of flags of the skew module. The general scheme and complex
comparisons have written proofs and exact checks. The fixed flag
bijection and the square count have Lean proofs. See the
[progress record](inprogress/flow-geometry/progress.md) for the scope.

The earlier notes on this local branch cover the
[ambient theorem](macdonald_flow_tangent_cone.md),
[lattice flags](macdonald_flow_jets.md),
[three-corner calculation](macdonald_flow_resolution.md),
[Plücker resolution](macdonald_flow_schreyer.md) and
[stabilization](macdonald_flow_stabilization.md).
The [polytope construction record](progress/macdonald_flow_polytope.md)
lists the Lean modules and the preceding computational checks.

## Work in progress and records

- `inprogress/` holds one folder per unfinished effort, with a `progress.md` as
  [AGENTS.md](../AGENTS.md#progress-and-handoffs) describes.
- [`progress/`](progress/) holds the records of finished efforts. Their remaining content
  moves into the notes above, after which they are deleted.
