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
  to Grojnowski's theorem, the derivation of Claim K (the Macdonald coefficient of a triple as
  a K-polynomial of the tangent cone of the union correspondence) with two worked examples,
  the steps of the Lean proof and the checks. Lean proof, with two admitted results, Theorems 1 and 2 of
  Haiman.
- [The union correspondence is Gorenstein](grojnowski_union/gorenstein.md)
  proves the Stacks predicate for two positive input sizes on every chart.
  The last Betti number is one at every prime of the union.
  Lean proof using Haiman's flatness and perfect pairing.
- [The union correspondence is a linear section of a Grassmannian](grojnowski_union/grassmannian_section.md):
  over a fixed output point, linear equations on the Plücker coordinates of two quotients cut out the
  points of the union correspondence. Lean proof over local algebras, using the same two results of
  Haiman. The form for schemes has a written proof only.
- [Affine calculations](grojnowski_union/affine_calculations.md): the lemmas on Haiman's
  charts of the Hilbert schemes used in the proof (commutative algebra, resolutions, torus
  characters and finite jets), the chart lemmas that other proofs use, and the lemmas taken
  from the Stacks Project.

## The classical Littlewood–Richardson rule

[Reflection of skew-module flags](skew_flag_lr/reflection.md) gives a
[Lean proof of the classical LR rule](skew_flag_lr/reflection.md#7-lean-proof-on-coordinate-flags)
from Jacobi–Trudi and Pieri on coordinate flags. The cancellation is a known
sign-reversing involution, and the note describes it by complementary
invariant subspaces. [Euler integration on the full ballot charts](skew_flag_lr/reflection.md#8-euler-integration-on-the-full-complex-ballot-locus)
proves in Lean that each polynomial chart of the ballot locus has Euler
integral one, so that the integral counts the torus-fixed flags.
The comparison with compactly supported singular cohomology uses two
cited admissions from Joyce.
The note also gives a written proof of a class identity for the
flag varieties, after identifying the affine line with a point.
The Petersen example, a limitation of the reflection and exact checks are
included. [The anti-diagonal union calculation](skew_flag_lr/union_axis.md)
identifies the cone K-class with the ballot Euler characteristic times
three hook factors. The [Petersen projection](skew_flag_lr/petersen_projection.md)
gives a direct incidence with ballot lines and computes the full cone
degree from two complementary lifts. The ordered-axis argument
and the direct projection are written proofs.

[General flag incidence](skew_flag_lr/flag_incidence.md) constructs a
normal cone over the flag fibre, gives a recovery criterion by minors
and treats vertical strips and hooks. It derives the matrix model of the
tangent cone for two triples, where the cone is the product of the cone over
Gr(3,6) and an affine space. A disconnected ballot locus
precludes a single open projection in general.
[Horizontal pushforwards](skew_flag_lr/flag_pushforward.md) give a
written geometric proof of the LR formula for the union multidegree
using the double cover of the plane, endpoint cycles and localization.
The note computes the normal-cone correction in three examples.
[Lean proof status](skew_flag_lr/flag_pushforward.md#8-lean-proof-status)
separates the geometric inputs from the proved dimension bound,
coordinate flag count and verification through the existing union theorem.

## Hives and puzzles

[`hive_library/`](hive_library/). A Littlewood–Richardson coefficient counts the integer hives with
a given boundary. The notes prove four published theorems on these coefficients with hives and
puzzles. See the [guide's section](../HIGHLIGHTS.md#hives-and-the-horn-inequalities). All four have
Lean proofs with no admitted results.

- [Hives and puzzles](hive_library/hives_and_puzzles.md): the main note, with the definitions, the
  four statements, the proof that stretching preserves multiplicity one, the factorization of King,
  Tollu and Toumazet, and a map of the Lean files.
- [Saturation](hive_library/incidence.md): a rational hive with integral boundary can be replaced by
  an integer hive.
- [The Horn criterion](hive_library/horn.md): a coefficient is positive exactly when the Horn
  inequalities hold.

## Geometric KTT

[`geometric_ktt/`](geometric_ktt/). King, Tollu and Toumazet proved that a Littlewood–Richardson
coefficient is a product of two smaller ones when an essential Horn inequality is an equality. In
that case the tangent cone of the union correspondence is the product of the two smaller tangent
cones. See the [guide's section](../HIGHLIGHTS.md#geometric-ktt).

- [Geometric KTT](geometric_ktt/geometric_ktt.md): the main note, with the statement, an example, the
  refined equivariant Geometric KTT product for the Macdonald coefficient, the steps of the Lean proof
  and the admitted results. It also deduces the theorem of King, Tollu and Toumazet from the
  geometric statement. Lean proof, with seven admitted results.
- [Hamiltonian separation](geometric_ktt/horn_separation.md): the written proof, two examples in
  which the cones do not factor because a hypothesis fails, and a written argument that does not use
  the theorem of King, Tollu and Toumazet.
- [The correction and the Macdonald coefficient](geometric_ktt/gktt_weights.md): the correction to
  the vertical scaling on each factor, a procedure that computes it, and worked examples. The
  factorization has a Lean proof. The procedure has a written proof only.

## Statement (S) and Conjecture 8.5

[`stanley_8_5/`](stanley_8_5/). Conjecture 8.5 concerns the triples $(\mu,\nu;\lambda)$
whose Schur Littlewood–Richardson coefficient $c^\lambda_{\mu\nu}$ is one. It says that the
Jack pairing is then a product of one upper or lower hook for each box. See the
[guide's section](../HIGHLIGHTS.md#stanleys-conjecture-85).

- [Statement (S) and Conjecture 8.5](stanley_8_5/smoothness_and_8_5.md): the proof that the
  union correspondence is smooth at the torus-fixed point of the triple when the Schur
  coefficient is one, and the deduction of 8.5. Lean proof, with three admitted results.

### The canonical Stanley diagram

[`stanley_8_5/canonical_diagram/`](stanley_8_5/canonical_diagram/). A Stanley diagram of a
triple makes a hook choice, L (lower hook) or U (upper hook), at each box of the three
partitions. The honeycomb rule constructs, from the three partitions alone, a Stanley
diagram whose hooks multiply to the Jack pairing, and whose Macdonald hooks multiply to the
Macdonald coefficient. The rule is computed from the rigid Knutson–Tao honeycomb of the triple.
See the [guide's section](../HIGHLIGHTS.md#the-canonical-stanley-diagram).

- [The canonical Stanley diagram](stanley_8_5/canonical_diagram/canonical_diagram.md): the
  honeycomb rule and its proof. Lean proof, with the three admitted results of 8.5.
  The last section states the product formula announced by Safonkin in arXiv:2612.37640v1.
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

### Cases proved before the general theorem

- [Rectangular output and unions with a rectangle](stanley_8_5/cases/rectangles.md): the
  theorems of Cai and Jing and of Alexandersson and Mickler, with an example. Lean proof, with
  no admitted results.

Notes on the Pieri case, Matveev–Wei and maximal filling are to be written in
`stanley_8_5/cases/`.

## Stanley sums

[`stanley_sums/`](stanley_sums/). A Stanley sum writes a Jack pairing as an integer combination of
products of hooks. See the guide's sections on [Jack Stanley sums](../HIGHLIGHTS.md#jack-stanley-sums)
and on [the Petersen sum](../HIGHLIGHTS.md#micklers-26-term-petersen-sum).

- [Stanley sums from the tangent cone](stanley_sums/degeneration.md): the class of the tangent cone is
  a sum over hook choices with nonnegative integer coefficients, and so every Jack pairing is a
  Stanley sum. Lean proof. The theorem on the class uses no admitted result, and the consequences use
  Theorems 1 and 2 of Haiman.
- [The Petersen triple](stanley_sums/petersen_triple.md): Mickler's 26-term Stanley sum for
  ((2,1),(2,1);(3,2,1)), its two seven-parameter families of windows, and a pivot congruence.
  Lean proof of the sum and of the congruence, with no admitted results. The conjecture for
  the windows is open in Lean.

## Conjecture 8.3 and Ben Dali–D'Adderio for hook inputs

[`hook_family/`](hook_family/). See the guide's section on
[every hook input](../HIGHLIGHTS.md#nonnegativity-for-every-hook-input). For a hook
$\nu=(1+r,1^l)$ and all $\mu,\lambda$:

- [Refined equivariant nonnegativity](hook_family/refined_equivariant.md): the main note. It proves
  the expansion of the equivariant coefficient from the geometry of the tangent cone, and
  [deduces](hook_family/refined_equivariant.md#the-physical-coefficient-for-every-hook) the integral
  expansion of the Macdonald coefficient and both conjectures. Lean proof, with four admitted
  results for the equivariant theorem and three for the other results.
- [The circular complex](hook_family/circular_complex.md): the simplicial complex used in the main
  note, with two small examples, and an outline of the combinatorial part of its proof. It also
  lists the unpublished notes named in the Lean files. Lean proof, with no admitted results.
- [Scaled dilation](hook_family/scaled_dilation.md): the exact power of the dilation variable that
  divides the coefficient, and the expansion that remains after removing it. Lean proof, with six
  admitted results. The
  [exact check](hook_family/check_scaled_staircase.py) of one example uses Sage.
- [The factorization](hook_family/hook_inputs.md): the Macdonald coefficient as a product of
  binomials times one rational function, with a separate proof of the expansion in small ranks,
  including every $\nu=(2,1^k)$. Lean proof, with no admitted results.

The hooks $\nu=(2,1^k)$, [the L family](../HIGHLIGHTS.md#the-l-family), were the first case. These
notes give the earlier proofs for them, which follow an earlier strategy, closer to Mickler's work
on windows. The theorem for every hook generalizes the result.

- [Macdonald nonnegativity for the L family](hook_family/hook_family_nonnegativity.md): the proof
  of Ben Dali and D'Adderio's conjecture for $\nu=(2,1^k)$ when the Schur coefficient is at
  least two. The Macdonald coefficient is written as a sum over the lattice points of disjoint cones, each
  contributing a polynomial with nonnegative coefficients. Lean proof, with no admitted
  results.
- [Double Pieri reduction](hook_family/double_pieri.md): when $\lambda/\mu$ is a vertical
  strip in at least three columns, two applications of the vertical Pieri rule write the
  Macdonald coefficient with input $(2,1^k)$ as a product of hooks times a factor, the window,
  determined by the columns and rows that meet the strip. Lean proof, with no admitted
  results. *To be merged.*
- [Examples](hook_family/examples.md): the normalization, the six-hook example and a
  comparison of the Jack and Macdonald proofs, checked by
  [`check_bdd_hook_comparison.py`](../scripts/check_bdd_hook_comparison.py). It ends with a
  table of the Lean modules whose names begin with `Hook21` and the proof each belongs to.

## Macdonald cumulants

[`macdonald_cumulants/`](macdonald_cumulants/). See the
[guide's section](../HIGHLIGHTS.md#schur-positivity-of-macdonald-cumulants).

- [Schur positivity of Macdonald cumulants](macdonald_cumulants/schur_positivity.md): Dołęga,
  Conjecture 1.2, for any number of partitions. A complex built from Haiman's isospectral Hilbert
  schemes gives a bigraded representation of the symmetric group whose character is the cumulant.
  Proved in Lean, up to two admitted results of Haiman. The [exact check](macdonald_cumulants/check_cumulants.py) of small
  cases uses Sage.

## Shifted Jack functions

[`shifted_jack/`](shifted_jack/). See the
[guide's section](../HIGHLIGHTS.md#shifted-jack-products).

- [The shifted strong Stanley conjecture](shifted_jack/shifted_strong_stanley.md):
  Alexandersson and Mickler, Conjecture 4.1, the analogue of Conjecture 8.5 for shifted Jack
  functions. When $|\lambda| < |\mu|+|\nu|$, multiplicity one gives a unique box removable
  from all three partitions, and deleting it reduces the claim to an ordinary triple with
  Schur coefficient one. Lean proof, with three admitted results.
- [Bar monomials and Molev's rule](shifted_jack/bar_monomials_and_molev.md): the theorem of
  Naqvi, Sahi and Sergel used in the interpolation proof of integrality, and the part of Molev's
  double Littlewood–Richardson rule used for the shifted strong Stanley conjecture. Lean proofs,
  with no admitted results.

A note on the integer strengthening of Alexandersson and Féray, Proposition 2, is to be
written. Until then, see the [progress note](progress/shifted_jack_integrality.md).

## Polynomiality

- [Polynomiality for all triples](polynomiality/polynomiality.md): the Jack pairing and the
  Macdonald coefficient have integer coefficients, and the normalized Macdonald coefficient is
  a polynomial. The note also covers the integrality theorems of Lapointe and Vinet and of Knop
  and Sahi. Lean proof, with no admitted results. See the
  [guide's section](../HIGHLIGHTS.md#polynomiality-for-all-triples).

## Geometric symmetries

[`geometric_symmetries/`](geometric_symmetries/). See the
[guide's section](../HIGHLIGHTS.md#geometric-symmetries).

- [Weyl symmetry](geometric_symmetries/weyl_symmetry.md): the definitions of the symmetry
  groups, the groups computed for three kinds of cone, the invariance of the multidegree and the
  K-polynomial, and the results that pass from Jack to Macdonald. Lean proofs; tables state the
  scope and the hypotheses.

- [The equivariant Macdonald coefficient](geometric_symmetries/equivariant_macdonald.md)
  gives the full stabilizer class as an alternating sum of Koszul Tor groups,
  restriction to the torus, geometric Weyl invariance with repeated
  weights and physical specialization for every triple in Lean. It
  states the core formula, which writes the Macdonald coefficient
  through the equivariant coefficient of one core triple, derives it
  for ν = (2, 1ᵏ) and states equivariant nonnegativity at the core as
  a conjecture. Lean proves the Macdonald form of `jackLink` and that
  the (2, 1ᵏ) case of the conjecture gives hook-form nonnegativity at
  every L-shaped triple. Lean proves the core formula for (2, 1ᵏ),
  with a grading of the tangent cone of the core by the torus of
  $Y_n$ and the plane torus that it constructs.
- [Component ratios and the flow polytope](geometric_symmetries/component_twists/formalization.md)
  records the equivariant kernel and endpoint, the constructed grading
  on the union tangent cone and the Lean proofs of slice transport
  and of the polytope formula for the equivariant Macdonald coefficient
  of Schur-supported triples with nonempty inputs.
  The [hook specialization](geometric_symmetries/component_twists/formalization.md#hook-specialization)
  identifies the component kernel in every spanning-tree chart.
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
- [The chambers for C = 2](geometric_symmetries/c2_chambers.md): the chambers of the
  Plücker frame of ((2,1),(2,1);(3,2,1)), and a rule that gives their Stanley expansions
  from the Petersen graph on the ten boxes. Exact computation in the 912 chambers reached
  from six representatives. No written proof, not in Lean.

## Macdonald flow polytopes and the geometry of the union

[`inprogress/macdonald_flow_polytope/`](inprogress/macdonald_flow_polytope/). Work in progress. The Lean results so far were merged into `main` in PR #41 on 14 December 2026.
For every triple $T=(\mu,\nu;\lambda)$ the Macdonald coefficient $G_T$ is an
endpoint factor times a signed sum over the lattice points of a flow polytope
$𝒫_{n,R,s}$. The polytope depends only on the number n of growing columns, the number R
of cells of μ outside its first column and the height s of the second column of μ, so
all triples with the same three numbers use the same polytope
([the guide](../HIGHLIGHTS.md#the-flow-polytope-of-a-triple)). The Macdonald coefficient can therefore be
computed in three ways: with Macdonald difference operators, as a signed sum over the
lattice points of a flow polytope, and as the K-polynomial of the tangent cone of the
union correspondence. The identity between the operators and the polytope has a Lean
proof without admissions. The other two identities have Lean proofs that use Claim K,
whose only admissions are Theorems 1 and 2 of Haiman. For nonempty inputs with
positive ordinary Littlewood–Richardson coefficient, [stabilization](inprogress/macdonald_flow_polytope/stabilization.md)
gives a written proof of existence of a resolution labelled by flow fibres
when identity pairs are allowed. An identity pair is a direct summand
consisting of two free generators of equal shift in adjacent homological
degrees, with the identity as differential. Constructing the differentials
directly from operations on flows remains open in general. The
[progress record](inprogress/macdonald_flow_polytope/progress.md) gives the status, the checks and the next step.

- [Three ways to compute a Macdonald coefficient](inprogress/macdonald_flow_polytope/three_computations.md): the three
  computations, the identities between them, and the triple
  $((2,1),(2,1);(3,2,1))$ followed through each. Start here.
- [The Lean proof of the three identities](inprogress/macdonald_flow_polytope/lean_formalization.md): the steps of the
  Lean proof, from the edge and block weights of the polytope to the wall restrictions
  and the presentation of the cone, with the declarations. Lean proof.
- [The ambient theorem](inprogress/macdonald_flow_polytope/ambient_theorem.md): for nonempty inputs and positive
  Littlewood–Richardson coefficient, graded coordinates on the same cone in which the
  signed lattice sum is its K-polynomial up to a monomial. Written proof and Lean proof.
- [Lattice flags](inprogress/macdonald_flow_polytope/lattice_flags.md): complexes on pairs of matrices over
  $ℂ[y]/(y^s)$ whose Euler characteristics give the signed lattice sums up to a
  monomial, and the geometry of the two wall products. Written proofs.
- [Flags of the skew module](inprogress/macdonald_flow_polytope/skew_module_flags.md): torus-fixed flags of the skew
  module, chains of Pieri strips and the shift coefficients. Written proofs and exact
  checks. The bijection between fixed flags and Pieri chains and the square count have
  Lean proofs.
- [Flow polytopes and positivity](inprogress/macdonald_flow_polytope/flow_polytopes_and_positivity.md): a comparison
  of the signed sum with the literature on flow polytopes, chessboard complexes, Segre
  syzygies and Lorentzian polynomials, with exact tests of sign and log-concavity.
- [The one-vertex resolution](inprogress/macdonald_flow_polytope/one_vertex_resolution.md): free resolutions indexed
  by the lattice points of the flow polytope with one intermediate vertex, their lift
  for the triple $((2,1),(2,1);(3,2,1))$, and the statement of the flow resolution
  conjecture. Written proofs and exact checks.
- [Stabilization](inprogress/macdonald_flow_polytope/stabilization.md): the reduction of the flow resolution conjecture
  to two conditions on a triple. The reduction has a Lean proof. The two conditions
  have written arguments.
- [The full hook polytope and Mickler's lattice sum](inprogress/macdonald_flow_polytope/hook_triangulation.md):
  for first input $(2,1^k)$, with k the number of ones, the signed sum
  on the bounded polytope as a sum over the open faces of any
  triangulation of Mickler's cone, his wall factorization and the pivot
  completion. Lean proofs. The identification with the K-polynomial of
  the cone uses Claim K.
- [Cancelling repeated lattice edges in the hook resolution](inprogress/macdonald_flow_polytope/hook_chain_cancellation.md):
  for a triangulation with a maximizing cost, the open-face cancellation
  as simultaneous cancellations in the hook resolution, with the
  corrected differential. Written proof, Lean proofs of the matrix
  statements and exact checks for $n=2,3$.
- [The hook resolution](inprogress/macdonald_flow_polytope/hook_resolution.md): a flow resolution for every supported
  triple with first input $(2,1^{k-2})$, of size k. For nonempty second input, §7 proves
  Cohen–Macaulayness and gives the minimal length $n^2+k$ in the flow ambient
  space for $n$ growing columns. Cancellation can remove labels. Written proof
  and exact checks of the character identities.
- [The chessboard resolution](inprogress/macdonald_flow_polytope/chessboard_resolution.md): the ideal and a free
  resolution of the tangent cone for first input $(2,2,1^{k-4})$ and a vertical strip in
  three columns that each gain at least two cells. Written proofs, a finite certificate
  and exact checks.
- [Four tall columns](inprogress/macdonald_flow_polytope/four_tall_columns.md): the same first input with four such
  columns. The ideal is computed through degree three: 184 minimal quadrics and 52
  minimal cubics. Exact computation.
- [The Plücker resolution](inprogress/macdonald_flow_polytope/plucker_resolution.md): a free resolution of length at
  most ten of the cone over $\mathrm{Gr}(3,6)$, with a Lean proof, and the minimal
  resolution, by an exact computation.
- [Facets and codegree of the flow polytope](flow_polytope/facets_and_codegree.md), in the
  folder [`flow_polytope/`](flow_polytope/): for n ≥ 2 and R, s ≥ 1, an irredundant
  description of the polytope by $`2nR+R(R-1)+2n^2s+(2^n-2)^2+2n`$ inequalities, whose
  faces are exactly the facets; and for n, R, s ≥ 1 the dimension, the relative interior and
  the codegree, the least k ≥ 1 for which the relative interior of the dilate by k contains
  an integer point. Lean proof with no admitted results.
- Records of earlier stages: the [construction record](inprogress/macdonald_flow_polytope/construction_record.md) (Lean
  modules and checks while the polytope formula was built) and the
  [Plücker resolution record](inprogress/macdonald_flow_polytope/plucker_resolution_record.md).

## Unpublished manuscripts cited in the Lean files

Docstrings in `StanleyConj/` cite unpublished manuscripts and working notes by file name. They
are in Ryan's research repository, in the folder `hidden_structure_2/`, and are not part of
this repository. The table lists each file, its title and the version the Lean docstrings
cite, and the number of Lean modules that name it (counted on `main` at `faf321b`,
17 December 2026). Where two files have similar names they are different documents or
different versions, as the table says.

| File | Title | Version cited | Lean modules |
| --- | --- | --- | --- |
| `wall_factorization.tex` | Macdonald Littlewood–Richardson coefficients via congruences | version of 5 September 2026 | 19 (the `Hook21Flow*` modules) |
| `wall_factorization_2.tex` | the same title | the later version, 7 December 2026 | 28 |
| `staircase.tex` | Stanley sums for Macdonald Littlewood–Richardson coefficients with ν = (2, 1ᵏ) | most modules give no version; one cites the version of 5 December 2026 | 15 |
| `positivity_notes.md` | Positivity of Jack Littlewood–Richardson coefficients for ν = (2, 1ᵏ): notes | sections added from 10 November to 9 December 2026 | 67 |
| `window_germ_note.tex` | Removing an empty row or column: the tangent cone of the union correspondence and commuting matrices | note of 8 December 2026 | 11 |
| `window_germ_algebraic.tex` | The germ theorem for the union correspondence, for tangent cones: a proof without analytic geometry | note of 8 December 2026 | 66 |
| `ktt_tangent_cones_note.tex` | The factorization of King, Tollu and Toumazet and the tangent cones of the union correspondence | note of 8 December 2026 | 20 |
| `two_kernels.tex` | One decomposition and two kernels | the draft of August 2026 | 7 |
| `zeta_symmetry_report.md` | The lattice group and the zeta characters from the tangent cone of the union correspondence | report of 8 December 2026 | 14 |
| `zeta_formalization_brief.md` | Brief for the formalization of the zeta results | 8 December 2026 | 1 |

## Work in progress and records

- `inprogress/` holds one folder per unfinished effort, with a `progress.md` as
  [AGENTS.md](../AGENTS.md#progress-and-handoffs) describes.
- [`progress/`](progress/) holds the records of finished efforts. Their remaining content
  moves into the notes above, after which they are deleted.
