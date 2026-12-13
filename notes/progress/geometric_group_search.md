# Geometric symmetry groups of union cones

The [catalogue](../geometric_symmetries/quadratic_models.md) of 12 December 2026
gives 159 triples. The [group identifications](../geometric_symmetries/symmetry_groups.md)
give the 18 conjugacy classes, their central quotients and the actions
on their unipotent radicals. The goal is to identify
geometric symmetry groups and their Weyl actions, with explicit checks
of when the calculated equations suffice for the tangent cone. The
[CSV](../../checks/geometric_symmetry_catalogue.csv) records the result
for each triple. The group calculation is complete on all 159 quadratic
models. Full cone proofs apply to the 29 selected LR-two examples and
the three alternating examples. Seven more full identifications use
Theorem 2.3 of the 8 December factorization note. This leaves 120
entries open at the level of the full cone.

Branch `codex/geometric-group-search`, code commit `7749b2ad536c04adeb65fa6203cea05eadd633e0`.
The alternating-cone proof and code are at `1750b75bdb468aea3bedacd2afe5352d2784fbd3`.
The catalogue and checks are at `65bb8986aa3db94ad675644d71301dbc87e693cb`.
The group presentations, updated CSV and strip proofs are at
`79b0e3719bd78266d820d5d72987109963d8c356`.
The [uniform strip proof](../geometric_symmetries/hook_matrix_cone.md) and the additional checks are at
`f9ffd46e558a9efe66b835887a99368d0876a7ed`.
This effort owns `tools/gsg*.py`, `checks/gsg*.py`, the CSV, the proof
notes and this progress note. The catalogue uses SageMath 10.9 and written proofs.

## Lean results for the matrix cone, 12 December 2026

This effort also owns the `StanleyConj/ZetaStrip*.lean` modules. The source
is [§§1–3 of the uniform proof](../geometric_symmetries/hook_matrix_cone.md) at
`f9ffd46e558a9efe66b835887a99368d0876a7ed`.

* At `930d4ec2cdc73284c94b70ae781f601aef3a145f`, import
  `StanleyConj.ZetaStripWeyl`. For n ≥ 4,
  `UnionCorr.WeylInv.tangentWeylEquiv` identifies the normalizer quotient
  for the full diagonal subgroup and `UnionCorr.WeylInv.frameSymm_lattice_eq`
  identifies the frame group. The reverse inclusion discharges the
  hypotheses in `tangentWeylEquivOfUpperBound` and
  `frameSymm_lattice_eq_of_upperBound`. The paper already states the
  Weyl group in Theorem 58.4(c) of the positivity notes.
* At `f2d9a34d0d7998b84bc2aea0141fec909fb07fbc`, import
  `StanleyConj.ZetaStripMinors`. For n ≥ 4,
  `UnionCorr.StripCone.stripNormalForm_of_mem` proves that every
  linear symmetry of the scheme ideal has the proposed normal form.
  The proof uses the two signed arcs, the singular adjugate tests,
  the complementary minor formula and
  `UnionCorr.StripCone.rankOne_preserver`.
  `UnionCorr.StripCone.mem_linSymm_iff_of_quadrics` also proves the
  converse under `UnionCorr.StripCone.QuadricPresentation`, the
  generation assertion in §4.
* At `a54a2ea6759adf56f304bce6ca443b36c9747bf8`, import
  `StanleyConj.ZetaStripClassification`. For n ≥ 4,
  `UnionCorr.StripCone.mem_linSymm_iff_normalForm` gives both
  implications for the full scheme ideal without the hypothesis
  `QuadricPresentation`. The lower bound uses
  `UnionCorr.StripCone.bracket_mem`, `UnionCorr.StripCone.b_pderiv_mem`,
  `UnionCorr.StripCone.velocity_mem` and `UnionCorr.StripCone.pivot_mem`.
* At `8fd7c6e83a1b1ef39b19af584694e5e56ce9e809`, import
  `StanleyConj.ZetaStripGSG`. For C ≥ 3, n = C + 1,
  `UnionCorr.StripCone.stripGSGEquivOfCoeff` identifies the full
  complex matrix stabilizer with the two semidirect products of
  [the group formula](../geometric_symmetries/hook_matrix_cone.md). The isomorphism for n ≥ 4
  is `UnionCorr.StripCone.stripGSGEquiv`.
  `UnionCorr.StripCone.shearEquiv` identifies the normal subgroup as
  the additive parameter space. `UnionCorr.StripCone.finrank_shearParameters`
  computes its dimension. `UnionCorr.StripCone.leftRight_ker` identifies the
  common scalar kernel. `UnionCorr.StripCone.swapped_factors` proves
  the involution on the quotient representatives.
* At `66bb6d9eb119431fafcb7b58b838fb75edb1383b`, import
  `StanleyConj.ZetaStripVertex`. `UnionCorr.Zeta.tcYNoLinear` closes
  the previous statement `UnionCorr.Zeta.TCYNoLinear` in `ZetaLink`
  for n ≥ 3. This is the tangent-space assertion in the proof of
  Corollary 6.3(ii) of the union correspondence note (6–7 December 2026).
  `UnionCorr.StripCone.vertSet_eq_zero` proves that the matrix cone
  already has zero vertex for n ≥ 3, by polarizing the diagonal product
  equations.

The final `lake build` passed. For the results above, `#print axioms` and
`#sorry_deps` from `tools/SorryDeps.lean` returned only `propext`,
`Classical.choice` and `Quot.sound` and no admissions. The audit,
layer check and `python3 scripts/sorry_report.py --strict` passed with
19 existing admissions, 17 cited and two published with a local part.
The output of `lake env lean scripts/Highlights.lean` matched the updated
`scripts/highlights.expected`. The two Sage strip checks below were rerun
successfully for this handoff.

The matrix stabilizer is proved as a group of complex points. The
identification of an arbitrary hook triple with that model modulo the
vertex uses the written KTT input below. The statements about the
unipotent radical, connected components, full group dimension and rank
are written results. The next geometric step is to transport the group
along the comparison of cones modulo their vertex spaces. The presentation
and filtration in §§4–5 remain separate proof targets.

## Uniform GSG theorem, 12 December 2026

For the hook input and every LR coefficient C ≥ 3 the group formula
of the catalogue holds with n = C + 1. The proof uses Lemma 5.2 and
Theorem 2.3 of the 8 December factorization note for the strip criterion
and the reduction from triples to the matrix cone. It proves the matrix
result directly. The class of ab detected over the dual numbers forces
the relation between the scalar actions. The shears preserve the full
ideal by the Poisson bracket and the equations of the two linear
components. The proof also gives the full quadratic ideal, the four
filtration quotients and the K-polynomial identity of §7 of the zeta
report. The additional presentation and filtration arguments are written proofs.
The matrix proofs above leave the
status of the 120 other catalogue entries unchanged.

The following SageMath 10.9 checks passed.

```sh
sage -python -B checks/gsg_strip_groups.py
sage -python -B checks/gsg_strip_cones.py
```

The first computes the stabilizers of the quadrics for n from 4 through
7, giving dimensions 101, 201, 370 and 638 and ranks 9, 11, 13 and 15.
All four Weyl orders and weight orbit sizes matched. The second rechecked
the scheme calculations at n = 4 and 5. Ruff, the repository audit and
the Markdown checks passed. For review the group argument in §§1–3 is
independent of the incidence lemma in §4. The latter is needed for
the stronger scheme presentation and filtration in §§4–5.

## Running the search

Run from the repository root with SageMath 10.9. Each line of output is a JSON record.

```sh
sage -python -B tools/gsg_search.py --triple 3,2,2 4,2,2 5,4,3,2,1 --details
sage -python -B tools/gsg_search.py --forms checks/case2_weyl_data.json
sage -python -B tools/gsg_search.py --scan 10 12
sage -python -B tools/gsg_search.py --scan 10 15 --models-only
```

The arguments of `--triple` are the parts of μ, ν and λ, in that order.
Repeat the flag to compare triples. The scan uses positive input sizes,
an inclusive range for the size of λ and `--min-lr 3` by default. It keeps
one order of the inputs and one simultaneous transpose. It skips triples
with an empty row or column in either skew diagram. Those filters select
examples and make no assertion of equivalence of the resulting groups.

For a given quadratic ideal, `--forms` accepts a JSON object with a
`coordinates` count or list and a `forms` list. Each form has a `terms`
list of triples `[coefficient, i, j]` representing a rational multiple
of $x_i x_j$, indexed from zero. One `--details` record is also a valid
input. Reimporting the first example above gave the same order and dimension.

`--details` gives the equations, a section from the split coordinates into
the original coordinates, a Lie basis and torus weights. Sparse matrix entries
are `[row, column, value]`. The section for a triple uses the border order of
`Chart` in `tools/gsg_jets.py`, first μ, then ν, then λ. A lift substitutes
$x_i\mapsto c_i x_{\pi(i)}$. For a radical expression, choose a root
$y_j^{d_j}=b_j$ for each power and radicand, then use the exponent rows
to obtain $c_i=\prod_j y_j^{e_{ij}}$. A finite diagonal generator uses
a primitive root of the stated order raised to the listed exponents.

## Alternating matrices

Take μ = (3,2,2), λ = (5,4,3,2,1) and ν equal to (4,2,2), (3,3,2) or
(3,3,1,1). In all three cases, the linear space has dimension 51 and the
quadratic vertex has dimension 9. Let $V=\mathbb C^7$. The 42 coordinates
of the quotient are entries of alternating matrices $A\in\bigwedge^2 V$
and $B\in\bigwedge^2 V^*$. The 84 independent quadrics are the 35 order-four
Pfaffians of A and the 49 entries of $AB$. In exterior notation the model is

$$ A\wedge A=0,\qquad AB=0. $$

`checks/gsg_alternating.py` finds the seven indices from the seven cliques
of size six in the graph of unused pairs on the first orbit. It recovers
the second orbit by incidence with the first. It computes an invertible
rational change of variables and checks equality of the two quadratic row
spaces in both directions. The permutation group has order 5040 and acts
on both sets of 21 coordinates by the same permutations of the seven
indices. This identifies it with $S_7$.

The following description of the linear stabilizer follows from the exact
Lie dimension and normalizer calculation. For $g\in GL(V)$ and
$d\in\mathbb C^*$ the transformations

```math
(A,B)\longmapsto (gAg^{\mathsf T},\ d\,g^{-\mathsf T}Bg^{-1})
```

preserve the ideal. Their kernel is $`\{(I,1),(-I,1)\}`$. They normalize the
35-dimensional additive group of shears $`B\mapsto B+\iota_A\tau`$ for
$`\tau\in\bigwedge^4 V^*`$. The check verifies all 35 basis shears by
substitution. The change in $AB$ is linear in the shear parameter, so it
also verifies their span. Contraction with all bivectors detects every
four-form. The two groups intersect trivially, giving a connected group
of dimension 50 + 35 = 85. This exhausts the Lie dimension. The diagonal
stabilizer is connected, and all seven-index permutations lift in $GL(V)$.
Every component meets the normalizer by conjugacy of maximal tori in
the identity component. Thus the model stabilizer is connected and equals

```math
(\bigwedge^4 V^*,+)\rtimes\left((GL(V)\times\mathbb C^*)/\{(\pm I,1)\}\right).
```

The quadratic model and the full tangent cone have the same dimension. When A has
rank two, its image is a plane. Choosing the plane and a nonzero bivector
on it takes 11 parameters. The form B factors through the five-dimensional
quotient and contributes 10 more. The locus $A=0$ also has dimension 21.
Including the vertex gives 30, twice the size of λ.

**Full ideal.** Running `sage -python -B checks/gsg_alternating_cone.py`
passed for each ν. The third-order calculation gives all seven order-six
Pfaffians of B modulo the quadrics. Their addition removes the component
with arbitrary B at $A=0$. The corrected ideal is prime and the cone has
degree 1,851. Its stabilizer agrees with that of the quadrics because
every symmetry of the quadratic ideal preserves its unique nonlinear
component. The three plane actions and the nine vertex weights in each
case are in §6 of the proof. The two original regression programs
`checks/gsg_examples.py` and `checks/gsg_interpolation.py` also passed
after the change to the common border code.

## The signed action on a hexagon

For μ = ν = (3,2,1) and λ equal to (5,4,2,1), (4,3,2,2,1) or (5,3,2,1,1),
the quotient has 40 coordinates and 119 independent quadrics. Its linear
stabilizer has dimension 169 and rank 10. The coordinate orbits have
sizes 12, 12 and 16. In the Lie algebra there are exactly six pairs of
opposite nonzero weights. The induced action on the twelve weights has
order 768, hence is faithful. On the six pairs it is dihedral of order
12 and contains a six-cycle. Its kernel has order 64 inside the sign
changes of the six pairs. This gives all sign changes, so the model
Weyl group is $(C_2)^6\rtimes\mathrm{Dih}(6)$, where the second
factor acts on the vertices of a hexagon.

The degree-three border calculation found no new cubic after
restriction and reduction by the 119 quadrics in these three cases.
The ideal is nonreduced of degree 372. Adjoining a single quadric
gives its radical, of degree 336, with the same stabilizer. The
[catalogue](../geometric_symmetries/quadratic_models.md) gives the argument.
The output 5421 is the transpose of 43221 and is omitted from the CSV.

## Survey and verification

The initial scan of sizes 10 through 15 at LR coefficient at least three
gave 130 triples. Brackets supplied one additional linear equation at
15 of them. All passed the coisotropy and vertex checks. The catalogue
adds LR coefficient two at sizes 6 through 12. For five triples the
single-triple command stops with repeated weights. The catalogue uses
whole weight spaces, a graph bound and exact lifts to resolve those
actions. It also computes the connected root system and component group
for every entry.

The 159 detailed records came from four runs of the following loop with
k from 0 through 3 and the tools directory on the Python path. Here
`selected` comes from `gsg_catalogue` and `compute` from `gsg_search`.

```python
for i, t in enumerate(selected()):
    if i % 4 == k:
        print(json.dumps(compute(t, details=True)))
```

With the four outputs named `gsgpart0.jsonl` through `gsgpart3.jsonl`,
the following checks passed. The catalogue also supports computing
from scratch by omitting `--from-jsonl` and its arguments.

```sh
sage -python -B tools/gsg_catalogue.py --from-jsonl gsgpart*.jsonl --actions actions.jsonl > catalogue.csv
diff -u checks/geometric_symmetry_catalogue.csv catalogue.csv
sage -python -B checks/gsg_actions.py actions.jsonl
sage -python -B checks/gsg_lr_two_cones.py
sage -python -B checks/gsg_alternating_cone.py
sage -python -B checks/gsg_hexagon_cubics.py
sage -python -B checks/gsg_dimension_gap.py
bash scripts/audit.sh
```

The CSV matched on the second run. Reimporting the permutations
verified both Weyl orders, the simple reflections, the orbit sizes and
the plane restrictions on all 159 rows. The LR-two check certified
27 cones of degree 42 and two of degree 286. The alternating and
hexagon checks passed for all three triples each. The dimension check
found an orbit of dimension 27 at `311 4321 54321`, hence a model of
dimension at least 31 after restoring the vertex. The cone has
dimension 30. This rules out the given quadratic presentation, leaving
the true stabilizer unknown.

The original regression checks were

```sh
sage -python -B checks/gsg_examples.py
sage -python -B checks/gsg_alternating.py
sage -python -B checks/gsg_interpolation.py
```

All three checks passed. Ruff and the repository audit also passed. The first verifies the signed hexagon, the
Grassmannian and CASE2 controls, scalar lifts, and a coefficient-sensitive
example in which only 64 of 384 graph permutations lift. The second checks
the three alternating presentations. The third independently samples
4,948 point configurations per triple and prime in Haiman's coordinates
for (21,21,321) and (42,42,642), with parts written as digits. It uses
primes 32003 and 31991 with seeds 20261212 and 20261213 respectively.
Each bidegree reserves 32 evaluations to test the relations. The linear
and quadratic spaces agreed after restriction in both characteristics,
with ranks (2,35) and (3,91). These are finite-field checks. They give
no certificate of generation in higher degrees.

## Group identifications

A fresh four-batch calculation in the same order reproduced every
original column of the catalogue. The new fields give the Levi group,
the dimensions of the lower central series of the unipotent radical
and the group formula. The following checks passed in SageMath 10.9
with the four input batches named as above.

```sh
sage -python -B tools/gsg_groups.py --from-jsonl gsgpart*.jsonl > groups.json
sage -python -B checks/gsg_group_presentations.py groups.json --from-jsonl gsgpart*.jsonl
sage -python -B checks/gsg_strip_cones.py
```

All 159 substitutions into the representative ideals were invertible
and preserved the quadratic row spaces. The independent check
regenerated the Lie algebras and enumerated the finite matrix
complements in all 18 cases. Replaying the original batches gave the
same matrices as the fresh calculation. The actions check passed for
all 159. Two Weyl generating sets changed after reordering the graph
colors. Direct comparison of the generated permutation groups gave
equality in both cases. The examples and hexagon checks, Ruff and
`bash scripts/audit.sh` passed.

For the vertical strips in four and five occupied columns the scheme
check verified equality of the two leading ideals over the rationals,
with 147 and 379 minimal monomials respectively. This gives the full
ideals at the origins of the graph closures. The passage to triples
uses the written Theorem 2.3(i)–(iii) of
`hidden_structure_2/ktt_tangent_cones_note.tex` (8 December 2026).
The resulting formulas apply to the whole stated hook and vertical-strip
families. Six catalogue entries have four columns and one has five.
The other 55 entries at 34/83 only have model identifications. The
group note records the source digests, precise theorem input and proof.

## Method and open question

The definitions follow `hidden_structure_2/positivity_notes.md`, §58.1
and Lemma 58.2, with the terminology of 9 December 2026. The chart and
equation references are §§38, 40, 43.2, 60 and 67.2 of the same working
note, read on 12 December 2026, SHA-256
`f4b491c8491fb27ad379e5ec2f4b0399c49651599b77d535229ada2f19761f18`.

`tools/gsg_jets.py` imposes the border commutators, the inclusions

$$ I_\mu I_\nu\subseteq I_\lambda\subseteq I_\mu\cap I_\nu $$

and additivity of traces through degree $\lvert\lambda\rvert$. It cancels linear
parts of the second-order expansions before restricting the quadrics.
Bracketing uses the signed sum of the three trace forms, with the output
factor negative. On the disjoint locus the union map identifies the
two input point sets with the output, so the graph is Lagrangian. The
bracket of two vanishing functions vanishes there and hence on the
reduced closure. Its term of order $a+b-2$ for orders $a,b$ is the
constant bracket of their initial forms. This explains the additional
linear equations and the closure of the quadrics under brackets. The
program checks that the symplectic orthogonal of the linear space is its
quadratic vertex before passing to the quotient.

`tools/gsg.py` solves $D_M I_2\subseteq I_2$ for linear derivations
$D_M x=Mx$. It looks for rational eigenlines refining the plane weights.
Distinct weights of the connected diagonal stabilizer certify maximality
and reduce the normalizer to monomial matrices. The graph uses the finest
direct-sum decomposition of the quadratic row space by disjoint monomial
supports. Each reduced row has minimal support and the rows span, so the
connected blocks are intrinsic. The graph gives an upper bound. Smith
normal form tests all multiplicative compatibility conditions on the
coefficients for a lift over the complex numbers. If a generator fails,
the program checks every graph element up to the enumeration limit.
For separated weights the nonzero Lie weight vectors are nilpotent since
they shift a finite set of weights by a fixed nonzero character. Their
exponentials and the torus generate the identity component. The diagonal
group and the normalizer lifts then account for every component.

The next catalogue target is the 40-coordinate signed hexagon case. Determine
whether the additional quadric in the radical belongs to the actual
initial ideal. Independently, compute the first missing equations for
`311 4321 54321` and test which elements of the order-115,200 group
preserve them.

## Written argument and catalogue checks, 12 December 2026

The goal is to extract sufficient conditions for nonnegativity from the
GSG and the plane action. On this branch the [written proof](../geometric_symmetries/orbit_rank.md)
and [SageMath check](../../checks/gsg_positivity.py) give a rank inequality
for irreducible cones and classify the sign chambers with complementary
slice dimensions for alternating cones of every size n ≥ 4. The argument
uses Proposition 10.1 and Corollary 10.2 of the merged union note of
6–7 December with Appendix F of 9 December, on the cell intersections.

The three alternating triples in the catalogue all have slice dimensions
15 and 15 on the full tangent cone. Each norm-cleared pairing is a
nonnegative sum of products of 15 upper and 15 lower hooks. The alternating examples have
written proofs and exact computational checks. The general sign criterion for the matrix model
needs an equivariant cone identification and membership to apply to a
triple. The artificial plane action with mixed coefficients is a control
on the same cone. It supplies no negative Jack example.

The following replay passed on all four stored catalogue batches.

```sh
sage -python -B checks/gsg_positivity.py --from-jsonl /private/tmp/group_run_*.jsonl
```

The check covers 64 sign words, the bidegree of the seven-index cone,
the three pairings at all 31 integers from 1 to 31, and the quadratic
bounds for 159 triples. Of 39 identified cones, 32 have complementary
slice dimensions. The seven strip cones have excess. The other 120
quadratic models do not settle this test for the full cones. The next
question is whether every triple with the alternating cone has one of
the sign patterns of §3 of the proof.

## Lean rank criterion, 12 December 2026

Branch `codex/gsg-rank-criterion` starts from main after PR #18.
The goal is to prove the sufficient criterion in
[§1 of the positivity note](../geometric_symmetries/orbit_rank.md) and deduce the Jack
conclusion under an explicit identification of the class. The written
argument and catalogue tests start at `3dbab7d0b0f35d58dfe25ed4274376eaae3712e6`.

### Results ready for use

- `StanleyConj.GeoOrbitRank`, commit `5ca1ed1e33909a7f8a880cc0591033b775026c81`.
  `Geo.maxOrbitRank_eq_weightRank_of_isPrime` identifies the effective
  ambient rank. `Geo.slice_dim_add_maxOrbitRank_le` bounds the dimension
  of a slice without assuming it is irreducible. For a prime cone of
  dimension m, a positive grading with a chamber and a rank grading
  preserving the ideal, `Geo.slice_dimensions_of_orbitRank` proves
  both slice dimensions from the ranks. The condition of
  `Geo.OrbitRankCriterion` forces equality, and
  `Geo.krullDim_add_eq_of_orbitRank` gives the sum of dimensions.
  `Geo.degeneration_nonneg_of_orbitRank` gives the signed class expansion.
- `StanleyConj.GeoOrbitRankEquality`, same commit.
  `Geo.maxOrbitRank_map_le` bounds the orbit rank by the slice dimension.
  `Geo.slice_dim_eq_maxOrbitRank` and
  `Geo.orbitRankCriterion_iff_of_full_rank` give equality and the converse
  for the dimension test when the ambient rank equals the cone dimension.
- `StanleyConj.StanleySumJackAtOne`, commit `5bb1c9241737427330e5dfda7f9f98527a54aa70`.
  `UnionCorr.StanleySum.AtOne.specialize_jackJ` identifies the polynomial
  lift at one with the hook product times the Schur function.
  `UnionCorr.StanleySum.jackAtOne_holds` proves the existing hypothesis
  for every triple, supplying the sign argument of Corollary 10.2 of
  the merged union note.
- `StanleyConj.UnionOrbitRank`, commit `163f388a5a575b369c9bd41c8ba585b2fa4e16a4`.
  `Geo.natPoly_mdeg_of_orbitRank` specializes the signed class.
  `UnionCorr.JackConeModel.signed_jackPair_of_orbitRank` restores the
  exterior and chart factors. The size condition, the signed coordinate
  and exterior specializations and the comparison with the triple's
  tangent-cone class are explicit hypotheses.
  `UnionCorr.JackConeModel.jackPair_natPoly_of_orbitRank_of_even` uses
  rank parity, while
  `UnionCorr.JackConeModel.jackPair_natPoly_of_orbitRank` uses
  nonnegativity of the Schur coefficient. Both conclude membership in
  ℕ[α] for the norm-cleared pairing. This commit adds the four umbrella
  imports and updates the status in `HIGHLIGHTS.md`.

### Verification and dependencies

The four modules built with the pinned toolchain. Kernel replay with
the following targets passed.

```sh
lake build StanleyConj.GeoOrbitRankEquality StanleyConj.UnionOrbitRank
lake env leanchecker --verbose StanleyConj.GeoOrbitRank StanleyConj.GeoOrbitRankEquality StanleyConj.StanleySumJackAtOne StanleyConj.UnionOrbitRank
```

`#print axioms` and `#sorry_deps` from `tools/SorryDeps.lean` showed
only the standard axioms and no admissions for the rank and dimension
results and for the Jack specialization at one. The expansion and its
specialization use two existing cited results in `GeoExternal`.

- `Geo.knutson_miller2005_thm_i_7_1_additivity_multidegree`
- `Geo.knutson_miller2005_thm_d_positivity_multidegree_prime`

The Jack application additionally uses both mixed admissions from
`UnionJackTheorem`. They contain the published inputs and the local
arguments on the product of stratum classes and the translation of
Nakajima's fixed-point formula, Theorems A.2 and A.6 of the merged note.

- `UnionCorr.costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes_holds`
- `UnionCorr.nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi_holds`

The full `lake build` passed with 9,275 jobs. The checks in
`scripts/audit.sh` and `tools/check_layers.sh` passed.
`python3 scripts/sorry_report.py --strict --log /private/tmp/GSGRankFinal.log`
reported the same 19 admissions, 17 cited and two with local arguments.
The output of `lake env lean scripts/Highlights.lean` matched
`scripts/highlights.expected`. The SageMath replay above passed again on
the four batches, including all 159 quadratic models.

The next step is to give a class comparison and compute the ranks for
a family satisfying the inequality. The three alternating examples in
§§2–4 of the positivity note use the dimension test directly. Their
quotient cones have dimension 21 and rank eight, so they cannot satisfy
the rank inequality. The chamber classification remains a written proof.
