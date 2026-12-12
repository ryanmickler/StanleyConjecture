# Geometric symmetry groups of quadratic models

On 12 December 2026, the search found an alternating-matrix model with Weyl group
$S_7$ at three LR-3 triples and a signed action on a hexagon at three LR-4 triples.
For the three alternating examples the full tangent-cone calculation is now
complete. The [computer-assisted proof](../alternating_tangent_cone.md)
identifies the additional cubic equations and proves that the groups are
unchanged. The hexagon calculation still concerns the quadratic model.

Branch `codex/geometric-group-search`, code commit `7749b2ad536c04adeb65fa6203cea05eadd633e0`.
The alternating-cone proof and code are at `1750b75bdb468aea3bedacd2afe5352d2784fbd3`.
This effort owns `tools/gsg*.py`, `checks/gsg*.py`, the proof and this note. It adds no Lean statements, proofs or admissions.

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

$$ (A,B)\longmapsto (gAg^{\mathsf T},\ d\,g^{-\mathsf T}Bg^{-1}) $$

preserve the ideal. Their kernel is $\{(I,1),(-I,1)\}$. They normalize the
35-dimensional additive group of shears $B\mapsto B+\iota_A\tau$ for
$\tau\in\bigwedge^4 V^*$. The check verifies all 35 basis shears by
substitution. The change in $AB$ is linear in the shear parameter, so it
also verifies their span. Contraction with all bivectors detects every
four-form. The two groups intersect trivially, giving a connected group
of dimension 50 + 35 = 85. This exhausts the Lie dimension. The diagonal
stabilizer is connected, and all seven-index permutations lift in $GL(V)$.
Every component meets the normalizer by conjugacy of maximal tori in
the identity component. Thus the model stabilizer is connected and equals

$$ (\bigwedge^4 V^*,+)\rtimes\left((GL(V)\times\mathbb C^*)/\{(\pm I,1)\}\right). $$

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
Weyl group is $(C_2)^6\rtimes\operatorname{Dih}(6)$, where the second
factor acts on the vertices of a hexagon.

## Survey and verification

The scan for output sizes 10 through 15 gave 130 triples. It found one
additional linear equation by brackets at 15 of them. All 130 passed
the vertex and coisotropy checks. The count column groups these triples by
coordinate count and quadratic rank only. The group calculation applies
to the displayed representative alone. Reproduce each row with
`sage -python -B tools/gsg_search.py --triple` followed by its first column.
The scan through size 12 computed the model Weyl groups for all 13
selected triples, giving order 1152 ten times, 768 twice and 1440 once.

| Arguments | LR | Coordinates | Quadrics | Count | GSG dim | Rank | GWG order |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3,2,1 3,2,1,1 4,4,2,2,1` | 3 | 34 | 80 | 14 | 98 | 9 | 144 |
| `2,1,1 3,2,1 4,3,2,1` | 3 | 34 | 83 | 61 | 101 | 9 | 1152 |
| `3,2,1,1 4,2,1 5,4,2,2,1` | 4 | 40 | 115 | 1 | 165 | 10 | 32 |
| `3,2,1,1 3,2,2,1 4,3,3,2,1,1,1` | 4 | 40 | 118 | 1 | 168 | 10 | 64 |
| `3,2,1 3,2,1 5,3,2,1,1` | 4 | 40 | 119 | 20 | 169 | 10 | 768 |
| `3,2,2 4,2,2 5,4,3,2,1` | 3 | 42 | 84 | 3 | 85 | 8 | 5040 |
| `2,2,1,1 2,2,1,1 3,3,2,2,1,1` | 3 | 42 | 91 | 3 | 114 | 8 | 1440 |
| `3,2,2 4,3,1 5,4,3,2,1` | 4 | 46 | 122 | 6 | 154 | 10 | 288 |
| `2,2,1,1 3,2,1,1 4,3,2,2,1,1` | 4 | 46 | 126 | 7 | 165 | 9 | 192 |
| `3,2,1,1 3,2,2,1 5,3,3,2,1,1` | 5 | 48 | 142 | 2 | 204 | — | — |
| `3,2,1,1 3,2,1,1 5,3,2,2,1,1` | 5 | 48 | 145 | 4 | 207 | 10 | 96 |
| `3,2,1 4,2,2,1 5,4,3,2,1` | 6 | 50 | 38 | 2 | 39 | — | — |
| `3,2,1,1 4,3,1 5,4,3,2,1` | 5 | 50 | 164 | 3 | 231 | 12 | 288 |
| `3,1,1 4,3,2,1 5,4,3,2,1` | 6 | 52 | 49 | 1 | 51 | 11 | 115200 |
| `2,1,1,1 4,3,2,1 5,4,3,2,1` | 4 | 52 | 174 | 1 | 201 | 11 | 28800 |
| `2,2,1 4,3,2,1 5,4,3,2,1` | 5 | 54 | 76 | 1 | 104 | — | — |

Dashes mean that the rational splitting search left repeated torus weights.
The Lie dimension is still exact. A record with `unresolved` sets the exit
status to 1 after processing the rest of the batch.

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

The next target is the 40-coordinate signed hexagon model. Test cubic
initial forms on its symplectic quotient and determine the components of
the ideal they give together with its 119 quadrics. For the other survey
entries, the table reports the groups of the specified quadratic models.
The general CLI continues to compute only those models.
