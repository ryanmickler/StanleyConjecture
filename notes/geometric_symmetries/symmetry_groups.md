# Linear groups of the 18 quadratic models

**Computer-assisted result, 12 December 2026.** The 159 triples in the
[catalogue](quadratic_models.md) give exactly 18 conjugacy
classes of linear stabilizers, comparing groups in the same ambient
dimension after removing the vertex. The class is determined in this
sample by the pair n/q of the number of coordinates and the number of
independent quadrics. We found and checked an invertible rational change
of coordinates from each quadratic ideal to its representative.

For 39 triples these are the geometric symmetry groups (GSGs) in the sense of
`hidden_structure_2/positivity_notes.md`, §58.1, working note of
9 December 2026. The [catalogue](quadratic_models.md) and
[alternating-cone proof](alternating_tangent_cone.md) explain why.
Seven identifications use the vertical-strip theorem below. For the 120 remaining triples we identify the group of the stated model.
In particular, 52/49 needs more equations, and its actual GSG is open.

## Group table

Every group in the table has a splitting over ℂ of the form

$$ G=U\rtimes(L\rtimes F). $$

Here U is the unipotent radical, L is a connected reductive subgroup
and F maps isomorphically to the component group. The last column gives
the dimensions of U and its successive lower central subgroups up to
the last nonzero term. A single positive number d means the additive
group of a d-dimensional vector space. For longer lists the actual
multiplication and both conjugation actions are specified by the matrix
construction below. These lists alone would not specify the groups.

Write T for the multiplicative group. Write P for a product of general
linear groups modulo **one common scalar**. Thus

```math
P(m_1,\ldots,m_k):=\left(\prod_i GL_{m_i}\right)/\{(tI_{m_1},\ldots,tI_{m_k}): t\in T\}.
```

The notation Dih(6) means the dihedral group of order 12. Each digit in
a partition represents a part. See the [CSV](../../checks/geometric_symmetry_catalogue.csv)
for all triples, their vertex dimensions and the individual formulas.

| n/q | Representative μ ν λ | Scope | L | F | U |
| --- | --- | --- | --- | --- | --- |
| 20/35 | `21 21 321` | **full** | Λ³GL₆ | C₂ | 0 |
| 32/66 | `22 321 4321` | **full** | T · HSpin₁₂ | 1 | 0 |
| 34/80 | `321 3211 44221` | model | GL₃ × GL₄ × T² | 1 | 71, 26 |
| 34/83 | `211 321 4321` | 6 via strip | P(4,4) × T² | C₂ | 68 |
| 40/115 | `3211 421 54221` | model | GL₂⁴ × T² | C₂ | 147, 97, 34, 4 |
| 40/118 | `3211 3221 4332111` | model | GL₂ × P(2,2,2,2) × T | C₂ | 148, 79, 35 |
| 40/119 | `321 321 53211` | model | hexagon group L below | Dih(6) | 147, 51 |
| 42/84 | `322 422 54321` | **full** | GL₇ × T | 1 | 35 |
| 42/91 | `2211 2211 332211` | model | Λ³GL₆ × T² | C₂ | 76 |
| 46/122 | `322 431 54321` | model | GL₂ × GL₃ × GL₄ × T | 1 | 124, 66 |
| 46/126 | `2211 3211 432211` | model | GL₂ × P(2,4) × T² | C₂ | 140, 55 |
| 48/142 | `3211 3221 533211` | model | GL₂² × T⁵ | C₂ | 191, 137, 82, 26, 5 |
| 48/145 | `3211 3211 532211` | model | GL₂³ × T⁴ | Dih(6) | 191, 119, 36 |
| 50/38 | `321 4221 54321` | model | GL₂ × P(3,3) | C₂ | 18 |
| 50/164 | `3211 431 54321` | model | GL₂² × GL₃² × T² | C₂ | 203, 131, 45 |
| 52/49 | `311 4321 54321` | too large | P(5,5) × T² | C₂³ | 0 |
| 52/174 | `2111 4321 54321` | full via strip | P(5,5) × T² | C₂ | 150 |
| 54/76 | `221 4321 54321` | model | PGL₅ × T³ | C₂ | 77, 2 |

### The 32 cones verified directly

**20/35.** The 27 examples have GSG the exterior-cube image of GL₆
extended by duality. The kernel of GL₆ on the third exterior power is
the scalar cube roots of unity. The 20 weights form a single orbit of
type A₅. Its stabilizer in S₆ has order 36, so the multiplicities of the
two values in the standard weight coordinates are 3 and 3. The simple
coroot pairings are 0 or ±1, giving the third fundamental representation.
The second component reverses the A₅ diagram and fixes homotheties.
In the exterior basis a duality takes each triple of indices to its
complement with the orientation sign. Its square is −I, so multiplying
by a square root of −1 gives an involution. This duality represents the
second component because it implements the same outer action as the
computed lift. After an inner correction the two maps differ by a
scalar by irreducibility.

**32/66.** At `22 321 4321` and `321 321 4422` the GSG is the image of
Spin₁₂ in a half-spin representation together with the scalar torus.
The dot in the table denotes a product inside GL₃₂, with intersection
the scalar signs. The single orbit of 32 weights has simple coroot
pairings in 0 and ±1. In the D₆ realization by even signed permutations,
the same bound applies to all pairwise sums and differences of entries.
An integral dominant weight satisfying this bound is zero or has orbit
size 12. Half-integral coordinates must all have absolute value 1/2.
These give the two half-spin choices, equivalent here by exchanging the
end nodes. There is one orbit with multiplicity one, hence the
representation is irreducible and the central torus acts by scalars.

**42/84.** With V of dimension seven, the natural description for all
three examples is

```math
G=(\bigwedge^4 V^*,+)\rtimes\left((GL(V)\times T)/\{(\pm I,1)\}\right).
```

The [alternating proof, §5](alternating_tangent_cone.md) describes the
shears and the action. The abstract L in the table agrees with this
quotient. The following map of GL₇ × T to itself is surjective with
kernel the indicated two elements, as one checks on the center and on SL₇.

```math
(g,t)\longmapsto\left(t\det(g)\,g,\ t^2\det(g)^2\right).
```

### A formula for at least four occupied columns

Let ν be the hook consisting of a row of length two and s − 2 further
rows of length one. Suppose λ/μ is a vertical strip of s boxes in
n distinct columns, with n ≥ 4. Inputs may be exchanged.
The [uniform proof](hook_matrix_cone.md) gives the **full GSG**

$$ G\simeq \mathbb G_a^{d_n}\rtimes\left((P(n,n)\times T^2)\rtimes C_2\right),\qquad d_n:=2n^2+\binom{n}{2}^2. $$

For n = 4 and 5 this gives dimensions 101 and 201 and Weyl groups
S₄ ≀ S₂ and S₅ ≀ S₂ respectively. Among the
catalogued triples the four-column cases are `211 321 4321`,
`2111 3211 43221`, `2111 3221 43321`, `2111 3321 44321`,
`21111 32111 432221` and `21111 32211 433221`. The five-column case is
`2111 4321 54321`. For the other 55 entries at 34/83 the same group
description applies to the quadratic model.

**Manuscript input.** The working note *The factorization of King, Tollu
and Toumazet and the tangent cones of the union correspondence*, 8 December
2026, `hidden_structure_2/ktt_tangent_cones_note.tex`, Theorem 2.3(i)–(iii),
pp. 3–4, gives membership and identifies the cone modulo its vertex with
the one at the origin of the graph closure

```math
Y_n:=\overline{\{(a,A,B,b): b\ne0,\ A=\mathrm{adj}(B)/b,\ a=-\det(B)/b^2\}}.
```

Here A and B are square matrices of size n and a and b denote the pivot
coordinates. The proof reduces the strip to its n columns by a Schur
complement using Lemmas 2.1–2.2 and the germ comparison of
`window_germ_note.tex`, Theorem 1.3. We use this written theorem as an
input. The computation below checks the cone of the graph closure and
its group. It does not reprove the analytic germ comparison.

**Independent checks for n = 4 and 5.** The companion report *The lattice group and the
zeta characters from the tangent cone of the union correspondence*,
8 December 2026, `hidden_structure_2/zeta_symmetry_report.md`, §7 after
Theorem 7.1, proposes the ideal

$$ J=(bA,\ AB+abI,\ BA+abI,\ \text{all 2 × 2 minors of } A). $$

It reports a rational check for n = 4 and checks modulo 32003 for
n = 4, 5. Its automorphism calculation concerns vector fields preserving
the three components. Our [scheme check](../../checks/gsg_strip_cones.py)
works over the rationals for both n. It computes the group preserving J
and verifies linear equivalence with the respective representatives.

To compute the ideal of the closure, lift the equations for bA to
$bA-\mathrm{adj}(B)$, keep the two product equations, and add to
each minor the complementary minor of B with rows and columns interchanged,
multiplied by $a(-1)^{i+j+k+l}$ for rows i, j and columns k, l of
the original minor. These identities hold on the graph by the complementary
minor identity for the adjugate. On inverting b, the first equation
solves for A and the product equations solve for a. For the positive
grading

$$ w(a,A,B,b)=(6-n,2,1,n-3) $$

the lifted equations are homogeneous. In weighted degree reverse
lexicographic order with b last, no leading monomial of the computed
Gröbner basis contains b. There are 124 leading monomials at n = 4
and 346 at n = 5. Multiplication by b is injective, so the lifted ideal
is the contraction from the open graph and defines the closure.

The lowest ordinary forms of the lifts give J. For the second computation
give each variable of weight k the weight 2k − 1. On a w-homogeneous
polynomial this favors the lowest ordinary degree. The two ideals,
lifted and quadratic, now have **the same leading monomial ideal**, with
147 generators for n = 4 and 379 for n = 5. Hence the two quotient
rings have the same w-graded dimensions. The associated graded at the
origin preserves those dimensions since the filtration is finite on
each weight space. Thus containment of J in the tangent-cone ideal is
equality. Its vertex is zero. Indeed derivatives of bA force the b and
A entries of a vertex vector to vanish, and derivatives of the product
equations then force its B and a entries to vanish.

**Action.** For g and h invertible, and u and v nonzero scalars, L acts by

$$ (a,A,B,b)\longmapsto (v a,\ gAh^{-1},\ u hBg^{-1},\ u b/v). $$

The common scalar in g and h is the kernel. The involution transposes
both matrices. It acts on the pair of linear groups by interchanging
the two factors and taking inverse transposes. The additive group consists of the shears

$$ (a,A,B,b)\longmapsto(a+\ell(A),\ A,\ B+bB_0+\nabla f(A),\ b). $$

Here ℓ is any linear functional, B₀ any constant matrix and f any linear
combination of the 2 × 2 minors of A. Take the gradient for the
trace pairing. Both products of A with the gradient, in either order,
have entries in the minor ideal by differentiating the left and right
matrix actions on minors. The other additions change the product equations
by multiples of bA. These shears commute, their parameters are independent,
and L and transposition normalize them. Their intersection with L is
trivial. The dimension of this connected subgroup is
$2n^2+1+d_n$, equal to the checked Lie dimension in both finite cases.
For general n the [classification](hook_matrix_cone.md#3-exhaustion-of-the-group)
proves equality by determining all possible linear transformations. The
transposition exchanges the simple factors of the connected reductive
quotient and hence lies outside the identity component. The order of
the full Weyl group and the connected diagonal centralizer give
exactly two components, proving the formula.

The source files checked on 12 December 2026 have SHA-256 digests
`5595d986f56c2239786d061c900123a96adc22eed75750ac0e9faf5806bb047a`
for the factorization note and
`ea2cafa21d9cdbe1a360353f859f4c3bfb4ce1d136b1898b0debac30b45479ed`
for the zeta report.

### The central quotient for the signed hexagon

For 40/119 let E consist of six signs with product 1. Order the factors
in three pairs as explained below. Write e for an element of E and define

$$ \chi(e):=(e_1 e_2,\ e_3 e_4,\ e_1 e_3 e_5,\ 1). $$

Then the connected reductive subgroup has the abstract description

```math
L\simeq (SL_2^6\times T^4)/\{((e_i I_2)_i,\chi(e)): e\in E\}.
```

The central kernel has order 32. Its intersection with the product of
the special linear groups consists of four elements, given by changing
the signs of any two whole pairs or none. The commutator subgroup of U
is central of dimension 51. The dihedral group permutes the six simple
factors as the vertices of a hexagon. Use the matrices for its action
on the central torus and on U.

## How the groups were identified

### Conjugating the models

The [group program](../../tools/gsg_groups.py) canonically labels the
colored graphs of the [catalogue](quadratic_models.md).
For multiplicity-one weights a graph correspondence specifies a
permutation. We solve for all scalar multipliers by Smith reduction.
For the five cases with repeated weights we solve the projected
quadratic constraints between the source and target blocks first.
In both cases we verify invertibility and exact equality of quadratic
row spaces after substitution over the rationals. This proves linear
equivalence of ideals, including their scheme structures. The changes
of coordinates need not intertwine the two plane actions. Different
rows in the same dimension have distinct stabilizer dimensions.

### The connected group

Use the maximal torus S and trace calculation from the catalogue.
By Mostow's theorem in characteristic zero, the identity component
has a Levi subgroup, which can be conjugated to contain S. We use the
statement in J. S. Milne, [*Algebraic Groups*, v2.00, 20 December 2015,
§§22.162–163, p. 428](https://www.jmilne.org/math/CourseNotes/iAG200.pdf#page=428).
Milne cites the existence theorem there without proof.

At every representative, the zero weight space of the Lie algebra has
dimension equal to the rank. Each root space of the reductive quotient
comes from a one-dimensional weight space in the full algebra. Thus
the Lie algebra of L containing S is forced. It consists of the torus
and these root spaces. Every element normalizing S normalizes L, since
connected complex algebraic subgroups are determined by their Lie
algebras. The remaining weight spaces give the trace kernel, the Lie
algebra of U. We compute its lower central sequence by taking the span
of matrix commutators with the original kernel at each step.

For each X in this kernel, exponentiation terminates at degree at most
n − 1. The exponential identifies the entire Lie algebra with U as a
variety, by Milne, [*Algebraic Groups*, v2.00, Proposition 15.31,
p. 258](https://www.jmilne.org/math/CourseNotes/iAG200.pdf#page=258).
Multiplication is ordinary matrix multiplication after exponentiation.

### Determining L beyond isogeny

The [connected group calculation](../../tools/gsg_levi.py) uses the integral
cocharacter lattice of S. In type A let B be the product of the simply
connected special linear factors, and let Z be the connected center of L.
Write H for the matrix of simple coroot columns and J for an integral
basis matrix of the simultaneous kernel of the simple roots. The
coroot for a root a is obtained from the inverse trace metric M by

$$ h_a=2M a/(a^{\mathsf T} M a). $$

The map from a maximal torus of B times Z to S has cocharacter matrix
formed by adjoining J to H. Smith form enumerates the kernel of this
map on rational vectors modulo integral ones. This is also the central
kernel of the covering of L by B times Z. On a chain for SL of size m
the scalar of exponent s/m has simple coroot coordinates

$$ (s/m,2s/m,\ldots,(m-1)s/m)\pmod{\mathbb Z}. $$

The program verifies this condition on every kernel element. Let C be
the projection of the kernel into the center of B, and D its intersection
with B. Projection to B is injective because Z embeds in L. The kernel
is therefore the graph of a homomorphism from C to Z with kernel D.

For clarity, these two subgroups suffice here to identify L up to
isomorphism. Two embeddings of a finite abelian group into a torus of
dimension z are equivalent under integral coordinate changes if z
exceeds the minimum number of generators of the finite group. To see
this, dualize to two generating lists of z characters. For each prime
power dividing the exponent, take the corresponding primary part.
Reduce the lists modulo the prime and change basis so that the first
entries are a minimal generating set. These entries generate the
primary part by successive lifting modulo powers of the prime. Eliminate
the other entries, then change the generators to any fixed minimal
list. The latter change is invertible because its reduction modulo
the prime is invertible. There is a spare zero entry, so a rescaling
there makes the change have determinant one. Combine the changes by the
Chinese remainder theorem. The resulting matrix lifts to an integral
matrix of determinant one by elementary elimination over the prime
power rings and lifting the elementary matrices.

Apply this to C/D. The strict inequality holds for all the type A
rows except 20/35, where C/D has order two and its embedding in T is
unique. We may also dualize individual SL factors. The resulting
possibilities are as follows.

* With C the entire center and D trivial, each general linear factor
  contributes one central torus coordinate. Extra torus factors split off.
* In the rows labeled P, C is again the entire center and D consists of
  equal scalars on the indicated factors, up to dualizing some factors.
  Its order is the greatest common divisor of their sizes. This is exactly
  the derived kernel for the common-scalar quotient. That quotient has
  connected center of dimension one less than the number of factors.
* For Λ³GL₆ the derived kernel has order three inside the order-six center
  of SL₆. For PGL₅ it is the full order-five center.
* For 40/119, C is the even sign subgroup. The three nonidentity elements
  of D each have four negative entries. The three complementary pairs
  are disjoint since the product of any two such elements also has four
  negative entries. Ordering the indices by these pairs gives exactly
  the kernel of the displayed map χ on E.

### Lifting the components

The chamber subgroup in the catalogue represents the component group.
A splitting on the Weyl group alone would not imply a splitting on G.
We lift generating involutions to rational matrices normalizing S.
For an elementary abelian group impose the square relations and pairwise
commutation. For the dihedral groups choose two involutions with product
of order six and impose their squares and the sixth power of the product.

Each lift can be multiplied on the left by an element of S. Move these
torus factors to the left in each relation using the action on weights.
The remaining product of the original matrices is diagonal since the
centralizer of S equals S. This gives multiplicative equations with
integral exponents for the required corrections. Smith form solves
them in all 18 cases, using at most rational square roots in the recorded
run. The program verifies the relations and preservation of the
quadratic ideal by exact matrix substitution.

[The separate check](../../checks/gsg_group_presentations.py) enumerates
the finite matrix group and verifies that it acts faithfully on the
weights and preserves the simple system. Its intersection with the
identity component is trivial because the connected Weyl group acts
freely on chambers. This supplies F in the group table. The check also
regenerates the Levi Lie algebra from the positive and negative simple
root matrices and torus by brackets, checks the trace kernel and compares
their sum to a fresh solution of the infinitesimal stabilizer equations.

## Reproduction and exact matrix actions

Run from the repository root with SageMath 10.9.

```sh
sage -python -B tools/gsg_groups.py > groups.json
sage -python -B checks/gsg_group_presentations.py groups.json
sage -python -B checks/gsg_strip_cones.py
sage -python -B checks/gsg_strip_groups.py
```

The first two commands also accept `--from-jsonl` with the same complete set
of detailed records used by the catalogue. The [progress note](../progress/geometric_group_search.md)
gives the batch procedure. The computations are over the rationals and
the group identifications are over ℂ. These are computer-assisted proofs,
with no Lean formalization.

Each entry of `models` in the JSON gives a representative group in
n coordinates. A sparse matrix is a list of triples
`[row, column, rational coefficient]` indexed from zero. The quadrics use
the same format for the coefficients of the products of two coordinates.

1. Form the diagonal torus by evaluating the monomials in `torus_weights`
   on a tuple of nonzero complex parameters, one parameter per column.
2. Generate L by this torus and the one-parameter exponentials of the
   positive and negative simple matrices in `root_generators`.
3. Form U by exponentiating arbitrary linear combinations of
   `unipotent_basis`. Generate F by `component_generators`. The group
   consists of the products of a matrix in U, one in L and one in F,
   in this order. All actions in the semidirect products are conjugation
   by the indicated matrices.
4. In `triples`, the field `to_representative` is the substitution matrix
   A in $x=A y$, where x denotes the triple's split coordinates and y
   the representative's. Thus the group in x coordinates is
   $A G A^{-1}$. The map from x to y on points is the inverse matrix.
   The original split coordinates come from the `--details` output
   of `tools/gsg_search.py`.
