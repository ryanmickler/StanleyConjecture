# Geometric symmetry groups for 159 partition triples

The [catalogue](../checks/geometric_symmetry_catalogue.csv) gives one row
per triple. We determined the linear stabilizer dimensions, connected
reductive types, component groups and Weyl actions for **159 quadratic
models** over ℂ. We identified the **full tangent cones for 39 triples**. Seven use the
[vertical-strip theorem and scheme check](geometric_symmetry_groups.md#a-formula-for-four-or-five-occupied-columns).
The [group identifications](geometric_symmetry_groups.md) give the
central quotients, unipotent group laws and component actions for all
18 rows. Verified linear changes of coordinates identify each model
with its representative.

Write T = (μ, ν, λ) for a triple, with the output last. Each digit is one
part, so `322 422 54321` denotes μ = (3,2,2), ν = (4,2,2) and
λ = (5,4,3,2,1). The selection uses nonempty inputs, with sizes adding
to the output size N. We took LR coefficient at least two for N from 6
through 12, and at least three for N from 13 through 15. We kept one
representative under input exchange and simultaneous transposition,
and excluded empty rows or columns in either skew diagram inside λ.

## Reading the table

The pair n/q gives the number n of coordinates **after removing the
vertex** and the number q of independent quadrics. The group G is the
linear stabilizer of the resulting quadratic ideal. For a maximal torus
S of G, write W for the quotient of its normalizer by its centralizer.
On the rows marked **full**, G and W also give the geometric symmetry
group and geometric Weyl group of the tangent cone. The three alternating
examples need additional cubic equations to obtain this conclusion.

The triple of numbers d/r/u gives the dimension of G, its rank and the
dimension of its unipotent radical. The type is that of the derived group
of the connected reductive quotient. Its central torus has dimension
r minus the sum of the type indices, counting repetitions. The column π
gives the component group of G. The CSV columns `levi`, `lower_central` and `stabilizer`
give the structure from the [group table](geometric_symmetry_groups.md).
There `Ga` denotes the additive group and `U[n/q]` uses the unipotent
matrix group of the indicated row.

Here C₂ is cyclic of order two. Dih(k) is the dihedral group of order
2k. The wreath product H ≀ S₂ means that S₂ interchanges two copies of H.
Type D₆ has Weyl group the even signed permutations of six indices.

| n/q | Representative μ ν λ | Rows | d/r/u | Type | π | W up to isomorphism | Order | Evidence |
| --- | --- | ---: | --- | --- | --- | --- | ---: | --- |
| 20/35 | `21 21 321` | 27 | 36/6/0 | A₅ | C₂ | S₆ × C₂ | 1,440 | full |
| 32/66 | `22 321 4321` | 2 | 67/7/0 | D₆ | 1 | W(D₆) | 23,040 | full |
| 34/80 | `321 3211 44221` | 14 | 98/9/71 | A₂ + A₃ | 1 | S₃ × S₄ | 144 | model |
| 34/83 | `211 321 4321` | 61 | 101/9/68 | 2A₃ | C₂ | S₄ ≀ S₂ | 1,152 | 6 full via strip |
| 40/115 | `3211 421 54221` | 1 | 165/10/147 | 4A₁ | C₂ | Dih(4) × C₂² | 32 | model |
| 40/118 | `3211 3221 4332111` | 1 | 168/10/148 | 5A₁ | C₂ | C₂⁵ ⋊ C₂ | 64 | model |
| 40/119 | `321 321 53211` | 20 | 169/10/147 | 6A₁ | Dih(6) | C₂⁶ ⋊ Dih(6) | 768 | model |
| 42/84 | `322 422 54321` | 3 | 85/8/35 | A₆ | 1 | S₇ | 5,040 | full with cubics |
| 42/91 | `2211 2211 332211` | 3 | 114/8/76 | A₅ | C₂ | S₆ × C₂ | 1,440 | model |
| 46/122 | `322 431 54321` | 6 | 154/10/124 | A₁ + A₂ + A₃ | 1 | C₂ × S₃ × S₄ | 288 | model |
| 46/126 | `2211 3211 432211` | 7 | 165/9/140 | 2A₁ + A₃ | C₂ | C₂³ × S₄ | 192 | model |
| 48/142 | `3211 3221 533211` | 2 | 204/9/191 | 2A₁ | C₂ | Dih(4) | 8 | model |
| 48/145 | `3211 3211 532211` | 4 | 207/10/191 | 3A₁ | Dih(6) | C₂ × (C₂³ ⋊ S₃) | 96 | model |
| 50/38 | `321 4221 54321` | 2 | 39/7/18 | A₁ + 2A₂ | C₂ | C₂ × (S₃ ≀ S₂) | 144 | model |
| 50/164 | `3211 431 54321` | 3 | 231/12/203 | 2A₁ + 2A₂ | C₂ | (C₂ × S₃) ≀ S₂ | 288 | model |
| 52/49 | `311 4321 54321` | 1 | 51/11/0 | 2A₄ | C₂³ | (S₅ ≀ S₂) × C₂² | 115,200 | too large |
| 52/174 | `2111 4321 54321` | 1 | 201/11/150 | 2A₄ | C₂ | S₅ ≀ S₂ | 28,800 | full via strip |
| 54/76 | `221 4321 54321` | 1 | 104/7/77 | A₄ | C₂ | S₅ × C₂ | 240 | model |

## Comparisons and actions

* At 42/84, the three choices of ν are 422, 332 and 3311. In each case
  S₇ acts on two copies of the 21 unordered pairs, with the same permutation
  of the indices on both. For V = ℂ⁷ the full group is

  $$ G=(\bigwedge^4 V^*,+)\rtimes\left((GL(V)\times\mathbb C^*)/\{(\pm I,1)\}\right). $$

  The additive group consists of shears by contraction with a four-form.
  The [proof, §§3–6](alternating_tangent_cone.md) gives the equations,
  the additional seven Pfaffians, and the three different plane actions.
* The 40-coordinate models have the same rank. At 40/115 the involution
  interchanges two of the four A₁ factors. At 40/118 it interchanges two
  disjoint pairs among five. At 40/119 the six factors occupy the vertices
  of a hexagon. Its dihedral group acts faithfully on them. The full
  permutation group on the weights has orbits of sizes 12, 12 and 16.
  At 48/145 the dihedral group acts on three factors through S₃.
* The two groups of order 288 have different actions. At 46/122 the
  stabilizer is connected and the weight orbits have sizes 2, 2, 3, 3,
  12, 12 and 12. At 50/164 the second component interchanges both pairs
  of equal factors. The orbit sizes are 4, 4, 9, 9, 12 and 12.
* For output 54321 and input 4321 the other input can be 311, 2111 or
  221. The respective orders are 115,200, 28,800 and 240. In the first
  two cases the type is 2A₄. The first has orbits of sizes 2 and 50.
  The second has two fixed weights and two orbits of size 25. The first
  is a useful test of the limits of the quadratic calculation.

## Which cones have been identified?

The conventions are those of `hidden_structure_2/positivity_notes.md`,
§58.1 and Lemma 58.2, working note of 9 December 2026. The
[progress note](progress/geometric_group_search.md) gives the source
digest and the chart references. All assertions here about the new
calculations are computer-assisted mathematical arguments. No Lean proof
is claimed.

### The 29 selected triples of LR coefficient two

[The LR-two check](../checks/gsg_lr_two_cones.py) proves that the quadratic
ideal gives the full cone in each of these cases. The 27 cases of type A₅
have degree 42 and dimension 10 after removing the vertex. The two cases
of type D₆, `22 321 4321` and `321 321 4422`, have degree 286 and dimension
16 after removing the vertex.

For each triple take the integer grid consisting of the boxes of λ, with
columns and rows starting at zero. The program finds a subset for μ and
uses the complement for ν. It prints the indices of the subset in row
order and two positive integers a and b between 1 and 12. In all three
charts the matrix evaluating the box monomials at the corresponding
points is invertible. For every border monomial of exponent m the check
expresses its evaluation in that basis. Each box exponent e with nonzero
coefficient satisfies

$$ (a,b)\cdot(m-e)>0. $$

On scaling x and y by the corresponding powers of t, this difference is
the exponent of t multiplying that coefficient. Thus all border
coefficients tend to zero. The point sets are disjoint for nonzero t,
so this gives the required monomial point in the reduced graph closure.
The graph is irreducible of dimension 2N. The product of the three
ambient charts has tangent dimension 4N by the commutator calculation
and the triple lies in the closure of the product of the distinct-point
loci. It is smooth there, and the check verifies nondegeneracy of
the signed trace form on that tangent space.

The argument of [§§1–2 of the alternating proof](alternating_tangent_cone.md)
now applies. On the disjoint graph the signed trace form vanishes. Hence
the initial ideal is closed under the constant Poisson bracket. The
linear and quadratic equations produced by the border calculation and
its bracket closure vanish on the entire tangent cone as a scheme. The
common vertex of the quadrics has dimension 2N − n/2.

To prove equality, let I be the quadratic ideal on the n remaining
coordinates. A Gröbner basis check finds a coordinate z dividing none
of its leading monomials. Multiplication by z preserves standard
monomials and is injective modulo I. At z = 1 row reduction on the terms
involving z solves for n/2 distinct variables by successive polynomial
substitutions. Every original quadric becomes zero after these
substitutions. Thus the slice is a polynomial affine space of dimension
n/2 − 1. Homogeneity identifies the localization with a Laurent
polynomial extension of its coordinate ring. The injection into this
domain proves primality, also over ℂ. The Hilbert series of the leading
ideal gives the stated degrees.

Restoring the vertex gives an irreducible reduced scheme of dimension
2N. The tangent cone has this same dimension by the local dimension of
the graph closure. A proper closed subscheme would have smaller dimension
since the coordinate ring is a domain. This proves equality and, as the
quadrics have zero common vertex on the quotient, identifies the vertex.

### The signed hexagon

[The hexagon check](../checks/gsg_hexagon_cubics.py) tests both inputs
321 and outputs 5421, 43221 and 53211. The first two are transposes,
so only the latter two rows appear in the catalogue. For each output the
119 quadrics generate a nonreduced ideal I of dimension 20 and degree
372. The script prints a quadric f outside I with its square in I. The
ideal obtained by adjoining f has a squarefree initial ideal and is
therefore radical. It equals the radical of I, with dimension 20 and
degree 336. The colon ideal of I by f is reduced of dimension 20 and
degree 36. It is obtained by adding the 12 variables occurring in the
48 monomial quadrics.

Every symmetry of I preserves its radical. Both groups have dimension
169 and therefore the same identity component. In each group the
diagonal torus is maximal and its centralizer is connected. The two
normalizers induce the same order-768 permutation group. Every component
meets the normalizer, so the stabilizers agree. Cancellation through order
three of the tested border equations gives no additional cubic on the
chosen section modulo the quadrics. This calculation does not determine
the full tangent-cone ideal or decide whether f vanishes on it.

### A model of excessive dimension

At `311 4321 54321`, the [orbit check](../checks/gsg_dimension_gap.py)
uses the same grid construction as §1 of the alternating proof. Its
evaluation determinant is −73,952,551,895,040,000. The actual cone has
dimension 30. The model has four free vertex coordinates. The monomials
of its 49 quadrics on 52 further coordinates form a bipartite graph with
26 vertices on each side. Fixing the first side gives a linear system
on the other side. At the rational solution constructed in the check,
the infinitesimal orbit has rank 27 and the Jacobian has nullity 27.
Thus the orbit alone has dimension 27 in characteristic zero. Restoring
the vertex gives dimension at least 31. More equations are required.
The dimension argument does not specify their degrees or decide which
symmetries preserve the actual cone.

## Recovering the groups

[The catalogue program](../tools/gsg_catalogue.py) applies the
[quadratic stabilizer calculation](../tools/gsg.py) independently to
every selected triple. The Lie algebra consists of matrices whose
induced derivations preserve the quadratic row space. We use the trace
form on this algebra to distinguish reductive roots from other Lie
weights.

Indeed, in a composition series of the coordinate representation of the
connected group, its unipotent radical acts trivially on the successive
quotients. Its Lie algebra is strictly block triangular there and pairs
to zero with the whole algebra. Conversely the kernel of the action on
the associated graded is unipotent, so the induced representation of
the reductive quotient has faithful differential. Its trace form is
nondegenerate. On a maximal torus it is a sum of squares of weights,
positive definite on the real cocharacter space. Invariance makes its
kernel an ideal. Any nonzero ideal of the reductive Lie algebra would
meet the Cartan subalgebra. This proves the trace-kernel assertion.

For the connected diagonal group S, the rank of the trace pairing at
weight zero equals the dimension of S on every row. This rank is the
dimension of its centralizer in the reductive quotient, since taking
S-invariants is exact. Hence S is maximal. Opposite nonzero weights
pairing nontrivially give exactly the roots. Write M for the coordinate
weight matrix, including multiplicities. The metric on characters
is the inverse of the Gram matrix of its columns. We choose positive
roots lexicographically, find the indecomposable ones, check their
Cartan integers and root counts, and realize their reflections on the
distinct rows of M. These generate the connected Weyl group.

For 154 triples the torus weights are distinct. The monomial normalizer
test is described in the [progress note](progress/geometric_group_search.md).
The five other triples occur at 48/142, 50/38 and 54/76. For those,
color each distinct weight by its multiplicity and norm. Color each
pair by its inner product, the Lie multiplicities of the two differences
as an unordered pair and the rank of the quadratic projection to the
product of those weight spaces. Every normalizer element preserves these
data. The resulting graph group contains the connected Weyl group with
index two.

For the identity permutation and one permutation outside the connected
Weyl group, start with the one-dimensional blocks. When a substitution
U on one block is known up to scale, every projected coefficient matrix
B between another block and this block must obey

$$ X^{\mathsf T} B U\in\text{the target projected subspace}. $$

This gives linear conditions on the unknown block X. Repeating the
calculation determines all blocks up to scalar in each of the ten tests.
The program solves the remaining diagonal coefficient equations by
Smith normal form and verifies invertibility and equality of the
quadratic row spaces by substitution. This realizes the full graph
bound. For the identity permutation the blocks are scalar, so the
centralizer is again diagonal. In all 159 cases the diagonal Smith
calculation has no torsion.

Every component of G meets the normalizer by conjugacy of maximal tori
in the identity component. Since the centralizer is connected, the
component group is the quotient of W by its connected Weyl subgroup.
The program multiplies each generator by simple reflections until it
preserves the positive chamber. It checks that these representatives
generate a complement and determines its permutation action on the
simple roots and their components. This gives the semidirect products
in the table. On type A chains a reversal acts on the symmetric group
by conjugation by the longest permutation. These reversals can be
absorbed into the connected Weyl subgroup when describing the abstract
group. Indeed the reversing permutations in the factors commute and
are permuted along with the factors, so correcting each generator by
its reversals respects multiplication. The actual weight permutations
retain the original actions.

## Reproduction and data

Run from the repository root with SageMath 10.9.

```sh
sage -python -B tools/gsg_catalogue.py --actions actions.jsonl > catalogue.csv
diff -u checks/geometric_symmetry_catalogue.csv catalogue.csv
sage -python -B checks/gsg_actions.py actions.jsonl
sage -python -B checks/gsg_strip_cones.py
sage -python -B checks/gsg_lr_two_cones.py
sage -python -B checks/gsg_alternating_cone.py
sage -python -B checks/gsg_hexagon_cubics.py
sage -python -B checks/gsg_dimension_gap.py
```

The CSV gives the vertex dimension, n, q, d, r, connected reductive
type, rank of its central torus, u, component group, both Weyl orders
and orbit lengths on **distinct** weights. The fields `diagram_order`,
`factor_order` and `moved_ranks` give
the orders of the chamber group's actions on simple roots and simple
factors, and the ranks of the factors moved. The evidence labels refer
to the separate checks above. The two radical checks in the CSV are
included in the 120 entries without a full cone identification.

Each JSON line contains one triple, its distinct torus weights, the
map from coordinate indices to weight indices, plane weights in
coordinate order, simple roots, corresponding reflections and generators
of the entire Weyl group. A permutation is the list of images of weight
indices starting at zero. For a repeated weight it permutes whole weight
spaces. For the defining quadrics, section and Lie matrices run, for example,

```sh
sage -python -B tools/gsg_search.py --triple 3,2,2 4,2,2 5,4,3,2,1 --details
```

The single-triple command stops the monomial test at repeated weights.
The catalogue program adds the block calculation for those cases. It
can also replay a complete set of detailed records with `--from-jsonl`.
The recorded survey used four batches of the same `compute` function
followed by this replay. It checked each entry separately.
