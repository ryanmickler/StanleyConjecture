# An alternating tangent cone with geometric Weyl group $S_7$

**Computer-assisted result, 12 December 2026.** Over the complex numbers take
$T=(\mu,\nu;\lambda)$ with

```math
\mu=(3,2,2),\qquad \nu\in\{(4,2,2),(3,3,2),(3,3,1,1)\},\qquad \lambda=(5,4,3,2,1).
```

For each T the tangent cone of the union correspondence at the monomial
triple is linearly isomorphic, as a scheme, to $\mathbb A^9\times K$.
For $V=\mathbb C^7$, write A for an alternating bivector on V and B for an
alternating two-form on V. In the 42 coordinates of the two matrices, K has ideal

$$ I=\big(\mathrm{Pf}_4(A),\ AB,\ \mathrm{Pf}_6(B)\big). $$

Here $\mathrm{Pf}_k$ denotes all principal Pfaffians of order k,
and a matrix in the list denotes all its entries. The 35 Pfaffians of A
and the 49 entries of $AB$ give the 84 quadrics. The seven cubic Pfaffians
of B are essential. Omitting them admits the extra component $A=0$ with
arbitrary B. The vertex is precisely the nine-dimensional affine factor.

The linear stabilizer of K is connected, of dimension 85 and rank 8.
The geometric Weyl group is $S_7$, acting on both matrices by the same
permutation of the seven indices. Swapping μ and ν or transposing all
three diagrams gives the corresponding statements by exchanging the
input factors or the two coordinates of the plane.

The proof below uses exact computations over $\mathbb Q$. It requires no
formula for the Jack or Macdonald coefficient. It is a mathematical proof
with a SageMath calculation and has not been formalized in Lean.

## Conventions and reproduction

Use the union correspondence of *The Littlewood–Richardson coefficient of
a triple as a local invariant of the union correspondence on Hilbert schemes
of points*, merged note of 9 December 2026 in
`hidden_structure_2/union_correspondence_note.tex`, §2, Lemma 2.2 (i)–(iii),
p. 3. The local arguments below use the disjoint graph directly. We use the definitions of
the vertex, GSG and GWG in `hidden_structure_2/positivity_notes.md`,
§58.1 and Lemma 58.2, terminology of 9 December. The construction of the
quadratic model is documented in the [survey](../progress/geometric_group_search.md).
The cubic calculation and identification of the entire ideal are additional
steps.

From the repository root, with SageMath 10.9, run

```sh
sage -python -B checks/gsg_alternating_cone.py
```

[The check](../../checks/gsg_alternating_cone.py) runs all three triples.
It invokes [the alternating change of basis](../../checks/gsg_alternating.py),
[the border calculation](../../tools/gsg_jets.py) and
[the stabilizer calculation](../../tools/gsg.py). The code verifies the finite
matrix computations and the Gröbner basis assertions.

## 1. The monomial triples and the local form

A box in row j and column i, counted from zero, represents $x^i y^j$.
The correspondence is the reduced closure of the graph of union of two
disjoint sets of 7 and 8 distinct points. It is irreducible of dimension 30.
To exhibit the fixed points in this closure, take the lists

$$ X=(6,9,0,2,4,3,5,1),\qquad Y=(7,5,3,4,1,2,8,0). $$

For each box take the point $(t X_{h+i},t Y_{h+j})$, with $h=0$ for μ
and $h=4$ for ν. At nonzero t the 15 points are distinct. On either lower
set the Newton products

$$ \prod_{a < i}(x-t X_{h+a})\prod_{b < j}(y-t Y_{h+b}) $$

for border monomials vanish at all the points of that set. They give the
monomial ideal in the limit, since their leading monomials leave exactly
the required number of boxes. For the union, `grid_check` evaluates all
monomials of total degree below five at $t=1$. The determinants, in the
order of ν above, are

$$ 7012067197530931200,\qquad 737250055815168000,\qquad -465566981160960000. $$

Consequently those 15 monomials are a basis. The coefficients expressing
each monomial of degree five in terms of basis monomials of degree d scale
by $t^{5-d}$. They all vanish at zero, giving precisely the staircase λ.

In each border chart take the coefficients expressing the border
monomials in the box basis. From here on X and Y denote multiplication by
x and y in that basis. The matrices must commute. Conversely, if they
commute, evaluation on the vector for 1 sends each box monomial to its
own basis vector, by multiplication within the diagram. This constructs the quotient with
that basis over any coefficient algebra. Thus the commutators give the
ambient chart equations.

The common kernel of the linear parts of the three sets of commutators has
dimension 60. The product of the three loci of distinct points has
dimension 60 and the grid specializes into the chart. Hence the ambient
product is smooth at the triple. The alternating form $\omega$ is the sum
of $\mathrm{tr}(dX\wedge dY)$ on the two inputs minus that form on
the output. Its rank on this tangent space is 60. On the distinct-point
locus simultaneous diagonalization gives the sum of the point forms
$dx_i\wedge dy_i$ in each factor. Indeed the off-diagonal parts from
varying the basis are commutators with the two diagonal matrices and
cancel in the trace. The form therefore vanishes on the graph of union,
which has half the ambient dimension.

## 2. Initial equations and the vertex

Work in the smooth ambient germ, with its nondegenerate form. Let J be the
homogeneous ideal of the tangent cone in the ambient tangent space. The
bracket of two functions vanishing on the correspondence vanishes on the
dense smooth graph, since its tangent spaces are Lagrangian. It vanishes
on the reduced closure. For functions of orders a and b, the term of
degree $a+b-2$ in their bracket is the bracket of the lowest forms for
the constant tensor $\omega(0)^{-1}$. This term can be zero. It follows
that J is closed under brackets of its elements.

In addition to the commutators, use the border reductions of

$$ I_\mu I_\nu\subseteq I_\lambda\subseteq I_\mu\cap I_\nu $$

and the trace of $X^i Y^j$ on the output minus the two input traces,
for $1\le i+j\le15$. These equations hold on the disjoint locus. Only
their vanishing on the correspondence is required.

For all three triples their linear parts, including those of the
commutators, have kernel L of dimension 51 in the border parameters.
This is a subspace of the smooth ambient tangent space. The restriction
of $\omega(0)$ to L has rank 42, so its radical R has dimension 9 and is
the full symplectic orthogonal of L. The annihilator of L in the ambient
cotangent space consists of known linear equations in J. Their Hamiltonian
vectors span R. Consequently J is stable under all directional derivatives
along R.

This last fact concerns the **entire** ideal. After restriction to L, write
a homogeneous element as a polynomial in the R variables. Differentiating
to the maximum degree in those variables puts each coefficient of that
degree into the ideal, since factorials are invertible. Subtract those terms
and repeat. Thus the cone is the product of R and its restriction to any
linear complement of R in L. This argument allows further unknown equations.

The code chooses a section S of $L/R$ in the border parameters. It verifies
that S lies in L and that its 42 columns together with R span L directly.
The quadratic parts of constant linear combinations with linear part zero
have rank 44 on L. Their restrictions to S generate an 84-dimensional
space under the bracket of the restricted form. To see why this computation
is valid, these quadrics on L are invariant along R. At a point of L their
ambient Hamiltonian vectors therefore belong to the symplectic orthogonal
of R, which is L. The induced bracket on the quotient is computed by
inverting the form on S. This applies repeatedly. The script checks equality
of the resulting row space with the order-four Pfaffians of A and the
entries of $AB$, in the coordinates of the section.

## 3. Obtaining the seven cubics

The point of working to third order is that a change of the linear pivot
coordinates contributes to the cubic term. Merely setting the linear
equations to zero in the original cubics would miss that contribution.

Row reduce the equations through order three, with linear columns first,
then quadratic, then cubic. Each row is the truncation of a function
vanishing on the correspondence. Let P be the rows with linear pivots.
The linear parts have an identity matrix in the pivot columns. Their zero
locus to first order is L. The actual equations P define a smooth germ
in the border parameter space, containing the correspondence. In free
coordinates on L its graph is

$$ z=u+C(u)+O(\lVert u\rVert^3),\qquad u\in L. $$

Only the pivot coordinates of C can be nonzero. They are the negatives of
the quadratic terms of the pivot rows evaluated at u. A remaining row
with quadratic part q and cubic part f restricts to this graph as

$$ q(u)+f(u)+dq_u(C(u))+O(\lVert u\rVert^4). $$

Take combinations for which $q\rvert_L=0$. Their cubic terms belong to the
initial ideal on L, since passage to the graph identifies tangent spaces
by the linear inclusion of L. Restrict these cubics to S. Cancellation
of q is tested on all of L, even though the cubic terms only need to be
computed on S.

In `reduced_cubics` the first block consists of the quadratic coefficients
on L. The second block consists of the cubic coefficients on S, reduced
modulo the span of products of the 84 known quadrics with the 42 variables.
This span has dimension 3,087. Row reduction leaves exactly seven independent
rows with zero first block. Their reduced row space is **equal** to the row
space of the seven order-six Pfaffians of B. The comparison uses the signed
Pfaffian expansion, including all coefficients. Thus the ideal of the cone
on S contains I.

## 4. Primality and equality of schemes

Write $a=A_{01}$, with indices starting at zero. The calculation in
`prime_check` uses weighted degree reverse lexicographic order on the
upper entries of A followed by those of B, in lexicographic order on
pairs in each block. An entry with indices $i < j$ has weight
$100+(j-i)(7-j+i)$, except that a has weight 1. The exact Gröbner
basis computation over the rationals gives 396 leading monomials. Sage
also verifies the Gröbner basis criterion on that list. None of the
leading monomials is divisible by a.
Thus multiplication by a is injective modulo I. Indeed it sends any
nonzero normal form to a nonzero sum of standard monomials. The same
calculation applies after extension of scalars to the complex numbers.

On the open set where a is invertible, the Pfaffians on $0,1,i,j$ give

$$ A_{ij}=(A_{0i} A_{1j}-A_{0j} A_{1i})/a,\qquad 2\le i < j\le6. $$

These entries give a decomposable bivector, so all the order-four Pfaffians
vanish. The first two columns of A span a direct summand U of rank two.
Adjoining the last five standard basis vectors to these columns gives a
basis because the leading two-by-two minor is $a^2$. In this basis the
equation $AB=0$, equivalently $BA=0$, says that B is an alternating form
on $V/U$. The first two rows and columns of the form vanish, leaving ten
free entries. The order-six Pfaffians then vanish identically.

Thus localization gives a polynomial ring in the eleven parameters of A
and ten of B, with a inverted. The original ring injects into this domain.
Consequently I is prime and its quotient ring has dimension 21. The
tangent cone has dimension 30, the local dimension of the irreducible
correspondence. Removing R leaves dimension 21. Any nonzero
ideal in the 21-dimensional affine domain just obtained would lower the
dimension. The containment of §3 is therefore equality, including scheme
structure. In particular L is the actual tangent space, since I has no
linear equations. The common radical of the quadrics on S is zero by the
vertex calculation, so R is the entire vertex.

The ordinary Hilbert series of K is

$$ \frac{1+21t+147t^2+441t^3+631t^4+441t^5+147t^6+21t^7+t^8}{(1-t)^{21}}. $$

The check computes it from the leading monomials in the ordinary grading.
The generators are homogeneous for that grading. The nine free coordinates
increase the denominator exponent to 30. The numerator at 1 gives degree
1,851 and hence the Hilbert–Samuel multiplicity of the germ.

## 5. Why the symmetry group is unchanged

Every linear automorphism of K preserves the degree-two row space of I.
Conversely, the zero set of the quadrics consists of K and the linear
space $A=0$. Indeed at $A\ne0$ the plane argument of §4 applies after a
permutation of indices. K is irreducible and contains points with
$A\ne0$. The linear space contains points with B of rank six, which do
not belong to K. Thus these are the two components. K spans all 42
coordinates since its prime ideal has no linear part, and is the unique
nonlinear component. Every symmetry of the quadrics preserves K and hence
its prime ideal. This proves equality of the two linear stabilizers.

For clarity, here is the stabilizer argument for the quadratic equations.
The diagonal stabilizer is a connected torus of rank eight with distinct
coordinate weights, by the integer Smith calculation in `tools/gsg.py`.
It is a maximal torus since its centralizer in the full linear group is
diagonal. Every element of its normalizer permutes the coordinate lines.
The code bounds these permutations by the graph of monomial supports of
the intrinsic direct-sum blocks of the quadratic row space, as explained
in the [survey](../progress/geometric_group_search.md). The bound is 5,040.
Permuting the seven indices simultaneously on both matrices, with the
sign from reordering each pair, realizes this order. This gives the
geometric Weyl group $S_7$.

Solving the infinitesimal preservation equations for the 84 quadrics
gives Lie dimension 85. The maps for $g\in GL(V)$ and $d\in\mathbb C^*$,

```math
(A,B)\longmapsto (gAg^{\mathsf T},\ d\,g^{-\mathsf T}Bg^{-1}),
```

give a connected subgroup of dimension 50, with kernel
$`\{(I,1),(-I,1)\}`$. They normalize the shears
$`B\mapsto B+\iota_A\tau`$ for $`\tau\in\bigwedge^4 V^*`$.
For decomposable A the added form annihilates its image, so the shears
preserve K by primality. They form a 35-dimensional additive group
intersecting the first subgroup trivially. Together these groups exhaust
the identity component by dimension. Every component meets the normalizer
of the maximal torus, by conjugacy of maximal tori in the identity
component. All seven-index permutations have representatives in the
connected subgroup, and the diagonal stabilizer is connected. Hence the
full GSG is

```math
(\bigwedge^4 V^*,+)\rtimes\left((GL(V)\times\mathbb C^*)/\{(\pm I,1)\}\right).
```

## 6. The three plane actions

Write $(p,q)$ for $p\varepsilon_1+q\varepsilon_2$.
The coefficient of b in the reduction of m has weight
$\deg m-\deg b$. In the alternating section there are seven parameters
$s_i$ up to permutation. Put $u_{ij}=s_i+s_j$. Then

$$ \mathrm{wt}(A_{ij})=(u_{ij},1-u_{ij}),\qquad \mathrm{wt}(B_{ij})=(1-u_{ij},u_{ij}). $$

Each vertex has one weight (1,0) and one (0,1). The last column lists the
seven remaining weights by giving k for the weight $(k,-k)$.

| ν | Twice the seven parameters | Seven values of k |
| --- | --- | --- |
| (4,2,2) | −5, −3, −1, 1, 1, 3, 5 | −3, −1, −1, −1, 1, 1, 2 |
| (3,3,2) | −4, −2, 0, 0, 2, 4, 6 | −2, −1, −1, 1, 1, 2, 2 |
| (3,3,1,1) | −3, −1, 1, 1, 3, 5, 5 | −1, −1, 1, 1, 1, 2, 3 |

`plane_weights` checks each column of the section and a basis of R against
the border weights. It checks the pair-sum formulas for all 42 coordinates
and checks that the symplectic form pairs corresponding entries of A and
B with a common nonzero scalar.
