# Geometric symmetry and the signs of the plane weights

**Written argument and exact calculations, 12 December 2026.** The alternating
cone in [the identification of three tangent cones](alternating_tangent_cone.md)
gives a test case. Its geometric symmetry group has rank eight after
removing the vertex. The two sign slices have complementary dimensions
in exactly four of the 64 chambers up to the geometric Weyl group.
All three triples give such chambers. For each of these triples the norm-cleared
Jack pairing is a nonnegative integral sum of products of 15 upper and
15 lower hooks. This argument does not prescribe one hook per box.

Section 3 gives the chamber criterion in every matrix size at least four.
Section 4 shows that the same cone admits other plane actions for which
the signed class has mixed coefficients. No partition triple is asserted
to realize those actions. The rank criterion in §1 has a Lean proof.
The alternating-cone results in §§2–4 are written arguments and exact
calculations.

## 1. What the torus can certify

Write $T=(\mu,\nu;\lambda)$, $N:=|\lambda|=|\mu|+|\nu|$ and
$g_{T}:=\langle J_\mu J_\nu,J_\lambda\rangle$. Assume that the monomial
point of T belongs to the union correspondence. Take the plane
cocharacter $\xi$ evaluating the two coordinate weights at 1 and −1.
Its positive and negative tangent spaces $V^\pm$ are respectively the
upper and negative lower hook directions. Write

$$ D_\pm:=\dim(TC_{T}\cap V^\pm),\qquad d_\pm:=\dim(𝔏\cap W^\pm_{T}), $$

where $𝔏$ is the correspondence and $W^\pm_{T}$ are the
attracting and repelling cells of the ambient product of Hilbert schemes.

We use the merged note *The Littlewood–Richardson coefficient of a triple
as a local invariant of the union correspondence on Hilbert schemes of
points* (6–7 December 2026, with Appendix F of 9 December),
§10, Proposition 10.1, p. 19 and Corollary 10.2, p. 21. These results
apply to the **cells**. The comparison with the tangent cone is

$$ 2N\le d_++d_-\le D_++D_-. $$

Indeed each cell intersection contracts to the monomial point, so we
can compute its dimension there. Its tangent cone lies in the intersection
of the two tangent cones, and each cell is smooth with tangent space
$V^\pm$. The lower bound is Proposition 10.1. Thus equality on the
right with 2N forces $d_\pm=D_\pm$. Corollary 10.2 then gives a
nonnegative integral sum for $g_{T}$ with $2N-D_+$ upper and $2N-D_-$
lower hooks per product. Excess on the right leaves the cell test open.

A linear vertex contributes its dimension to the sum of the two slice
dimensions, since none of its weights vanishes on $\xi$. Split it off
equivariantly. For the remaining cone X of dimension m the sufficient
condition becomes

$$ \dim(X\cap V^+)+\dim(X\cap V^-)=m. $$

In this formula the sign spaces refer to the remaining representation.
A torus in the GSG containing the plane action gives a weight decomposition.
All cocharacters with the same signs on its weights give the same two
spaces. The normalizer permutes them as the cocharacter varies in a Weyl
orbit, preserving the two dimensions. This is the use of the Weyl group
suggested for homogeneous varieties in the working notes on positivity,
§33 (7 December 2026). The alternating cone requires additional strata.

**A sufficient rank inequality.** Suppose X is irreducible. Let r be
the rank of an effective torus S acting linearly on X and containing the
plane action. Let $r_\pm$ be the largest ranks of the spans of the
weights whose components are simultaneously nonzero at some point of
the respective slices. Equivalently these are the maximum dimensions of S-orbits in
the two slices. Then the following inequality suffices for positivity.

$$ r_+ + r_- \le 2r-m. $$

In fact an irreducible component Z of a slice is S-stable. If the generic
orbit there has dimension s, a subtorus of dimension $r-s$ fixes Z
pointwise. Take $\dim Z$ algebraically independent regular functions on
Z. They lift to functions on X invariant under this subtorus by taking
the weight-zero parts of arbitrary lifts. There are also $r-s$ nonzero
eigenfunctions on X with independent weights on this subtorus, by
effectivity. Together the two sets are algebraically independent.
In a polynomial relation different monomials in the eigenfunctions have
different weights, and the coordinate ring of X is a domain. Thus
$\dim Z\le m-r+s$. Apply this on both sides and use the lower bound
above. When $r=m$ each slice dimension equals its maximum orbit
dimension, so the criterion is exact for the dimension test. For smaller
r the estimate may be too weak. For instance $2r-m=-5$ for the
seven-index alternating cone.

**Lean proof.** [GeoOrbitRank](../../StanleyConj/GeoOrbitRank.lean) works
with a prime polynomial ideal and rational character spans. It uses
the homogeneous grading for the rank calculation and a positive grading
with a chamber for the degeneration. These can be different gradings
preserving the same ideal. On the cone the maximum rank equals the
rank of the weights of all nonvanishing coordinate functions. On each
slice it is essential to require simultaneous nonvanishing.

The formal proof starts with independent coordinates on a slice. A
product of those coordinates cannot vanish everywhere, since then a
power would give a polynomial relation. The coordinates stay independent
on the cone. Adjoining a nonvanishing coordinate with weight outside
their span preserves independence. Indeed every relation would have to
be divisible by the new coordinate, since a homogeneous component with
a term omitting it could use only the old variables. Primality then
allows cancellation until there is no relation.

Let $`D'_+`$ and $`D'_-`$ be the dimensions on the quotient cone. Combining
the two bounds with the reverse dimension inequality for the degeneration
gives a sharper conclusion than just the dimension test.

$$ m+r_++r_-=2r,\qquad D'_+=r-r_-,\qquad D'_-=r-r_+. $$

These identities follow from `Geo.slice_dimensions_of_orbitRank`.
In particular strict inequality in the sufficient test is impossible.
[GeoOrbitRankEquality](../../StanleyConj/GeoOrbitRankEquality.lean) proves
the converse for the dimension test when $m=r$ by bounding orbit
closures on the possibly reducible slices. Neither dimension proof
uses an admission.

[UnionOrbitRank](../../StanleyConj/UnionOrbitRank.lean) states the required
class comparison in `UnionCorr.JackConeModel`. At the Jack specialization
one must identify the tangent-cone class with the chart tangent class
times the signed exterior factor and the model multidegree. The
sign-corrected exterior factor and coordinate weights must belong to
$ℕ[\alpha]$. The proof uses the library's degeneration theorem
on the model itself, so it needs no comparison with dimensions of cells.
One can fix the sign by parity computed from ranks, or by nonnegativity
of the Schur coefficient using
[the proof of JackAtOne](../../StanleyConj/StanleySumJackAtOne.lean).
The latter specialization is proved for all triples without admissions.
The pairing results use the two inputs for the union identity, the
product of stratum classes and the translated Jack fixed-point formula.
They also use additivity and positivity of multidegrees, which Lean
proves in
[GeoMultidegreeProofs.lean](../../StanleyConj/GeoMultidegreeProofs.lean).

## 2. Three applications with geometric Weyl group S₇

Take μ = (3,2,2), λ = (5,4,3,2,1) and ν as in the table. The [cone
identification, §§1–6](alternating_tangent_cone.md) gives membership,
the cone $𝔸^9\times K_7$ and its plane weights. For the parameters
$s_i$ there, put $x_i:=2s_i-1/2$. The weights of $A_{ij}$ and $B_{ij}$
evaluate on $\xi$ to $x_i+x_j$ and its negative. Order the indices by
increasing absolute value of $x_i$, omit the first and write 1 for a
positive score and 0 for a negative one.

| ν | Word | Slices of K₇ | Vertex | Slices of the full cone |
| --- | --- | --- | --- | --- |
| (4,2,2) | 101010 | (11,10) | (4,5) | (15,15) |
| (3,3,2) | 010101 | (10,11) | (5,4) | (15,15) |
| (3,3,1,1) | 101011 | (9,12) | (6,3) | (15,15) |

Thus $d_+=d_-=15$ in all three cases. The remaining successful word
010100 is the sign reversal of the last one. In the quadratic model
alone the sums on the quotient are 22, 22 and 24 respectively.
The cubic Pfaffians are essential for this proof.

**Independent check of the pairing.** Use the merged note, equation
(1.2), p. 2 and Corollary 2.3, p. 4. Let F be the class of the alternating
cone in its 42-dimensional representation at the indicated plane weights,
evaluated at $\varepsilon_1=\alpha$, $\varepsilon_2=-1$.
The symplectic orthogonal of the linear span of the full cone is its
nine-dimensional vertex, by [§2 of the cone proof](alternating_tangent_cone.md).
The normal weights of the span in the ambient tangent space are therefore
$\alpha-1-w$ for the nine vertex weights w. Two weights of the vertex
are $\alpha,-1$. The other seven are $k(\alpha+1)$ with k listed in
§6 of that proof, with repetitions. Including the sign $(-1)^{15}$
gives the formula

```math
g_{T}=\alpha\,F\prod_k\big(\alpha-1-k(\alpha+1)\big).
```

We computed F by the integration formula of §4 with the actual pair
weights and an auxiliary parameter t to separate equal weights. On the
other side we computed the Jack polynomials independently. In decreasing
lexicographic order on partitions we triangularized the monomial basis
with the power-sum inner product of diagonal entries
$`z_\rho\,\alpha^{\ell(\rho)}`$, where $`z_\rho`$ is the centralizer order
for cycle type ρ. Each leading coefficient is the lower-hook product.
This gives integral J by triangularity and orthogonality, since
lexicographic order refines dominance. The product pairing agrees with
the displayed formula at all integers from 1 through 31, for each of
the three triples. The class has degree at most 30 after substitution,
so interpolation recovers it. All its coefficients are nonnegative
integers. The hook-product assertion above uses the dimension argument.

## 3. The chamber criterion for alternating matrices

Over ℂ let $V:=ℂ^n$ with $n\ge4$. Write $M:=\binom n2$.
Consider the reduced cone of pairs of alternating matrices

```math
K_n:=\{(A,B)\in\bigwedge^2 V\oplus\bigwedge^2 V^*:\ \mathrm{rank}A\le2,\ AB=0,\ \dim\ker B\ge2\}.
```

It is the image of the vector bundle over the Grassmannian of two-planes
U in V with fiber

$$ \bigwedge^2 U\oplus\bigwedge^2(V/U)^*. $$

For nonzero A its image determines U. When A is zero, take any two-plane
in the kernel of B. The incidence map is proper and birational, so the
cone is irreducible of dimension $2(n-2)+1+\binom{n-2}2=M$.

Consider a cocharacter with weights $x_i+x_j$ on A and their negatives
on B, with no pair sum zero. These weights come from the diagonal action
of $GL(V)$, allowing a common rescaling to clear denominators. Write
$D_\pm(K_n)$ for the two slice dimensions.

**Claim.** Order the scores by increasing absolute value. The signs of
the scores in positions 2 through n must alternate, with just one
exception allowed for odd n, when the last two signs may agree. This is
necessary and sufficient for

$$ D_+(K_n)+D_-(K_n)=M. $$

There are two such words for even n and four for odd n. The assertion
concerns the matrix cones. The passage to $g_{T}$ requires a triple with
the indicated equivariant identification and membership as in §1.

**Encoding signs.** Perturb the scores to separate absolute values
without changing a pair sign. For a pair, the later score decides its
sign. Every word of length $n-1$ occurs by giving successive scores
strictly increasing magnitudes. The word can be recovered up to index
permutation from the graph P of positive pairs. Its last vertex is
universal or isolated according to the last bit. These alternatives
exclude one another, and vertices of the same kind are interchangeable.
Delete one and continue until one vertex remains. Thus there are
$2^{n-1}$ possibilities modulo permutations.

**The strata with nonzero A.** Let Q be the complementary graph.
For this paragraph index the scores in **decreasing numerical order**,
starting at 1, and set

$$ c_i:=i-1-\deg_Q(i)=\deg_P(i)-(n-i). $$

The positive slice allows A on P and B on Q. Upper triangular changes
of basis preserve these conditions, since they move indices of A to
smaller positions and those of B to larger positions. The two-plane
of a nonzero A has pivots $i < j$ with $ij\in P$. Its echelon cell has
dimension $(i-1)+(j-2)$, and the scalar of A gives one further parameter.
Over the coordinate plane, B has arbitrary Q entries off the two pivots.
The condition on its kernel follows from $AB=0$. The group is transitive
on the plane cell, so the stratum has dimension

$$ i+j-2+|Q|-\deg_Q(i)-\deg_Q(j)=|Q|+c_i+c_j. $$

Reversing the scores exchanges P and Q and negates c at each vertex.
The corresponding dimension for the negative slice is $|P|-c_i-c_j$
for $ij\in Q$.

**Necessity.** Return to **increasing absolute value**, keeping each c
attached to its vertex. Write $`\sigma_j\in\{1,-1\}`$ for the signs in
positions $j\ge2$. Then

$$ c_i=\sum_{j>i}\sigma_j. $$

Indeed in the difference between the number of greater scores and the
number of negative incident pairs, earlier scores contribute zero in
total. Later scores contribute their signs. Suppose both signs occur.
For equality it is necessary that

$$ \max_{ij\in P}(c_i+c_j)\le\min_{ij\in Q}(c_i+c_j). $$

Reverse every score if needed so the word ends in t positive signs
preceded by a negative sign at position $\ell:=n-t$. We have
$c_\ell=t$ and $c_{\ell-1}=c_{\ell+1}=t-1$. The adjacent pairs on
either side of $\ell$ force both extrema to equal $2t-1$. Pairing
each earlier vertex with $\ell$ and $\ell+1$ forces
$t-1\le c_i\le t$ for $i<\ell$. As the walk takes unit steps, the
prefix through $\ell$ alternates. Conversely for such a prefix the two
extrema equal $2t-1$, by the suffix sum formula.

The negative slice at $A=0$ contains the space of P-supported forms B
with kernel dimension at least two. In the full space of forms this
rank condition has codimension 1 for even n and 3 for odd n. Indeed
the smallest possible kernel dimension k under the condition is 2 or
3 respectively. Choosing the kernel and a nondegenerate form on the
quotient gives dimension $k(n-k)+\binom{n-k}2=M-\binom k2$.
Larger kernels give smaller dimensions. Intersection with a linear
space through zero has codimension there at most this same bound.
To fit in dimension $|P|-(2t-1)$ requires $2t-1\le\binom k2$.
Hence $t=1$ for even n and $t\le2$ for odd n. A constant positive
word fails too, since the A-only slice has dimension $2n-3$ and the
B-only slice has dimension $M-\binom k2$. Reversal handles the other
constant word.

**Sufficiency.** The two nonzero-A maxima already sum to M. The
positive slice at $A=0$ has dimension at most $|Q|$, which suffices.
For $t=1$ the P-supported forms include one of maximum possible rank.
Use consecutive disjoint pairs ending in a positive sign, starting
with (1,2) for even n and (2,3) for odd n. So the kernel condition
cuts out a proper closed subset of dimension at most $|P|-1$.

For $t=2$ write $n=2h+1$. In absolute-value order the c values are
$2,1,2,1,\ldots,2,1,0$. The h vertices of value 2 form an independent
set in P. Stratify the P-supported forms by the echelon pivots I of
their **entire** kernel, of size $r\ge3$. In decreasing numerical order
the lower triangular group preserves these forms. The kernel cell has
dimension $\sum_{i\in I}(n-i)-\binom r2$. Over the coordinate kernel
the remaining entries are the P edges off I, with nondegeneracy an
open condition. Counting edges once gives the dimension of a nonempty
stratum, where $e_Q(I)$ counts the Q edges within I.

$$ |P|-\sum_{i\in I}c_i-e_Q(I). $$

The complement of I has at most $2h-2$ vertices and must admit a perfect
matching in P, by the Pfaffian expansion of a nondegenerate alternating
form. It therefore contains at most $h-1$ of the independent vertices.
At least one pivot has value 2. Only one vertex has value zero and
$r\ge3$, so the sum of the pivot values is at least 3. This gives
the required upper bound $|P|-3$ and proves the claim.

## 4. Why a lower bound on rank alone misses the signs

**A control on the very same cone.** Give every A entry weight a
and every B entry weight b. These independent scalings lie in the
same diagonal symmetry torus as the preceding cocharacters. Its rank
is $n+1$, from $GL_n$ diagonals and independent scaling of B, with
finite kernel. Thus we have examples of arbitrarily large rank, even
on irreducible cones without a linear vertex. Indeed the rank bounds
on A and B are proper. A vertex direction would translate the cone of
decomposable bivectors and the locus of forms with kernel dimension
at least two into themselves. Each locus has zero vertex, because its
vertex is a $GL_n$-invariant subspace of an irreducible representation.

Let $p_n(a,b)$ be the equivariant fundamental class of $K_n$ for
these two scalings. Put $d:=2(n-2)$ and $j:=M-1-d$. If H is the
Plücker hyperplane class and $D:=\int_{\mathrm{Gr}(2,n)}H^d>0$, then

```math
p_n(a,b)=D\,a^j b^{d+1}+(n-3)D\,a^{j+1} b^d+\text{terms of higher degree in }a.
```

To see this, use the incidence bundle of §3. Write U for the tautological
plane and $R:=V/U$. The bundle is the zero locus in the trivial
ambient bundle of the projection to the two quotient bundles

```math
E_{A}:=\bigwedge^2 V/\bigwedge^2 U,\qquad E_{B}:=\bigwedge^2 V^*/\bigwedge^2 R^*.
```

The tautological vector projects to a regular section of the pulled-back
quotient. Pushing
the resulting top Chern class down to the representation computes
the class of the cone, since the map has generic degree one.
The two ranks are $M-1$ and $d+1$. We have
$c(E_{A})=(1-H)^{-1}$ and $c_1(E_{B})=(n-3)H$, the latter because
$c_1(R)=H$ and R has rank $n-2$. In the product of the top Chern
classes with scalar weights a and b, integrating over the base
retains terms of ordinary Chern degree d. The first two powers of a
therefore use $c_d(E_{A})$ and $c_{d-1}(E_{A})c_1(E_{B})$.

At $a=\alpha$, $b=-1$ the first two nonzero coefficients have opposite signs,
even after a global sign choice. At $n=7$ the calculation gives

$$ -p_7(\alpha,-1)=\alpha^{10}(42-168\alpha+336\alpha^2-434\alpha^3+395\alpha^4-266\alpha^5+140\alpha^6-56\alpha^7+14\alpha^8). $$

Its value at 1 is 3. This rules out a general implication from large
rank to coefficientwise positivity of a signed cone class, even when the
value at 1 is positive. This artificial action gives no counterexample
to positivity for a partition triple.

For the numerical check, number the indices from 0 to 6 and add auxiliary
weight $`i\,t`$ to basis vector i of V. At a coordinate two-plane
with index set I, take the product of $a+(i+j)t$ for pairs other than I
and $b-(i+j)t$ for pairs meeting I. In the fixed-point integration
formula divide this product by the tangent Euler class

$$ t^{10}\prod_{i\in I,\ k\notin I}(k-i). $$

Sum over the 21 planes and take the constant term in t. This computes
the two-scaling class. At $a=b=1$ the sum of coefficients is 1,851,
in agreement with the degree in the [independent Hilbert series
calculation](alternating_tangent_cone.md).

**An obstruction within actual triples.** For the hook-family
vertical strips in n columns, $n\ge4$, the [strip proof, §§1–3
and 5](hook_matrix_cone.md) gives rank $2n+1$ and quotient cone dimension
$n^2+1$. The support contains two linear spaces, one with B and a
free and one with B and b free. The two pivot weights sum to the symplectic
weight, which vanishes on $\xi$. Each pivot weight is nonzero there.
We can take all positive B entries and the positive pivot
in one space, and all negative B entries and the negative pivot in
the other. The two slice dimensions sum to at least $n^2+2$.
So even for genuine triples of unbounded rank this particular sufficient
test can fail. The [existing hook-family positivity argument](../../HIGHLIGHTS.md)
uses different varieties, as in
[the positive](../../StanleyConj/GeoDimsPlus.lean) and
[negative dimension bounds](../../StanleyConj/GeoDimsMinus.lean).

## 5. Checks and the remaining question

Run the [SageMath check](../../checks/gsg_positivity.py) from the project
root with the detailed records of the [catalogue survey](../progress/geometric_group_search.md).
Omit the final option and file names to check only the alternating cone.
Use `--catalogue` instead to regenerate the records.

```sh
sage -python -B checks/gsg_positivity.py --from-jsonl gsgpart*.jsonl
```

The run of 12 December used the four stored batches. It computed both
slices over the rationals for all 64 sign words on seven indices,
including the cubic equations, and checked the three plane actions.
The counts by dimension sum were 4 at 21, 24 at 23, 24 at 25, 8 at 27
and 4 at 29. It also checked the bidegree above.

Of the [159 quadratic models](quadratic_models.md), 27
examples of type A₅ and two of type D₆ passed. All 130 others had excess.
For (221,4321;54321), coordinate spaces of dimensions 13 and 17
already exceed the target 27 in sum. The other 158 comparisons used
exact ideal dimensions. Of the 39 identified full tangent cones, the
29 just mentioned and the three alternating cones pass. The seven
strip cones have excess. For the 120 remaining triples further equations
could still reduce the dimensions.

**Question for the next search.** Whenever the quotient cone of a
triple is equivariantly an alternating cone as in §3, do the plane
weights necessarily satisfy the alternating sign rule? A proof would
give nonnegativity uniformly for those triples. A triple realizing
one of the other chambers would test the limit of the dimension method.
