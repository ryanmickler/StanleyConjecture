# Horizontal Hilbert correspondences and the union multidegree

**Written proof.** The pushforward used in this LR calculation
forgets the second input. The ordinary horizontal flag incidence
forces nilpotent vertical multiplication. Its image at a fixed triple
therefore misses a translation direction. We instead compare two
proper cycles on the pair of endpoints and then isolate the second
input by a determinant. This keeps the contribution where recovery
by minors fails. No Jack or Macdonald formula, ordered-cover theorem,
support criterion or LR rule enters the argument.

## 1. Statement

Use the plane over ℂ with point weights $`1,-1`$ on $`x,y`$, respectively.
Equivariant degrees below suppress the appropriate power of the
one-dimensional torus parameter. Put $`S_n=\mathrm{Hilb}^n(ℂ^2)`$.
Let $`Z_{m,k}`$ be the reduced closure of the union graph in
$`S_m\times S_k\times S_n`$, $`n=m+k`$. Write $`H_\rho`$ for the
ordinary hook product. At $`T=(\mu,\nu;\lambda)`$ of these sizes put

```math
u_T=\frac{(-1)^n[\mathrm{TC}_T](1,-1,0)}
                 {H_\mu H_\nu H_\lambda}.
```

Use the cone in the product of Hilbert tangent spaces and zero off
the union. The third variable of the multidegree records the cone degree.
Reversing all weights does not change its degree-$`2n`$
class. A triple is *matching* if $`|\lambda|=|\mu|+|\nu|`$. For a composition $`d`$ of $`k`$ write $`f_d(\mu,\lambda)`$ for
the number of chains of horizontal strips of successive sizes $`d_i`$
from $`\mu`$ to $`\lambda`$. Zero parts do nothing. Negative parts or
failure of containment give zero.

**Theorem.** For every such word and all matching triples,

```math
f_d(\mu,\lambda)=\sum_{\rho\vdash k} u_{(\mu,\rho;\lambda)}
                       f_d(\varnothing,\rho),\qquad\text{(1)}
```

```math
u_T=\sum_{w\in S_l}\mathrm{sgn}(w)\,f_{d(w)}(\mu,\lambda)
    =\chi_c(B_\nu)=[s_\lambda]\,s_\mu s_\nu,\qquad
d_j(w)=\nu_{w(j)}-w(j)+j.\qquad\text{(2)}
```

Here $`l`$ is at least the length of $`\nu`$ and $`B_\nu`$ is the
[ballot locus in the skew flag variety](reflection.md#2-the-flag-formula),
which is empty if $`\mu\not\subseteq\lambda`$. Its fixed flags are the
ballot tableaux. The last step uses the written reflection proof. The present
calculation proves the union comparison independently of the
[ordered proof](union_axis.md).

**Earlier work.** We make no priority claim. For $`m=0`$ the cycles
$`E_c`$ of §5 are the Lagrangian strata of Nakajima
([arXiv:1401.6782v1](https://arxiv.org/abs/1401.6782v1), Propositions 2.17
and 2.21 and Theorem 3.18) and Grojnowski
([arXiv:alg-geom/9506020](https://arxiv.org/abs/alg-geom/9506020), Theorem 2,
p. 7, and Proposition 3, p. 8), which correspond to monomial symmetric
functions. At the anti-diagonal torus Vasserot
([arXiv:math/0009127v1](https://arxiv.org/abs/math/0009127v1), Lemme 1 and
Proposition B(i), p. 5) identifies the normalized fixed-point classes with
Schur functions. Li, Qin and Wang
([arXiv:math/0411255v1](https://arxiv.org/abs/math/0411255v1), Theorem 3.2,
p. 7) prove the version for Jack functions. Equation (2) is the
anti-diagonal case of the
[Grojnowski union theorem](../grojnowski_union/k_theoretic_union_theorem.md).
What is done here is a direct proof by the endpoint comparison (4).

## 2. One strip from a double cover

Define $`P_{m,r}`$ by pairs of ideals $`I,J`$ of colengths $`m,m+r`$
satisfying

```math
y I\subseteq J\subseteq I.
```

In the plane with coordinates $`x,z`$ and $`z^2=y`$, take the ideal
$`J\oplus zI`$. This gives an isomorphism to the part of the
$`z\mapsto-z`$ fixed Hilbert scheme of length $`2m+r`$ with even
and odd quotient ranks $`m+r,m`$. Indeed the two inclusions are
the conditions for multiplication by $`z`$, and the
idempotents split flat families in both directions. This is the cover used
by Carlsson, Gorsky and Mellit, *The A(q,t) algebra and parabolic flag
Hilbert schemes*, [arXiv:1710.01407v1](https://arxiv.org/abs/1710.01407v1),
§4.1, Theorem 4.1.6 and Lemmas 4.1.7–4.1.8, pp. 10–11, who refer to
Biswas and Okounkov for the construction. Their flags contain all
intermediate ideals. Hence $`P_{m,r}`$
is smooth. For the finite involution one can lift eigenparameters
of the cotangent space by averaging in the completed local ring,
then kill the odd parameters. We use Fogarty's smoothness as stated
in Haiman, [*Hilbert schemes, polygraphs and the Macdonald positivity
conjecture*, v2, Proposition 3.2.2, p. 8](https://arxiv.org/pdf/math/0010246v2#page=8).

At a monomial pair $`(\alpha,\beta)`$ the condition is
horizontal interlacing. The doubled diagram has successive rows
$`\beta_1,\alpha_1,\beta_2,\alpha_2,\ldots`$. Use weights $`1,-1/2`$
upstairs, or pass to a double cover and divide weights by two.
For a box of arm $`a`$ and leg $`b`$ the two tangent weights upstairs
are

```math
a+1+b/2,\qquad -a-(b+1)/2.
```

This uses Nakajima, [*More lectures on Hilbert schemes of points on
surfaces*, arXiv:1401.6782v1, Proposition 3.19, p. 21](https://arxiv.org/pdf/1401.6782#page=21),
with the arm variable on $`x`$ and the leg variable on $`z`$, exchanging
the two axes relative to the displayed character there. Nakajima
refers to an earlier proof. The first weight is invariant under the
involution for even $`b`$, the second for odd $`b`$, so every box gives
one invariant tangent direction.

In a column of doubled height $`2h`$, a box from $`\beta`$ contributes
the negative of its original hook and one from $`\alpha`$ contributes
its positive hook. At height $`2h+1`$ the signs reverse. In both
cases there are $`h`$ negative factors. Consequently

```math
e(TP_{m,r})_{(\alpha,\beta)}=(-1)^m H_\alpha H_\beta,\qquad
e(TS_m)_\alpha=(-1)^m H_\alpha^2.\qquad\text{(3)}
```

The dimension is everywhere $`2m+r`$. Indeed every component contains
a monomial point by taking a monomial initial ideal upstairs with
positive weights. The degeneration respects parity, and smooth
components are disjoint. We localize first for the full plane torus,
whose fixed ideals are monomial, and then substitute the anti-diagonal.
All tangent denominators in (3) remain nonzero.

## 3. The proper pushforward identity

Use equivariant Chow groups with rational coefficients. Compose the
one-strip correspondences for $`d`$ by refined intersection along the
smooth intermediate Hilbert schemes, then project to the endpoints.
Call the result $`P_d(m)`$ and write $`A_d=P_d(0)`$. Their dimensions
are $`2m+k`$ and $`k`$. Empty words give diagonals. Use the support of
each refined product before pushing. The identity of cycles in Chow is

```math
P_d(m)=(p_{13})_*\big([Z_{m,k}]\cdot p_2^* A_d\big).\qquad\text{(4)}
```

The projections are proper on the indicated supports. Intermediate
quotients between the two endpoints are flags in the finite output
algebra, with closed ideal conditions. On the right, the cycle of the
second subscheme is the difference of the endpoint cycles by continuity
of Hilbert–Chow. The difference on the incidence of contained cycles
is a morphism, for example by subtracting multisymmetric power sums
in characteristic zero. Alternatively use the kernel of the two
endpoint quotient bundles and take the joint spectral cycle of its
commuting operators. Properness follows from projectivity of
Hilbert–Chow by base change. Here is also an elementary projectivity
argument. Each of the two coordinate characteristic polynomials
is prescribed by the cycle, so the quotient factors through the
finite free algebra defined by these two monic polynomials. Inside
its relative Grassmannian impose the ideal and cycle conditions,
which are closed.

Both products have support after projection in the locus of nested
endpoints with added cycle on the line $`y=0`$. We first bound the
dimension of this common support and then compare the two products on the
open where the added cycle is disjoint from the old support.

**Dimension of the common support.** At a prescribed point a punctual
length-$`b`$ Hilbert scheme has dimension at most $`b-1`$. To see the
bound, choose a frame, fix a nilpotent Jordan type of multiplication
by $`y`$ with centralizer dimension $`c`$, allow the commuting nilpotent
$`x`$ in its trace-zero centralizer of dimension $`c-1`$ and add a cyclic
vector. Subtracting the free frame dimension gives at most
$`(b^2-c)+(c-1)+b-b^2=b-1`$. At a new point of multiplicity $`b`$
on the line this gives at most $`b`$ parameters with position. At a
shared point with old multiplicity $`a>0`$ and added multiplicity
$`b>0`$ the two punctual endpoints and position give at most

```math
(a-1)+(a+b-1)+1=2a+b-1.
```

Unchanged support of length $`c`$ gives at most $`2c`$. Summing shows
that the common support has dimension at most $`2m+k`$ and that its
shared-support locus has dimension strictly below $`2m+k`$. The
equivariant Chow group of the common support in dimension $`2m+k`$ is
therefore free on its irreducible components of that dimension, and no
such component lies in the shared-support locus. Hence both sides of (4)
are determined by their multiplicities on the disjoint open. This
dimension argument is made **after** projection. No bound on dimensions
of all intermediate flag fibres is needed.

**Comparison on the disjoint open.** Multiplicities may be compared
étale locally. On this open the output splits uniquely as old and added
subschemes. Every intermediate ideal splits in the same way with the old
factor constant. This holds in families locally by the coprime
decomposition. Étale locally we may therefore work in disjoint factors.
The old factors contribute only compositions of diagonals, whose
intersections identify the repeated factors transversely. The added
factors give $`A_d`$. The union on this open is the graph of disjoint
union and gives the same exterior product. This proves (4).

## 4. Localization and the determinant

Use Edidin and Graham, [*Localization in equivariant intersection
theory and the Bott residue formula*, v2, Theorems 1 and 2,
pp. 7–8](https://arxiv.org/pdf/alg-geom/9508001#page=8).
One uses proper pushforward on supports, with the ambient smooth
Hilbert products for the Euler denominators. Explicitly the
localized coefficient at a point is the ambient restriction divided
by the ambient tangent Euler class. Under a proper map these
coefficients add over preimages by functoriality on fixed points.
This also follows by applying localization on the closed supports
first and pushing into their smooth ambients. No properness of the
entire plane Hilbert scheme is required.

By (3) the ambient restriction of the strip class is zero off a
horizontal pair and otherwise is

```math
\frac{e(TS_m)_\alpha e(TS_{m+r})_\beta}
     {e(TP_{m,r})_{(\alpha,\beta)}}
=(-1)^{m+r}H_\alpha H_\beta .
```

In composing, divide once by each intermediate tangent Euler class.
The intermediate signs and hooks cancel. Thus

```math
P_d(m)|_{\mu,\lambda}=(-1)^n H_\mu H_\lambda f_d(\mu,\lambda),
\qquad A_d|_\rho=(-1)^k H_\rho f_d(\varnothing,\rho).
```

For the right side of (4) the union restriction is the multidegree
of its tangent cone. Indeed deform the smooth ambient at the point
to its tangent space. The closure of the punctured family of the
union has special fibre the associated graded at that point, and
pullback along the constant point section specializes the restriction
to the origin restriction of this cone. Equivalently this is the
normal-cone definition of the refined intersection with the point.
The quotient by any excess chart Euler factor is understood before
specializing. The right side of (4) therefore restricts to

```math
\sum_{\rho\vdash k}
[\mathrm{TC}_{(\mu,\rho;\lambda)}](1,-1,0)\,
\frac{(-1)^k H_\rho f_d(\varnothing,\rho)}
{(-1)^k H_\rho^2}.
```

Division proves (1). No vanishing statement at unsupported triples
has been presumed beyond the zero restriction of an absent point.

Take the signed sum of (1) over the words in (2).
On the right the signed straight-shape count is
$`\delta_{\rho,\nu}`$ by the elementary horizontal Pieri and
Jacobi–Trudi identities, or by the reflection on straight diagrams
where the unique ballot filling fills row $`i`$ by $`i`$.
On the left the coordinate flags are the strip chains. The
[reflection of the remaining subspace](reflection.md#4-reflection-of-the-remaining-subspace)
cancels the nonballot strata in compactly supported Euler
characteristic. This proves (2). In particular the proof identifies
the normalized geometric coefficient before invoking any general
tableau product formula.

## 5. What is pushed from the normal cone

We distinguish the uncut union class, the expected-dimensional flag
cycle and its specialization. The distinction matters even in size
two. Let $`H_d`$ denote the relative flag scheme over $`Z_{m,k}`$ from
[the incidence construction](flag_incidence.md#2-a-universal-incidence-using-the-normal-cone)
with quotient sizes $`d`$, omitting zero steps. Its map $`p`$ to the
union is projective.

**The direct obstruction.** For $`k>0`$ vertical multiplication on
the residual module is strictly lowering, so its trace is zero.
This trace on the union is the trace on the second quotient by
equality on the dense disjoint locus. Its differential is nonzero
on simultaneous vertical translation. In fact translation splits off
that line. Thus the normal cone of the flag fibre maps into a
hyperplane section of the union cone of dimension $`2n-1`$.
No pushforward of a $`2n`$-cycle there can be the union fundamental
cycle. Restricting to ballot flags also loses properness in general.

**The cycle of dimension $`D=2m+k`$.** For a partition $`c`$ of $`k`$
let $`Z_c`$ be the reduced closure of the disjoint locus where the
added points have distinct positions on the horizontal axis with
lengths $`c_j`$, and each local algebra is generated by $`y`$.
Write $`E_c`$ for its endpoint image. Each local ideal has the form
$`(y^{c_j},x-f_j(y))`$ with $`f_j`$ of degree below $`c_j`$.
These loci are irreducible of dimension $`D`$. The map to $`E_c`$
has degree one. Define

```math
b_{dc}=\#\{M\in\{0,1\}^{l\times\ell(c)}:
\mathrm{row}(M)=d,\ \mathrm{col}(M)=c\}.
```

The columns are labelled by the distinct support points even for
equal lengths. Let $`[H_d]_{\rm main}`$ denote the sum of closures of
the sheets over these open endpoint strata, counted over all $`c`$.
Equivalently keep the components dominating a dimension-$`D`$
endpoint stratum. Then

```math
p_*[H_d]_{\rm main}=\sum_c b_{dc}[Z_c],\qquad
P_d(m)=\sum_c b_{dc}[E_c].\qquad\text{(5)}
```

Here are details justifying multiplicities and completeness.
For the punctual dimension bound in §3 one can sharpen $`b-1`$ to
$`b-j`$ if vertical multiplication has $`j`$ Jordan blocks. Indeed,
for a fixed Jordan matrix the centralizer maps onto the product of
matrix algebras on the multiplicity spaces of blocks of each size.
These spaces are the quotients

```math
\ker Y^i/(\ker Y^{i-1}+Y\ker Y^{i+1}).
```

Surjectivity follows by mixing equal blocks independently.
Nilpotent images impose codimension at least the sum of the
multiplicities, since each nilpotent matrix orbit in size $`s`$ has
dimension at most $`s^2-s`$ by Jordan form. This proves the sharpened
bound. Thus outside the strata above the endpoint dimension drops.

Over their generic points each local flag is a chain of powers of
$`y`$ whose dimension drops by at most one in each step. These choices
form a binary matrix. To check the scheme multiplicity, separate the
support points étale locally and use the open cyclic charts with
ideals $`(g(y),x-f(y))`$ for monic $`g`$. Intermediates stay in these
charts near the generic chain. At each occupied step the old
polynomial divides the new one and their monic linear quotient
divides $`y`$, hence is $`y`$ even over a nonreduced base. The old
$`f`$ is the reduction of the new one. Empty steps identify the two
ideals. Thus the chain is smooth there with the coefficients of the
last $`f`$ free at each added point. The old disjoint factor is free.
This has the expected dimension, so the refined intersection gives
multiplicity one on each sheet. Smaller endpoint images contribute
zero to this dimension after pushforward. This proves (5).

**At one triple.** Specialize the main cycle along the entire fibre
over $`o=T`$. For each component this means taking its normal cone
along the scheme preimage of $`o`$ with its cycle multiplicities.
The result is a cycle on the normal cone in the incidence note.
Its proper pushforward to the union tangent cone is

```math
\Gamma_{T,d}=\sum_c b_{dc}\,[\mathrm{TC}_o Z_c].\qquad\text{(6)}
```

For a direct justification take the deformation to the point on
the base and the deformation to its inverse image upstairs. The
extended Rees algebra upstairs is generated over the structure
sheaf by the pullbacks of the base generators, giving a closed
immersion into the base deformation times the relative flag space.
Hence the map is proper. On the punctured parameter line pushforward
has the generic degrees in (5). Taking closures preserves the cycle
identity and intersecting with the principal special fibre commutes
with proper pushforward. This proves (6), including exceptional
components. It is a statement about the indicated cycle. We have
not asserted purity of the entire relative flag scheme.

For the full fundamental cycle the same specialization rule applies
component by component. A component with positive generic fibre
under $`p`$ pushes to zero. A generically finite component contributes
its generic length times its field degree times the tangent cone
of its image at the triple. Extra components with smaller endpoint
images do not affect (5) in dimension $`D`$. This last statement
concerns the proper projection before specialization, not a claim of
vanishing at an individual triple.

The determinant has an explicit effect on (6). Label the columns of
a binary matrix by variables $`z_j`$. Its number with fixed margins
is the coefficient of $`z^c`$ in the product of the elementary
functions of degrees $`d_i`$. For a proof using only
the bialternant, switch rows and columns. Take the
coefficient of $`x^d`$ in the product of elementary functions of
degrees $`c_j`$ and alternate. This extracts the coefficient of
$`x^{\nu+\delta}`$ after multiplication by the Vandermonde with
$`\delta=(l-1,\ldots,0)`$. The bialternant and vertical Pieri
therefore give

```math
\sum_w\mathrm{sgn}(w)\,\Gamma_{T,d(w)}
=\sum_c f_c(\varnothing,\nu')\,[\mathrm{TC}_o Z_c].
```

This argument uses only the one-strip identities. In particular,
vanishing of the recovery minors is not a sign-cancellation rule.

**Exact separation of the bad directions.** Let $`J_i`$ be the ideal
of all entries of the leading exterior matrix $`R_i^*`$ of
[the recovery criterion](flag_incidence.md#3-when-a-direction-determines-the-flag)
for the word $`d`$, and put
$`J=\prod_i J_i`$, with empty product the unit ideal. If $`I_c`$
is the scheme ideal of $`\mathrm{TC}_o Z_c`$ in the ambient tangent
space, the dimension-$`D`$ push on the locus where at least one
test vanishes is

```math
\Gamma^{\rm bad}_{T,d}=\sum_c b_{dc}
\left([V(I_c)]_D-[V(I_c:J^\infty)]_D\right).\qquad\text{(7)}
```

Indeed saturation retains the generic local rings of
components meeting the simultaneous good open. On that open the
flag is unique. The remaining components are supported on the
closed bad locus. This computes a cycle with generic lengths,
not the fundamental class of a set-theoretic intersection. It also
gives a finite ideal calculation for any specified triple using
closures of the polynomial charts in (5), lowest-degree ideals and
saturation. For the general proof the sum in (5) includes **both**
parts before projection. One cannot simply push (6) by a linear
map forgetting the second tangent vector, which need not be proper.
The proper endpoint comparison in (4) precedes localization.

## 6. Examples of the bad part

### A nonzero correction in size two

Take the first input empty, $`d=(1,1)`$ and the second and output
both $`(2)`$. Identify the diagonal union with $`S_2`$ for this calculation.
In its cyclic chart write $`x^2=c+e x`$ and $`y=a+b x`$ on the quotient.
The two axis components and generic flag degrees are

```math
\begin{array}{c|c|c}
c\text{ (partition)} & \text{equations} & b_{dc}\\ \hline
(1,1)&a=b=0&2\\ (2)&4c+e^2=0,\quad 2a+be=0&1 .
\end{array}
```

Indeed in the second row the double root is $`e/2`$ and the value
of $`y`$ there is zero. The derivative of vertical multiplication
vanishes identically on the first tangent plane and is generically
nonzero on the second. Their normal weights are $`(-1,-2)`$ and
$`(2,-1)`$, respectively. Thus the bad contribution to the restriction
in $`S_2`$ is $`2\cdot2=4`$ and the good contribution is $`-2`$.
The total is $`2`$. This example also rules out replacing the good
graph by its closure as the only cycle in the calculation.

### The two Plücker examples

Take the triple $`(21,21;321)`$ of the
[Petersen note](petersen_projection.md) and the triple
$`(211,211;3221)`$ of the
[incidence note](flag_incidence.md#1-a-disconnected-ballot-locus-on-an-irreducible-cone).
For the matching word $`d=\nu`$ the bad part of (6) is zero
in dimension $`D`$ for both. We bound its support directly in
[the two Plücker charts](flag_incidence.md#two-plücker-charts). These
charts are not needed for (1)–(5).

Work in the closure $`𝒞_k`$ of the cyclic representations with the second
ideal recorded, before quotienting changes of frame. This is legitimate
for dimension bounds. By
[the framed union](flag_incidence.md#the-framed-union) the framed union
maps smoothly to $`𝒞_k`$ and to the union,
with relative dimensions $`2m+k`$ and $`k^2`$ respectively. A smooth
map adds a free tangent factor by formal local coordinates. The tests
pull back to the same tests on both sides, since a frame change
only affects the leading exterior matrices by constant invertible
matrices. The dimension to rule out in $`𝒞_k`$ is therefore
$`D+k^2-(2m+k)=k^2`$.

Write $`U,A,B,V`$ for the coordinates of the Plücker cone in these
charts, where $`A,B`$ are three-by-three matrices. For a specified $`B`$ of rank
$`0,1,2,3`$ the fibre dimensions are bounded by $`6,4,1,1`$ respectively.
Here are the counts. On $`V\ne0`$ the graph chart leaves only $`V`$
free. On $`U\ne0`$ the equation is $`\mathrm{adj}(A)=U B`$.
For rank one this allows three parameters in $`A`$ for fixed $`U`$
since the two kernels are prescribed and the induced two-by-two
isomorphism has prescribed determinant. For rank zero $`A`$ has
rank at most one. Rank two cannot be an adjugate, and rank three
has only finitely many choices for fixed $`U`$. With both pivots
zero the two ranks are at most one and $`AB=BA=0`$. For rank-one
$`B`$ the remaining $`A`$ factors from a two-dimensional quotient to
a two-dimensional kernel with rank at most one.

For $`(21,21;321)`$ the chart is the ten-dimensional Plücker cone
times two smooth parameters. Since the original vertical operator
is zero, its derivative is $`B+q\,1`$ with $`q`$ the free vertical
shift. The only test fails when this is zero. With $`q=0`$ the
dimension is at most seven and with $`q\ne0`$ at most three, both
less than nine.

For $`(211,211;3221)`$ use the basis $`p,a,b,d`$ of the incidence note
and $`Y_0 a=b`$ as the only arrow. Write $`M`$ for the derivative
of the physical vertical operator. The chart is the Plücker cone
times ten smooth parameters. Seven are the pivot row and column
of the four-by-four vertical matrix about its unit entry
in row $`b`$ and column $`a`$. The other three are the changes of plane
coordinates, including the independent scalar vertical
shift $`q`$. The Schur complement
linearizes to the complementary block since both off-pivot blocks
vanish at the centre. With rows $`p,a,d`$ and columns $`p,b,d`$ we get

```math
M_{\{p,a,d\},\{p,b,d\}}=B+q\,\mathrm{diag}(1,0,1).
```

The two first-order tests are the differentials of the second
exterior power and the ordinary square at $`Y_0`$. Both have order
one by the explicit arcs in [§4 of the incidence note](flag_incidence.md#4-all-separate-corners-with-arbitrary-second-input).
Failure of the exterior test means the displayed block is zero,
by expanding minors with the pivot. For $`q=0`$ this gives dimension
at most $`6+9=15`$. Otherwise $`B`$ has rank two and the bound is
$`1+10=11`$.

Failure of the square test means $`Y_0 M+M Y_0=0`$. Hence $`B`$ has
only its two-by-two block on $`p,d`$ potentially nonzero, and
$`M_{aa}+M_{bb}=0`$. Also $`\mathrm{tr}(M)=0`$ on the image cycle
by strict lowering. These two linear conditions remove two independent
smooth parameters for fixed $`B`$. The pivot row and column allow
the diagonal sum before the shift to vary freely, and the remaining
trace on $`p,d`$ is the trace of their block in $`B`$ plus $`2q`$.
For ranks zero, one and two the dimension bounds are therefore

```math
0+6+8=14,\qquad 3+4+8=15,\qquad 4+1+8=13.
```

All are below sixteen. The result concerns top-dimensional
pushforward, not emptiness of exceptional fibres or irreducibility
of the good locus.

## 7. Checks and status

Run `python3 -B checks/lr_flag_pushforward.py 6`.
The [script](../../checks/lr_flag_pushforward.py) evaluated the
involution-invariant Euler product on 139 horizontal pairs, including
empty steps. For all 1,110 matching triples through output size six
it compared (1) for partition words and (2) for the signed words
against the independent ordered-fibre computation of the union
degree in [the axis check](../../checks/lr_union_axis.py). It also
checked the alternating binary-matrix count for 210 same-size pairs
against the straight chain count with transposed target, and the
two-box arithmetic. All agreed. These checks do not verify the
intersection-theoretic arguments.

The proof uses no claim that the map of the original flag scheme
is flat, that all of its components have expected dimension, or
that a constructible ballot restriction admits proper pushforward.
It proves the geometric LR formula via the endpoint cycles.
A formula for the separate bad contribution without local ideals
in arbitrary size, or a direct positive cycle indexed by individual
ballot tableaux on every tangent cone, would be stronger.

## 8. Lean proof status

The Lean namespace is `UnionCorr.Horizontal`. The geometric deduction
and the verification by the previously formalized union identity have
different hypotheses. The source for the geometric deduction is §§1–4.

* [Cover](../../StanleyConj/UnionHorizontalCover.lean).
  For a commutative ring with 2 invertible, `Cover.equivalence`
  identifies the ideal conditions with involution-stable ideals on
  the double cover. `Cover.quotientEquiv` splits the quotient as a
  module. For comaximal ideals, `Cover.removeOld` identifies the
  intervals of intermediate ideals and `Cover.removeOld_step`
  preserves and reflects the horizontal condition.
* [Diagram](../../StanleyConj/UnionHorizontalDiagram.lean) and
  [horizontal composition](../../StanleyConj/UnionHorizontal.lean).
  `doubled_euler` computes the invariant product from the ordinary
  arms and legs of the interleaved diagram. `stripEuler_eq` proves
  the product identity in (3). The scheme $`P_{m,r}`$, its smoothness,
  its dimension and its tangent character are not formalized. `compose_eq` cancels the internal tangent Euler classes.
  `endpoint_iff` converts the localized identity into (1).
  `normalized_eq_lrCoeff_of_endpoint` uses one-row Pieri,
  Jacobi–Trudi and orthonormality to extract the coefficient.
* [Dimension](../../StanleyConj/UnionHorizontalDimension.lean) and
  [field descent](../../StanleyConj/UnionHorizontalDescent.lean).
  `forget_middle` retains two punctual factors and only the free
  position coordinates. `endpoint_closure_lt` bounds the dimension
  of the prime quotient of the pair chart, assuming a lift
  to an ordered triple chart with the stated lengths, shared
  support and the axis condition.
* [Cycles](../../StanleyConj/UnionHorizontalCycles.lean).
  `cycle_ext` proves that an expected-dimensional cycle supported
  on such projected collisions vanishes. `Pushforward` specifies
  two cycle representatives with a common restriction functional,
  agreement off those collisions and the two localization formulas.
  `endpoint_of_pushforward` uses the dimension bound to deduce
  the endpoint equality. The fields of `Pushforward` are not tied to
  geometric cycles. If the chart has a component of dimension $`2m+k`$,
  the localized endpoint identity there conversely gives such data, with
  both representatives equal to the same multiple of that component.
  `coefficient_eq_column_sum_of_pushforward`
  gives the signed sum in (2) with any allowed determinant size.
* [Paths](../../StanleyConj/UnionHorizontalPaths.lean) and
  [flags](../../StanleyConj/UnionHorizontalFlags.lean).
  `chains_card_fixedFlag` reverses the steps and uses
  `MacdonaldFlow.SkewFlag.pieriEquivFixedFlag` with terminal size
  zero. `coefficient_eq_flag_sum_of_endpoint` counts coordinate
  flags for a contained pair, assigning zero to negative increments.
* [Cone](../../StanleyConj/UnionHorizontalCone.lean).
  `cone` evaluates the multidegree of the transported scheme ideal
  of `UnionCorr.TangentCoordinates` in the product tangent space.
  `coefficient_eq_card_of_endpoint` converts to tableaux using
  `UnionCorr.Horizontal.Ballot.lrCoeff_eq_card_tableaux`.
  This is the independent [coordinate-flag reflection](reflection.md#7-lean-proof-on-coordinate-flags).
  The classical theorem needs no endpoint hypothesis.

**Remaining geometric input.** No Lean construction of the refined
products in (4) is supplied. Agreement of ideals on disjoint support
does not by itself prove agreement of refined classes. One must
justify proper pushforward, comparison on the disjoint open, coverage
of the exceptional support by the stated charts and the fixed-point
formulas. The chart interface asks for compatible representatives
before taking rational equivalence. It does not implement equivariant
Chow groups. The localized endpoint identity alone is equivalent to
the normalized Schur identity, by `endpoint_of_hall` and the forward
deduction.

**Verification on the union correspondence.** In
[Verification](../../StanleyConj/UnionHorizontalVerification.lean),
`restriction_eq_cone` cancels the ambient chart factor before
specialization. `endpoint_of_unionJack` verifies the localized
comparison from `UnionCorr.UnionJack` and `StanleySum.JackAtOne`.
The resulting `endpoint`, `coefficient_eq_lrCoeff`,
`coefficient_eq_flag_sum` and `restriction_eq_card` use the
existing union theorem. The last formula holds in every tangent
presentation for matching sizes, even off the union. This verification
passes through Jack specialization and does not establish the
independent geometric argument. Its transitive admissions are the
two cited Haiman inputs
`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`
and `UnionCorr.haiman2001_theorem_2_monomial_fibre`.
