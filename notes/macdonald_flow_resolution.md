# A resolution from the one-vertex flow polytope

**13 December 2026. Written proof and exact computation over the
rationals.** For the three corners $T=((2,1),(2,1);(3,2,1))$,
the flow polytope gives a finite free resolution of the coordinate
ring of the union tangent cone. The terms have bases indexed by
flows with exterior algebra labels and a choice of summand. The
signed weights are their Euler characters, up to the common
monomial $qt^6$. The resolution is very far from minimal.

We can also determine the minimal Betti characters in this example.
The proof computes differentials for a rank-one matrix problem
and uses symmetry to determine the cancellations in two exact
sequences. The [checker](../tools/check_flow_plucker_resolution.py)
recovers the characters before comparing them with the published
resolution of the Plücker cone.

**Further result.** The [resolution for the entire hook family](inprogress/flow-geometry/hook-resolution.md)
extends this argument to all supported triples with first input
$(2,1^{k-2})$ of size k. At four or more columns
of a vertical strip it uses the scheme filtration instead of the
regular section. The [illustrated guide](inprogress/flow-geometry/guide.md)
explains how the polytope enters.

The construction of the complex works for every number $n\ge2$
of columns in the one-vertex problem. In that generality it resolves
a regular section of the hook germ. It computes the K-polynomial of
the actual tangent cone with the factors in §2. Lifting to a
resolution of the tangent cone itself in §6 uses homogeneity in the
three-corner case. The [ambient theorem](macdonald_flow_tangent_cone.md)
for arbitrary supported triples is an equality of K-polynomials.

Local notes cited as `commit:notes/file.md` can be read with
`git show commit:notes/file.md` in this clone.

## 1. The complex indexed by flows

Work over $\mathbb C$. Use independent $Z_i,X_j,\beta$ for
$1\le i,j\le n$. Put

$$ M_{ij}:=Z_i X_j,\qquad D:=\prod_i Z_i X_i,\qquad v:=\beta^{n-1}/D,\qquad z:=\beta^{-1},\qquad \Delta:=\prod_{i,j}(1-M_{ij}). $$

Let $S:=\mathbb C[A,B]$ be the polynomial ring in two square
matrices with entry weights $M_{ij}$ on $A_{ij}$ and
$\beta/M_{ij}$ on $B_{ji}$. Thus the determinant of B has weight
$\beta v$. Use ordinary degree one on both matrices, so $\beta$
has degree two and D has degree n. For ranks $a,b$ write

```math
Z_{a,b}:=\{(A,B):AB=BA=0,\ \mathrm{rank}\,A\le a,\ \mathrm{rank}\,B\le b\}
```

with the reduced structure. The subscripts distinguish these
varieties from the individual node variables. We need the two rings

$$ L:=\mathbb C[Z_{1,n-1}],\qquad R:=\mathbb C[Z_{1,n-2}]. $$

The variety of L is the closure of the conormal bundle over the
rank-one stratum. The variety of R imposes one more rank drop on B.
Write $K_L,K_R$ for their K-polynomials in S. A weight w on a free
generator in homological degree i contributes $(-1)^i w$.

A lattice point of $\mathcal P_{n,1,1}$ consists of the following
data, using the conventions of `fd31fdf:notes/bdd_kernel_flows.md`,
§1, and `18994f9:notes/bdd_flow_precedents.md`, §1.

* Choose a subset P of the $n^2$ direct edges. Its row and column
  counts are $r(P),c(P)$.
* Choose nonnegative integer vectors $\rho,\sigma$ with equal
  totals. These record the amounts from the intermediate vertex to
  the sinks and from the sources to that vertex, respectively.
* Put $r:=r(P)+\rho$, $c:=c(P)+\sigma$. Require that $(r,c)$
  be the margins of a zero-one matrix. The matrix is a witness
  for feasibility and is never counted.

Write h for the number of positive entries of the concatenated
vector $(\rho,\sigma)$ and put $m:=2n-1$.

**Theorem 1.** There is a finite torus-equivariant S-free resolution F
of L with the following generators for each such point. At label p
the weight is

```math
\frac{\beta^{m-p}}{D} Z^r X^c. \tag{1}
```

| Intermediate flow | Range of p | Multiplicity | Homological degree |
| --- | --- | --- | --- |
| Positive | $0\le p\le h-1$ | $\binom{h-1}{p}$ | $\lvert P\rvert+m-p$ |
| Zero | $0\le p\le n-1$ | 1 | $\lvert P\rvert+m-2p$ |

Let Y be the Koszul resolution on all entries of A and on
$\det B$. A free resolution of R has terms

```math
F_i\oplus v F_{i-1}\oplus v Y_i. \tag{2}
```

Here v denotes a character twist. The last summand is indexed by
zero intermediate flow and a binary choice for $\det B$, in
addition to P. All indexing is by the projected polytope. The
construction uses choices of splittings and of lifts of maps.

For example, choose just one direct edge and send one unit through
the vertex on a different pair of endpoints. The two occupied
boundary edges give $h=2$. For $n=3$ the two generators of F
are in degrees 6 and 5. Their contribution is
$\beta^5(1-z)Z^rX^c/D$. Sending no units through the vertex
instead gives degrees 6, 4 and 2 over the direct edge alone.
These are the three powers in $1+z+z^2$.

## 2. How this computes the K-polynomial of the tangent cone

Use the normalized series $S_{n,1}$ of
`04e01bf:notes/bdd_hook_kernel.md`, §1, (1), and §2, Theorem 2.
Its constant term is $1+z+\cdots+z^{n-1}$. At positive intermediate
flow its coefficient of $Z^\rho X^\sigma$ is $(1-z)^{h-1}$.
In the language of `fd31fdf:notes/bdd_determinantal.md`, §2, (3),
this series comes from differential forms on a resolution of the
rank-one locus. We use the image line version of that resolution.

Before the margin bound, summing (1) gives the series times
$-\beta^m/D$ and the exterior factor $\Delta$ of the direct edges.
Section 4 proves that the terms outside the bound form acyclic
complexes after reduction to the origin. Thus

```math
K_L=-\frac{\beta^m}{D}\Delta S_{n,1},\qquad K_R=(1-v)K_L+v(1-\beta v)\Delta. \tag{3}
```

In particular the second term in $K_R$ has a geometric source.
It comes from setting A equal to zero on the conormal variety,
as proved in §5. The zero intermediate flow in F is a separate
contribution.

Take now a supported triple with nonempty inputs,
$\mu=(2,1^{k-2})$ of size $k\ge2$, and $\lambda/\nu$ a vertical
strip occupying n columns of heights $h_i$. Use the physical nodes
of [the ambient theorem, §2](macdonald_flow_tangent_cone.md), with
$u:=t^{-1}$ and $\beta:=qu$. Then $M_{ii}=\beta u^{-h_i}$,
$D=\beta^n t^k$, $v=1/(\beta t^k)$. Let
$B_j:=\prod_{\ell=1}^j(t^\ell-1)$. The first-column input in
`8ee4644:notes/bdd_first_column.md`, §1, (1)–(2) and the
one-box example, gives the cleared numerator

$$ \mathcal N_1(T)=B_{k-2}(q-1)\Delta\big((qt^{k-1}-1)\beta^{n-1}S_{n,1}-(t^k-1)\big). $$

Indeed the duality factor on the one-box term is $(q-1)/(t-1)$,
and $\mathcal H_n[e_1]=\beta^{n-1}S_{n,1}$. These products are
first cleared in independent nodes. Insert the values of D and v
after clearing. Equation (3) gives

```math
\mathcal N_1(T)=-\frac{B_{k-2}(q-1)}{\beta v^2}K_R=qt^{k(k+1)/2}(1-q)\prod_{j=1}^{k-2}(1-u^j)K_R. \tag{4}
```

After expanding the factor $1-v$ and summing the labels, (4)
holds separately at each forward point. The first two summands of (2)
give the elementary term and the last one gives the constant term.

By [the ambient theorem, (4), (6)–(7)](macdonald_flow_tangent_cone.md)
we obtain the actual cone character

```math
K_{\mathcal V_1}(\mathrm{TC}_{T})=(1-q)\prod_{j=1}^{k-2}(1-u^j)K_R,\qquad K_{V_{T}}(\mathrm{TC}_{T})=\mathsf e(C)\mathsf e(P_1)K_{\mathcal V_1}(\mathrm{TC}_{T}). \tag{5}
```

Here $C,P_1$ are the nested normal directions and the discarded
chain levels, with $\mathsf e$ the product of one minus each
weight. The change-of-frame image I vanishes for a vertical strip,
and $J_1=0$ since every active column has height at least one.
Equation (5) concerns the cleared edge model. To recover the
Macdonald pairing from (4) one still uses the endpoint correction
and reversed-hook and interaction factors in the ambient note, (3).
In the wall-factorization conventions the comparison with the
active factor alone is `04e01bf:notes/bdd_hook_kernel.md`, §1, (3).
The physical exterior factor, observer factor and residual unit
there are separate. Flow labels are not physical Stanley diagrams.

## 3. A resolution before imposing the margin bound

Let $E:=\mathrm{Tot}(\mathcal O(-1)^{\oplus n})$ over
$\mathbb P^{n-1}$. Represent its points by $y\ne0$ and x modulo
$(y,x)\sim(cy,c^{-1}x)$. The coordinate characters of y and x
are $Z_i,X_j$. The map $A=y x^{\mathsf t}$ is proper, by its
description as the incidence of a matrix and a line containing
its image. The dimension is m. On the chart $y_a\ne0$ the
coordinates are $y_i/y_a$ for $i\ne a$ and $y_a x_j$.
The cotangent determinant is the trivial line of character D.
Indeed contraction of the volume form upstairs by the scaling
vector field descends to a nowhere vanishing m-form of weight D.

**Critical equations.** On the product of E with the space of
matrices B, differentiate $\mathrm{tr}(B y x^{\mathsf t})$
only in E. The equations are

$$ By=0,\qquad x^{\mathsf t}B=0. $$

Locally the first n equations eliminate one column of B. The
other $n-1$ equations pair the remaining columns with the fibre
coordinates. Away from the zero section this is a vector bundle
over an irreducible open subset of E. At the zero section the
vanishing of n fibre coordinates has codimension n after the
first elimination. No component of the remaining $n-1$ equations
can lie there. Hence the equations have the expected codimension,
are locally a regular sequence, and define a reduced irreducible
scheme by unmixedness and generic smoothness. Its proper image
is $Z_{1,n-1}$. At $A=0$ the choice of y is exactly a line in
the kernel of B.

The Koszul term in homological degree l for these equations is

```math
\beta^l\bigwedge^l T_E=\frac{\beta^l}{D}\Omega_E^{m-l}. \tag{6}
```

A coordinate of weight w gives a derivative of weight $\beta/w$,
which fixes the twist. For the moment take derived global sections
over E with coefficients polynomial in B.

**Cohomology of forms.** In weight $Z^\rho X^\sigma$, the only
cohomology of $\Omega_E^p$ is as follows.

* At nonzero nonnegative margins of equal total, let H be the set
  of occupied endpoints and $h:=|H|$. In degree zero take
  $\bigwedge^p\ker(\epsilon:\mathbb C^H\to\mathbb C)$, where
  $\epsilon$ has entries 1 on y and $-1$ on x.
* At zero margins take one copy of the trivial character in
  degree p for $0\le p\le n-1$.

To prove this, use the principal scaling bundle above E.
Contraction with the scaling vector field gives an exact resolution
of the descended p-forms by invariant forms upstairs of degrees
$p,p-1,\ldots,0$. In local bundle coordinates this is contraction
along the invertible scaling coordinate. Taking invariants on each
chart is exact by the weight decomposition.

For the Čech cover $y_a\ne0$, fix a monomial weight and use
logarithmic differentials as labels. Polynomial forms can use
a label only at a positive exponent. In degree j they give
$\bigwedge^j\mathbb C^H$ at balanced nonnegative margins.
In positive total the truncated contraction complex has cohomology
only at its left end, as claimed. To check higher Čech degrees,
fix the wedge of ordinary differentials. Subtracting its exponents
leaves the coefficient monomial. A term with some negative y
exponents is Čech acyclic unless all n are negative, since an
unused chart index contracts the corresponding simplex complex.
In the latter case the weight including differentials is nonpositive
in every y slot and nonnegative in every x slot. Balance forces
the zero weight, with every y differential present. Finally the
part of x-degree zero in the descended forms is precisely the
forms on projective space. For $p < n$ only the last term of
the contraction resolution has cohomology at zero weight, in
total degree p. For $p\ge n$ the projective p-forms vanish.
This proves the assertion in every weight.

With $p=m-l$, each nonzero cohomology group in degree i of
(6) has $l-i\ge0$, with equality only at $l=i=0$. Indeed at zero
margins the difference is $m-2p\ge1$. The resulting total
complex therefore has no higher sheaf cohomology, and its
degree-zero cohomology is a quotient of the global functions
on E with B adjoined. There is no positive homological degree
because the sheaf Koszul complex resolves the critical locus.
The global functions are generated by the entries of $y x^{\mathsf t}$
and B, by the weight calculation for zero-forms. The kernel of
restriction consists of the functions vanishing on the reduced
image. Thus the derived pushforward to the affine matrix space
has just the module L in degree zero.

**Free terms.** Adjoin the variables A and the Koszul complex
on $A_{ij}-y_i x_j$ for the graph. These equations are monic in
separate new variables. The combined Čech and Koszul complex
is S-free and resolves L. Split off the Čech boundaries over
$\mathbb C$ weight by weight, extending scalars to S. Equivalently
split each Čech complex into its cohomology and pairs joined by
the identity. Eliminating the pairs in the total differential uses
only finite sums because every other differential lowers the total
Koszul degree. The remaining free terms are the cohomology above
times the exterior generators of the graph, labelled by P.
They have weight (1) and homological degree $|P|+m-p-i$.
This gives the table of Theorem 1 so far without the bound on
$(r,c)$.

## 4. Why the bounded polytope suffices

Reduce the two Koszul differentials modulo the homogeneous
maximal ideal of S. The critical differential vanishes since it
is linear in B. The graph differential is, up to sign, contraction
by the entries of $y x^{\mathsf t}$. For each p the homology
computing $\mathrm{Tor}^S(L,\mathbb C)$ is therefore obtained
from the derived sections of

```math
\Omega_E^p\otimes\mathrm{Koszul}(y_i x_j)_{i,j}, \tag{7}
```

with the shift and twist in (6). First omit that shift and twist.
We prove that all the weights of this homology satisfy

```math
r(I)-c(J)\le |I|(n-|J|)\qquad (I,J\subseteq\{1,\ldots,n\}), \tag{8}
```

where sums over subsets are denoted by parentheses. The calculation
in §3 already gives nonnegative margins with equal totals.
Together these conditions are equivalent to the zero-one matrix
bound. Indeed the source-to-row capacities are r, all row-to-column
capacities are one, and the column-to-sink capacities are c.
The cuts with rows I and columns J on the source side give (8).
Integral maximum flow gives the desired table.

Let $\mathsf Z,\mathsf X$ denote the two spaces of coordinate
labels. On the zero section write

$$ K:=\ker(\mathsf Z\otimes\mathcal O\longrightarrow\mathcal O(1)),\qquad e_i\longmapsto y_i. $$

On chart a, the entries $y_a x_j$ form a regular sequence cutting
out the zero section, and every other entry is a multiple of one
of them. Eliminating those multiples gives the homology sheaves
of (7) in degree l on the zero section,

```math
\bigwedge^p\big(\Omega_{\mathbb P^{n-1}}\oplus(\mathcal O(1)\otimes\mathsf X)\big)\otimes\bigwedge^l(K\otimes\mathsf X). \tag{9}
```

The redundant generators glue as the kernel K tensored with
$\mathsf X$, and the zero section splits the cotangent sequence.
It suffices to prove the bound on the cohomology of each sheaf
(9), by the spectral sequence for cohomology of a complex.

Give $Z_i$ charge 1 for $i\in I$, $X_j$ charge $-1$ for
$j\in J$, and all other labels charge zero. This measures the
left side of (8). On chart a, a basis of K has labels $Z_i$
for $i\ne a$, from $e_i-(y_i/y_a)e_a$. The missing label
$Z_a$ occurs in $\mathcal O(1)$. For each column j the two
exterior factors involving $\mathsf X$ thus use a subset of
all n labels $Z_i X_j$, without repetition. Their total charge
is at most the right side of (8).

* On the union of charts with $a\in I$, the affine coordinates
  $y_i/y_a$ and their differentials have nonpositive charge.
  Intersections of these charts invert only neutral coordinates.
  Thus the same bound holds on the Čech complex of this open set.
* For cohomology supported on the complement, use the charts
  with $a\notin I$. The complement is cut out there by the
  $|I|$ coordinates $y_i/y_a$ for $i\in I$. The local cohomology
  of a free module along these coordinates uses strictly negative
  powers of every one, by tensoring the one-variable localization
  complexes. This subtracts at least $|I|$. Exterior powers of
  the projective cotangent bundle add at most $|I|$ from their
  coordinate differentials. Intersections again invert only
  neutral coordinates.

The localization sequence proves (8), with empty or full I also
immediate from nonnegativity and equal totals. This argument
bounds the homology, even though individual free terms before
cancellation can lie outside the polytope.

For each infeasible margin and p the reduced complex is now
acyclic. Split it into pairs over the field. Lift their bases
homogeneously and cancel these pairs over S. To justify this
for the initially infinite complex, the ordinary generator
degrees $2(m-p)-n+|r|$ are bounded below and only finitely many
generators occur at each degree. After the constant differential
is split, every positive-degree entry strictly lowers generator
degree. Iterated substitutions therefore terminate on each
generator. This leaves exactly the feasible terms and proves the
first part of Theorem 1. There are finitely many since the total
flow is at most $n^2$.

## 5. The second rank condition and the correction

Let J be the ideal of the entries of A in L. On the dense stratum
of ranks $1,n-1$, the adjugate of B is proportional to A since
both have the same image and kernel. Thus in the fraction field
of L there is a nonzero scalar function $\xi$ such that

$$ \mathrm{adj}(B)=\xi A. $$

The ratio has weight v by the complementary minor formula.
Multiplication by $\xi$ identifies $vJ$ with the ideal in L of
the $(n-1)$-minors of B. This is the full ideal of $Z_{1,n-2}$
in the conormal variety by `f15562b:notes/bdd_hook_circular.md`,
§8, proof of (12) following (11). In that argument the highest
vectors vanishing on the smaller rank stratum are divisible by
the trailing minor of size $n-1$. Stability of the minor ideal and
complete reducibility give ideal equality. Meanwhile setting A
equal to zero in L gives exactly $\mathbb C[B]/(\det B)$ by
the A-grading and the reduced determinant hypersurface. Hence

```math
0\longrightarrow J\longrightarrow L\longrightarrow S/(A,\det B)\longrightarrow0,\qquad 0\longrightarrow vJ\xrightarrow{\xi}L\longrightarrow R\longrightarrow0. \tag{10}
```

Lift the first quotient to a chain map $F\to Y$ and take its
mapping fibre. This resolves J with terms $F_i\oplus Y_{i+1}$
and a temporary term $Y_0$ in degree $-1$. The surjection onto
that last free module splits. Lift the second injection from the
twisted fibre to F, using zero on the split contractible part.
Its mapping cone gives exactly (2), including that part. The lifts
can be chosen equivariantly by homogeneous splittings. Taking
Euler characters gives (3).

For later use let $H_i:=\mathrm{Tor}^S_i(L,\mathbb C)$ and
$\overline Y_i:=Y_i\otimes_S\mathbb C$. The long exact sequences
of (10) show that $\mathrm{Tor}^S_i(R,\mathbb C)$ is a subquotient
of

```math
H_i\oplus v H_{i-1}\oplus v\overline Y_i. \tag{11}
```

This holds for the two general linear groups acting on the two
index spaces and the independent scaling by $\beta$. The entries
of A transform as $\mathsf Z\otimes\mathsf X$ and those of B
as the dual twisted by $\beta$. Both D and v are characters of
this group. This argument does not require equivariant choices
of bases for the individual flows.

## 6. Lifting to the three-corner tangent cone

By `b498edc:notes/bdd_hook_germ.md`, §1, Theorem 1, (1)–(3),
and §§2–4, the hook germ for the vertical strip in §2 is a
smooth factor times the reduced closure of

```math
AB=BA=UV\,1_n,\qquad \det A=(-1)^n U(UV)^{n-2},\qquad UV\ne0.
```

Indeed there are no horizontal adjacencies and $k-n$ vertical
ones. The two remaining ranks are 1 and $n-2$. The pivot
variables U and V form a regular sequence cutting out the
variety of R. Their weights are $D/\beta^{n-2}$ and v.

For three isolated corners this closure is the affine Plücker cone
of $\mathrm{Gr}(3,6)$, by the chart in
[the ambient note, §6](macdonald_flow_tangent_cone.md).
The 20 Plücker variables are U, the nine A entries, the nine
signed B entries and V, up to signs. Here every variable has
ordinary degree one and the equations of the closure are homogeneous.
The actual tangent cone is therefore this cone times two free
translations, with two additional ambient linear equations of
weights q and u. In this case $C=P_1=0$ in (5) and

```math
\mathcal N_1(T)=qt^6 K_{V_{T}}(\mathrm{TC}_{T})=qt^6(1-q)(1-u)K_R. \tag{12}
```

**Lifting the resolution.** Let G be the Plücker ring over
$S[U,V]$. Reduction of a minimal graded free resolution of G
modulo U and V resolves R, since the Koszul complex on these
variables is exact in positive degrees on G. It stays minimal.
Thus its free generators and their characters agree with those
of the minimal S-resolution of R. Any finite graded resolution
(2) splits into that minimal resolution and pairs joined by
units. Lifting the pairs and the changes of basis gives a
resolution of G with the flow terms, reducing to (2). Equivalently
one can lift generators successively, since the successive
syzygies also have vanishing higher Tor against $S[U,V]/(U,V)$.
These operations can be done in each torus weight.

Extend by the two translation variables and tensor with the
Koszul complex of the two linear equations. This proves the
resolution claim for $\mathrm{TC}_{T}$ in its original ambient
space. The same operation on the minimal resolution stays
minimal. The two pivots are regular on the hook germ in all sizes,
but for $n>3$ the displayed determinant identity has different
ordinary degrees on the two sides. This proof makes no assertion
that the pivots stay regular after taking the tangent cone in
those sizes.

## 7. Deriving the minimal Betti characters from the flows

Run `python3 -B tools/check_flow_plucker_resolution.py` from
the repository root. The computation uses integers and rational
ranks. Here is the procedure and the argument for why it determines
the answer.

**Step 1. Compute the conormal Tor.** There are 328 feasible
margins in 34 orbits under independent row and column permutations.
For fixed margins, a direct mask P determines $\rho,\sigma$ by
subtraction. There are 26,732 feasible forward points in total.
Compute (7) for one representative of each orbit and $0\le p\le5$.

For $p\le2$ the invariant contraction resolution in §3 has no
higher Čech terms in cohomology, since every wedge uses fewer
than three y differentials. Thus we use the entire truncated
contraction complex. In exterior degree j a basis consists of
j-subsets of the occupied endpoints. The corresponding homological degree is

$$ |P|+5-2p+j. $$

Reverse the sign of the logarithmic x labels so that contraction
is ordinary alternating deletion. The other differential deletes
a direct edge, with the corresponding inclusion of endpoint sets.
The product sign on contraction is $(-1)^{|P|}$. For $p\ge3$,
the actual p-forms have no higher cohomology by §3. Use the
kernel of contraction in degree p directly. A basis at nonempty
support consists of contractions of the first endpoint wedged
with p others. After a support inclusion, the coefficients in the
new basis are the coefficients of wedges omitting the new first
endpoint. These descriptions give the matrices in `flow_tor`.
The checker verifies that consecutive maps compose to zero and
computes their ranks by exact column elimination.

There is a separate exhaustive check of the bound for $n=3$.
If some row and some column both have total greater than three,
toggling their common edge leaves both endpoints occupied in
the intermediate flow. The edge differential is the identity up
to sign between the two copies, so the complex is contractible.
Otherwise exchange the two endpoint sets if necessary to put
every column total at most three. The support complexes above are
symmetric in the two sets after the sign change. The total is
now at most nine. Up to independent row and column permutations,
the checker finds zero homology for all 14 excluded margins with
every part at most three and all 53 with a row exceeding three.

The resulting counts inside the bound are

| Terms | Total generators |
| --- | ---: |
| F from the bounded flows | 293,736 |
| Conormal Tor | 2,176 |
| Resolution (2) | 588,496 |
| Upper bound (11) | 5,376 |

**Step 2. Use all six labels.** A character of the matrix problem
has the form $\beta^b Z^r X^c$ with $|r|=|c|$, allowing negative
exponents. Its ordinary degree is $d:=2b+|r|$, where totals are
signed sums. Put $j:=-b$. The six Plücker exponents are

```math
(j+d-c_1,j+d-c_2,j+d-c_3,\ r_1-j,r_2-j,r_3-j). \tag{13}
```

Their sum is $3d$. Indeed the first Plücker coordinate has
weight $U=D/\beta$. Replacing one of the first three labels l
by label $3+i$ multiplies the weight by $Z_i X_l/U$.
Conversely, from a six-tuple e with sum $3d$, set
$j:=d-e_4-e_5-e_6$. Then $b=-j$, $r_i=j+e_{i+3}$ and
$c_i=j+d-e_i$. This identifies the lattice generated by the
Plücker weights with the balanced matrix characters.
In particular the minimal Tor after lifting is invariant under
every permutation of the six exponents. The two chosen pivot
variables need not themselves be invariant under the permutation.

In each homological degree take the minimum multiplicity in
(11) over all these permutations, using zero for missing weights.
This gives upper bounds with ranks

$$ (1,35,142,303,735,1092,735,303,142,35,1). $$

Only two characters can now occur in more than one homological
degree. They are $\beta^2$ in degrees 2 and 3 and $\beta^5$ in
degrees 7 and 8. Moreover, in homological degree 2 and ordinary
degree 4 the only possible weight is $\beta^2$. In homological
degree 8 and ordinary degree 10 it is $\beta^5$.

**Step 3. Exclude the two ambiguities.** A representation in
either of those last two positions must be a sum of copies of the
corresponding one-dimensional character. We can test for such
copies in (11) **before** the permutation bounds. If $T_i$ is
the character of (11), take

```math
[\beta^b Z^0 X^0]\,T_i\prod_{a < l}(1-Z_l/Z_a)(1-X_l/X_a). \tag{14}
```

This gives the multiplicity of the trivial representation in
both index groups at $\beta^b$. Indeed multiplying a Schur
character by the Weyl denominator gives its alternating
numerator divided by the leading staircase monomial. A constant
term requires the shifted highest weight to be a permutation
of the staircase, which forces highest weight zero. This works
also for Laurent characters by determinant twisting.

The checker gets zero for both $(i,b)=(2,2)$ and $(8,5)$.
By (11) they are excluded. Every weight is now possible in at
most one homological degree, so the signed Euler coefficient
uniquely determines its multiplicity. This is the calculation
in `predict`. It gives 1,432 distinct weights and the ranks

$$ (1,35,140,301,735,1080,735,301,140,35,1). $$

There are 936 further adjacent pairs to cancel in (11).
The calculation determines their multiplicities by degree and
weight. It does not compute the polynomial matrices of the two
comparison maps in §5.

**Step 4. Independent comparisons.** Gruson, Sam and Weyman,
[*Moduli of Abelian varieties, Vinberg θ-groups, and free resolutions*,
arXiv:1203.2575v2, pp. 30–31, displays immediately before
Remark 6.11](https://arxiv.org/pdf/1203.2575v2#page=30),
list the characteristic-zero minimal resolution in Schur
modules for $\mathrm{Sym}(\bigwedge^3\mathbb C^6)$. The checker
expands their partitions by successive horizontal strips, taking
the complementary partitions in the six-by-seven rectangle for
the second half. The resulting characters agree in every weight
and homological degree with Step 3. The published list is used
only for this comparison.

For the union tangent cone include the two linear equations as
in §6. The minimal ranks in the original ambient space are

$$ (1,37,211,616,1477,2851,3630,2851,1477,616,211,37,1). $$

Finally specialize $\beta=qu$ and $M_{ij}=q w_i/w_j$, with
three independent cell labels $w_i$. The alternating character
of these 14,016 generators, multiplied by $qt^6$, agrees in
all 865 terms with the separate
[direct enumeration](../tools/check_flow_tangent_cone.py) of (12).

## 8. Scope of the construction

The proof gives a resolution indexed by **decorated** flows.
Even in the smallest three-corner example, the number of
undecorated points, the ranks before and after cancellations,
and the number of nonzero Euler coefficients are different.
There is no asserted basis of the coordinate ring or toric
degeneration. For multiple intermediate vertices the missing
steps include an analogue of the critical equations in §3
giving the block weights, and a proof of the analogue of (8)
for its homology. The change of frame in the general ambient
theorem must also be incorporated for horizontal overlaps.
The constructions in §§3–7 are written and computational results.
The next section records the Lean statement and the implications
proved without assuming a construction.

## 9. The flow resolution conjecture

Take nonempty inputs with positive ordinary Littlewood–Richardson
coefficient. In [MacdonaldFlowCone](../StanleyConj/MacdonaldFlowCone.lean)
the predicate `MacdonaldFlow.Supported` is positivity alone.
`MacdonaldFlow.Cone.FlowResolutionConjecture` adds the two
nonemptiness conditions. Schur support already implies matched sizes.

**Which cone and which ambient space.** Let W be the skew module
of the [ambient note, §§2–4](macdonald_flow_tangent_cone.md).
In this paragraph use the notation of that note, so D is the
character of the endomorphism space of W over $\mathbb C$.
Let M denote the mixed hook character and $D_s$ the character
of the direct slots. Equation (10) and the trace identity in
§3 of that note give an equality of actual characters,

$$ \mathcal V_s+M+qD=V_{T}+D_s+\beta D. $$

`Cone.Presentation` prescribes this character and the dimension
of $\mathcal V_s$. It requires an isomorphism of its homogeneous
quotient ring with the chart quotient by the lowest forms of
the union ideal. The maps in both directions preserve the two torus
weights and ordinary degree. In particular the presentation must
retain the scheme structure.

**Which terms are grouped.** A fibre b fixes the entire direct
mask P with its levels, and the two total margins r and c. Keep
all intermediate routings in that fibre. Denote its physical
sum by

$$ N_b:=\sum_{F\in b}W_\mu(F)Z^r X^c. $$

The conjecture asks for a finite equivariant free resolution
of this cone ring over the ambient polynomial ring. Assign each
free generator g to a feasible fibre $b(g)$. Write $i_g$ for its
homological degree, and $a_g,d_g$ for its two torus exponents.
At the physical nodes each fibre must satisfy

```math
N_b=q^{a(\mu)}t^{k(k+1)/2}\sum_{g:\,b(g)=b}(-1)^{i_g}q^{a_g}u^{d_g}.
```

The proposed condition `Cone.ExteriorLabels` also compares
generator lists **before** taking the alternating character.
Subtract the contributions of the direct mask from the margins.
For each resulting pair of through margins, one multiset of
homological degrees and refined weights must work for all feasible
masks. Each occupied direct slot adds one to the homological
degree, its physical weight to the torus character in additive
notation, and one to the ordinary grading. This is how the
exterior generators in §3 act. For one intermediate vertex
`MacdonaldFlow.fibre_injective_one` proves that the mask and
margins determine every forward coordinate.

**Why the grouping is necessary.** Use the supported square
$T=((2,2),(2);(2,2,2))$ of the ambient note, §7. Take no direct
edges and send one unit from a source to the sink of the same
column. There are four routings. Write $z=t/q$. Multiply each
physical summand by $1+z$ before setting $q=2$ and $t=-2$.

| Routing | Value after multiplication |
| --- | ---: |
| First vertex only | −1260 |
| Second vertex only | −1260 |
| Both vertices with the type A edge | 2520 |
| Both vertices with the type B edge | 0 |

For instance, in the second row only the $e_1^2$ and $e_2$
words contribute. With the coefficients A and B in
`fd31fdf:notes/bdd_kernel_flows.md`, §5, (13), the unmultiplied
summand at that routing is

$$ qt(q-1)\left(A\beta^2(1+z)(1-z)+B\beta\frac{(1-z)(2+z)}{2(1+z)}\right). $$

Here $qt$ is the common node product of a column of height two.
At the specified point $B=-315$ and $\beta=-1$, giving the
second row. Any Laurent polynomial multiplied by $1+z$ would
vanish at this point. Thus a finite list of generators for each
individual routing with its original rational weight is impossible.
The four values sum to zero.

The [checker](../tools/check_flow_tangent_cone.py), run as
`python3 -B tools/check_flow_tangent_cone.py --size 13`,
checks these values and exact division by $2(1-z)^2(1+z)$
over the integers for each of 85 pairs of through margins.
Restoring a mask and the node monomial multiplies by a signed
monomial, so this checks all 4,624 fibres of the 194,878 points.
The [stabilization proof](macdonald_flow_stabilization.md) uses
this integrality to construct the required exterior labels in the
square. It proves the general statement from the written ambient
and kernel formulas and the existence of graded free resolutions.
The explicit construction permits contractible summands.

**Lean implications.** In
[MacdonaldFlowResolution](../StanleyConj/MacdonaldFlowResolution.lean)
the definition requires exactness in every refined weight. A single
polynomial-linear map must induce the differential on all pieces
of a given homological degree. The same applies to the augmentation.
`FreeTerms.Resolution.kPoly_eq_sum` proves the signed delta formula
by rank-nullity, cancellation of successive images and the formula
for the zero ideal. `kEval_eq_sum` then specializes the result.

In the namespace `MacdonaldFlow.Cone`,
`RealizesWeights.integral_fibre` constructs an integral Laurent
polynomial for every fibre from the assumed fibre identities.
`ambientSpaceTheorem_of_flowResolutionConjecture` proves the
implication to `AmbientSpaceTheorem`. It only needs exactness
and the fibre identities. The exterior condition is a further
requirement on the proposed construction.

The converse under two additional hypotheses is now
`flowResolutionConjecture_iff_ambientSpaceTheorem` in
[MacdonaldFlowDiagramCriterion](../StanleyConj/MacdonaldFlowDiagramCriterion.lean).
The [ambient theorem](inprogress/flow-geometry/triangle.md#scope-and-proof-dependencies)
is now proved by `ambientSpaceTheorem_holds` for nonempty inputs
on Schur support. This gives the total alternating character.
To obtain the generator labels and differentials by
[stabilization](macdonald_flow_stabilization.md#5-geometric-inputs-and-lean-status),
the Lean proof still requires `GradedResolutionTheorem` and
`FreeDiagramFormula`.
