# A resolution from the one-vertex flow polytope

**13 December 2026.** This note constructs free resolutions whose
terms are indexed by the lattice points of the flow polytope with one
intermediate vertex, and uses them for the three-corner triple
$T=((2,1),(2,1);(3,2,1))$.

- **Theorem 1 (§§1, 3–5).** For every number $n\ge2$ of columns, the
  lattice points of the flow polytope $𝒫_{n,1,1}$, decorated by
  exterior labels and a choice of summand, index the generators of a
  finite equivariant free resolution of the coordinate ring $L$ of a
  conormal variety. A second resolution, of the coordinate ring $R$ of
  a smaller variety, is obtained from it. Written proof.
- **Equations (3)–(5) (§2).** These resolutions compute the cleared
  flow numerator of every supported triple with first input
  $\mu=(2,1^{k-2})$ and a vertical strip $\lambda/\nu$, and, through
  the [ambient theorem](ambient_theorem.md), the K-polynomial of its
  union tangent cone. Written proof. The ambient theorem used here has
  a Lean proof.
- **§6.** For the three corners the resolution of $R$ lifts to a
  finite free resolution of the coordinate ring of the union tangent
  cone. Its signed weights are the flow weights, up to the common
  monomial $qt^6$. It is far from minimal. Written proof.
- **§7.** For the three corners, the minimal Betti characters are
  derived from the flows. The proof computes the differentials of a
  rank-one matrix problem and uses symmetry to determine the
  cancellations in two exact sequences. Exact computation over the
  rationals with
  [`checks/check_flow_plucker_resolution.py`](../../../checks/check_flow_plucker_resolution.py),
  which recovers the characters before comparing them with the
  published resolution of the Plücker cone. It was run again on
  14 December 2026 and gave the recorded output.
- **§9.** The flow resolution conjecture for arbitrary supported
  triples, its Lean formulation
  [`MacdonaldFlow.Cone.FlowResolutionConjecture`](../../../StanleyConj/MacdonaldFlowCone.lean),
  and the implications that Lean proves. [Stabilization](stabilization.md)
  gives a written proof allowing identity pairs, that is, direct
  summands consisting of two free generators of equal shift in adjacent
  homological degrees, with the identity as differential. Lean
  deduces the statement from the ambient theorem together with two
  explicit hypotheses.

The [resolution for the hook family](hook_resolution.md) extends the
argument to all supported triples with first input $(2,1^{k-2})$ of
size $k$. For a vertical strip in four or more columns it uses a
filtration of the cone ring in place of the regular section used
here. The [guide](three_computations.md) explains how the polytope
enters.

In the generality $n\ge2$ the complex resolves the regular section $R$
of the hook germ, not the tangent cone itself. With the factors of §2
it computes the K-polynomial of the actual tangent cone. The lift to a
resolution of the tangent cone in §6 uses homogeneity, which holds in
the three-corner case. For arbitrary supported triples the
[ambient theorem](ambient_theorem.md) is an equality of
K-polynomials, not of resolutions.

**Sources on unpushed branches.** These notes of the project can be
read with `git show <commit>:notes/<file>`.

| File | Title | Commit | Branch |
|---|---|---|---|
| `bdd_kernel_flows.md` | *Flow polytopes for arbitrary inputs and a positive formula for two shifts* | `fd31fdf` | `codex/bdd-circular-lattice` |
| `bdd_flow_precedents.md` | *A bounded polytope for the Macdonald pairing and its precedents* | `18994f9` | `codex/bdd-circular-lattice` |
| `bdd_determinantal.md` | *Fractional subdivision for the determinantal kernel* | `fd31fdf` | `codex/bdd-circular-lattice` |
| `bdd_hook_kernel.md` | *The lattice kernel and both walls for arbitrary hooks* | `04e01bf` | `codex/bdd-circular-lattice` |
| `bdd_first_column.md` | *The first column as a polynomial parameter* | `8ee4644` | `codex/bdd-circular-lattice` |
| `bdd_hook_circular.md` | *Stanley 8.3 for every hook via circular complexes* | `f15562b` | `codex/stanley-83` |
| `bdd_hook_germ.md` | *The union germ and both limit dimensions for an arbitrary hook* | `b498edc` | `codex/stanley-83` |
| `bdd_lattice_diagrams.md` | *Lattice diagrams for every Macdonald triple* | `1a5ac5d` | `codex/bdd-circular-lattice` |

## 1. The complex indexed by flows

Work over $ℂ$. Fix $n\ge2$ and use independent characters $Z_i$,
$X_j$ ($1\le i,j\le n$) and $\beta$. Put

$$ M_{ij}:=Z_iX_j,\qquad D:=\prod_iZ_iX_i,\qquad v:=\beta^{n-1}/D,\qquad z:=\beta^{-1},\qquad \Delta:=\prod_{i,j}(1-M_{ij}). $$

Let $S:=ℂ[A,B]$ be the polynomial ring in the entries of two square
matrices $A$ and $B$ of size $n$, where $A_{ij}$ has weight $M_{ij}$
and $B_{ji}$ has weight $\beta/M_{ij}$. Thus $\det B$ has weight
$\beta v$. Give all entries of both matrices ordinary degree one, so
that $\beta$ has degree two and $D$ has degree $n$. For ranks $a$ and
$b$ let

```math
Z_{a,b}:=\{(A,B):AB=BA=0,\ \mathrm{rank}\,A\le a,\ \mathrm{rank}\,B\le b\}
```

with the reduced structure. The subscripts distinguish these varieties
from the node variables $Z_i$. We need the two rings

$$ L:=ℂ[Z_{1,n-1}],\qquad R:=ℂ[Z_{1,n-2}]. $$

The variety of $L$ is the closure of the conormal bundle of the
stratum of matrices $A$ of rank one. The variety of $R$ is the
subvariety on which the rank of $B$ drops by one more. Write $K_L$ and
$K_R$ for their K-polynomials over $S$. A free generator of weight $w$
in homological degree $i$ contributes $(-1)^iw$.

A lattice point of $𝒫_{n,1,1}$, the flow polytope with one
intermediate vertex and capacity one, consists of the following data,
in the conventions of `bdd_kernel_flows.md`, §1, and
`bdd_flow_precedents.md`, §1.

* A subset $P$ of the $n^2$ direct edges. Its row and column counts are
  $r(P)$ and $c(P)$.
* Nonnegative integer vectors $\rho$ and $\sigma$ with equal totals.
  They record the amounts from the intermediate vertex to the sinks
  and from the sources to that vertex, respectively.
* With $r:=r(P)+\rho$ and $c:=c(P)+\sigma$, the pair $(r,c)$ must be
  the row and column sums of a zero-one matrix. This matrix, the return
  table, only certifies feasibility and is not counted.

Let $h$ be the number of positive entries of the concatenated vector
$(\rho,\sigma)$, and put $m:=2n-1$.

**Theorem 1.** There is a finite torus-equivariant free resolution $F$
of $L$ over $S$ with the following generators for each such lattice
point. The generator with label $p$ has weight

```math
\frac{\beta^{m-p}}{D} Z^r X^c. \qquad\text{(1)}
```

| Intermediate flow | Range of $p$ | Multiplicity | Homological degree |
| --- | --- | --- | --- |
| Positive | $0\le p\le h-1$ | $\binom{h-1}{p}$ | $\lvert P\rvert+m-p$ |
| Zero | $0\le p\le n-1$ | 1 | $\lvert P\rvert+m-2p$ |

Let $Y$ be the Koszul resolution on all entries of $A$ and on
$\det B$. Then $R$ has a free resolution with terms

```math
F_i\oplus v F_{i-1}\oplus v Y_i, \qquad\text{(2)}
```

where $v$ denotes a twist by that character. The last summand is
indexed by the points with zero intermediate flow, together with a
binary choice for $\det B$, in addition to $P$. All the indexing is by
the projected polytope. The construction uses choices of splittings
and of lifts of maps.

**Example.** Take $n=3$. Choose one direct edge and send one unit
through the vertex between a different pair of endpoints. The two
occupied boundary edges give $h=2$. The two generators of $F$ are in
homological degrees 6 and 5, and together they contribute
$\beta^5(1-z)Z^rX^c/D$. If instead no units pass through the vertex,
the single direct edge gives generators in degrees 6, 4 and 2. These
correspond to the three terms of $1+z+z^2$.

## 2. How this computes the K-polynomial of the tangent cone

Let $S_{n,1}$ be the normalized series of `bdd_hook_kernel.md`, §1,
(1), and §2, Theorem 2. Its constant term is $1+z+\cdots+z^{n-1}$. At
positive intermediate flow its coefficient of $Z^\rho X^\sigma$ is
$(1-z)^{h-1}$. By `bdd_determinantal.md`, §2, (3), this series comes
from differential forms on a resolution of the locus of matrices of
rank one. Here we use the version of that resolution by the image
line.

Before the margin bound is imposed, summing (1) gives the series
multiplied by $-\beta^m/D$ and by the exterior factor $\Delta$ of the
direct edges. Section 4 proves that the terms outside the bound form
acyclic complexes after reduction to the origin. Thus

```math
K_L=-\frac{\beta^m}{D}\Delta S_{n,1},\qquad K_R=(1-v)K_L+v(1-\beta v)\Delta. \qquad\text{(3)}
```

The second term of $K_R$ comes from setting $A$ equal to zero on the
conormal variety, as proved in §5. The points of $F$ with zero
intermediate flow give a separate contribution.

**The hook family.** Take a supported triple with nonempty inputs,
$\mu=(2,1^{k-2})$ of size $k\ge2$, and $\lambda/\nu$ a vertical strip
in $n$ columns of heights $h_i$. Use the physical nodes of the
[ambient theorem, §1](ambient_theorem.md#1-the-two-formulas-and-the-result),
with $u:=t^{-1}$ and $\beta:=qu$. Then $M_{ii}=\beta u^{-h_i}$,
$D=\beta^nt^k$ and $v=1/(\beta t^k)$. Let
$B_j:=\prod_{\ell=1}^j(t^\ell-1)$. The first-column input of
`bdd_first_column.md`, §1, (1)–(2), and its example with one box gives
the cleared numerator

$$ 𝒩_1(T)=B_{k-2}(q-1)\Delta\big((qt^{k-1}-1)\beta^{n-1}S_{n,1}-(t^k-1)\big). $$

Indeed the duality factor on the term with one box is
$(q-1)/(t-1)$, and $ℋ_n[e_1]=\beta^{n-1}S_{n,1}$, where $ℋ_n$ is the
unbounded kernel of the [lattice flag note](lattice_flags.md), §1.
These products are first cleared in independent nodes, and the values
of $D$ and $v$ are inserted afterwards. Equation (3) gives

```math
𝒩_1(T)=-\frac{B_{k-2}(q-1)}{\beta v^2}K_R=qt^{k(k+1)/2}(1-q)\prod_{j=1}^{k-2}(1-u^j)K_R. \qquad\text{(4)}
```

After the factor $1-v$ is expanded and the labels are summed, (4) holds
separately at each forward point. The first two summands of (2) give
the elementary term, and the last summand gives the constant term.

By [the ambient theorem, (4) and (6)–(7)](ambient_theorem.md), the
K-polynomials of the actual tangent cone are

```math
K_{𝒱_1}(\mathrm{TC}_{T})=(1-q)\prod_{j=1}^{k-2}(1-u^j)K_R,\qquad K_{V_{T}}(\mathrm{TC}_{T})=𝖾(C)\,𝖾(P_1)\,K_{𝒱_1}(\mathrm{TC}_{T}). \qquad\text{(5)}
```

Here $C$ is the space of normal directions of the nested pair, $P_1$ is
the space of discarded chain levels, and $𝖾$ is the product of one
minus each weight. The image $I$ of the change of frame vanishes for a
vertical strip, and $J_1=0$ since every growing column has height at
least one. Equations (4) and (5) do not include the endpoint factor.
To recover the Macdonald pairing from (4) one still multiplies by the
endpoint correction and by the reversed-hook and interaction factors of
the ambient theorem, (3). In the conventions of wall factorization, the
comparison with the active factor alone is `bdd_hook_kernel.md`, §1,
(3). The exterior factor, the observer factor and the residual unit of
that comparison are separate factors. Flow labels are not physical
Stanley diagrams.

## 3. A resolution before imposing the margin bound

Let $E:=\mathrm{Tot}(𝒪(-1)^{\oplus n})$ over $ℙ^{n-1}$. Represent its
points by vectors $y\ne0$ and $x$ in $ℂ^n$, modulo
$(y,x)\sim(cy,c^{-1}x)$. The coordinates $y_i$ and $x_j$ have
characters $Z_i$ and $X_j$. The map $(y,x)\mapsto A=yx^{\mathrm t}$
to matrices is proper, since $E$ is the incidence variety of a matrix
and a line containing its image. The dimension of $E$ is $m$. On the
chart $y_a\ne0$ the coordinates are $y_i/y_a$ for $i\ne a$ and $y_ax_j$.
The determinant of the cotangent bundle is the trivial line of
character $D$. Indeed, contracting the volume form of $ℂ^n\times ℂ^n$
with the scaling vector field gives a form that descends to a nowhere
vanishing $m$-form of weight $D$.

**Critical equations.** On the product of $E$ with the space of
matrices $B$, differentiate $\mathrm{tr}(Byx^{\mathrm t})$ along $E$
only. The equations are

$$ By=0,\qquad x^{\mathrm t}B=0. $$

Locally the first $n$ equations eliminate one column of $B$. The
other $n-1$ equations pair the remaining columns with the fibre
coordinates. Away from the zero section this is a vector bundle over an
irreducible open subset of $E$. Along the zero section, the vanishing
of the $n$ fibre coordinates has codimension $n$ after the first
elimination, so no component of the locus of the remaining $n-1$
equations lies there. Hence the equations have the expected
codimension, form a regular sequence locally, and define a reduced
irreducible scheme by unmixedness and generic smoothness. Its image
under the proper map is $Z_{1,n-1}$. At $A=0$ the choice of $y$ is
exactly a line in the kernel of $B$.

The term of the Koszul complex of these equations in homological degree
$l$ is

```math
\beta^l\bigwedge^l T_E=\frac{\beta^l}{D}\Omega_E^{m-l}. \qquad\text{(6)}
```

A coordinate of weight $w$ gives a derivative of weight $\beta/w$,
which determines the twist. For the moment take derived global
sections over $E$, with coefficients polynomial in $B$.

**Cohomology of forms.** In the weight $Z^\rho X^\sigma$ the
cohomology of $\Omega_E^p$ is the following, and is zero in all other
weights.

* At nonzero nonnegative margins $(\rho,\sigma)$ of equal total, let
  $H$ be the set of occupied endpoints and $h:=|H|$. The cohomology is
  $\bigwedge^p\ker(\epsilon:ℂ^H\to ℂ)$ in degree zero, where $\epsilon$
  has entries $1$ on the $y$ endpoints and $-1$ on the $x$ endpoints.
* At zero margins it is one copy of the trivial character in degree
  $p$, for $0\le p\le n-1$.

To prove this, use the principal $ℂ^\times$-bundle
$(ℂ^n\setminus0)\times ℂ^n\to E$. Contraction with the scaling vector
field gives an exact resolution of the descended $p$-forms by
invariant forms upstairs of degrees $p,p-1,\ldots,0$. In local bundle
coordinates this is contraction along the invertible scaling
coordinate. Taking invariants on each chart is exact by the weight
decomposition.

For the Čech cover by the charts $y_a\ne0$, fix a monomial weight and
use logarithmic differentials as labels. A polynomial form can use a
label only at a positive exponent. In degree $j$ these forms give
$\bigwedge^jℂ^H$ at balanced nonnegative margins. In positive total
degree the truncated contraction complex has cohomology only at its
left end, as claimed. For the higher Čech degrees, fix the wedge of
ordinary differentials. Subtracting its exponents leaves the
coefficient monomial. A term with some negative exponents of $y$ is
Čech acyclic unless all $n$ are negative, since an unused chart index
contracts the corresponding simplicial complex. In the latter case the
weight including differentials is nonpositive in every $y$ slot and
nonnegative in every $x$ slot. Balance forces the zero weight, with
every differential of $y$ present. Finally, the part of $x$-degree zero
in the descended forms is exactly the forms on projective space. For
$p < n$ only the last term of the contraction resolution has cohomology
at zero weight, in total degree $p$. For $p\ge n$ the $p$-forms on
projective space vanish. This proves the assertion in every weight.

With $p=m-l$, each nonzero cohomology group in degree $i$ of (6) has
$l-i\ge0$, with equality only for $l=i=0$. Indeed at zero margins the
difference is $m-2p\ge1$. The total complex therefore has no higher
sheaf cohomology, and its cohomology in degree zero is a quotient of
the global functions on $E$ with $B$ adjoined. There is no cohomology
in positive homological degree, because the Koszul complex of sheaves
resolves the critical locus. By the weight calculation for zero-forms,
the global functions are generated by the entries of $yx^{\mathrm t}$
and $B$. The kernel of restriction consists of the functions vanishing
on the reduced image. Thus the derived pushforward to the affine
space of matrices is the module $L$ in degree zero.

**Free terms.** Adjoin the variables $A$ and the Koszul complex on the
graph equations $A_{ij}-y_ix_j$. These equations are monic in separate
new variables. The combined Čech and Koszul complex is free over $S$
and resolves $L$. Split off the Čech boundaries over $ℂ$ weight by
weight and extend scalars to $S$. Equivalently, split each Čech complex
into its cohomology and pairs joined by the identity. Eliminating the
pairs in the total differential uses only finite sums, because every
other differential lowers the total Koszul degree. The remaining free
terms are the cohomology above times the exterior generators of the
graph equations, which are labelled by $P$. They have weight (1) and
homological degree $|P|+m-p-i$. This gives the table of Theorem 1,
without the bound on $(r,c)$.

## 4. Why the bounded polytope suffices

Reduce the two Koszul differentials modulo the homogeneous maximal
ideal of $S$. The critical differential vanishes, since it is linear
in $B$. The differential of the graph equations is, up to sign,
contraction by the entries of $yx^{\mathrm t}$. For each $p$ the
homology computing $\mathrm{Tor}^S(L,ℂ)$ is therefore obtained from the
derived sections of

```math
\Omega_E^p\otimes\mathrm{Koszul}(y_ix_j)_{i,j}, \qquad\text{(7)}
```

with the shift and twist in (6). First omit that shift and twist. We
prove that all weights of this homology satisfy

```math
r(I)-c(J)\le |I|\,(n-|J|)\qquad (I,J\subseteq\{1,\ldots,n\}), \qquad\text{(8)}
```

where $r(I)$ and $c(J)$ denote the sums of the entries of $r$ over $I$
and of $c$ over $J$. The calculation of §3 already gives nonnegative
margins with equal totals. Together these conditions are equivalent to
the existence of a zero-one matrix with margins $(r,c)$. Indeed, take
the network with capacities $r$ from the source to the rows,
capacity one from each row to each column, and capacities $c$ from
the columns to the sink. The cut with rows $I$ and columns $J$ on the
source side gives (8), and the integral maximum flow gives the matrix.

Let $𝖹$ and $𝖷$ denote the two spaces of coordinate labels. On the zero
section write

$$ K:=\ker(𝖹\otimes𝒪\longrightarrow𝒪(1)),\qquad e_i\longmapsto y_i. $$

On chart $a$, the entries $y_ax_j$ form a regular sequence that cuts
out the zero section, and every other entry is a multiple of one of
them. Eliminating those multiples gives the homology sheaves of (7) in
degree $l$ on the zero section,

```math
\bigwedge^p\big(\Omega_{ℙ^{n-1}}\oplus(𝒪(1)\otimes𝖷)\big)\otimes\bigwedge^l(K\otimes𝖷). \qquad\text{(9)}
```

The redundant generators glue to the kernel $K$ tensored with $𝖷$,
and the zero section splits the cotangent sequence. By the spectral
sequence for the cohomology of a complex, it suffices to prove the
bound for the cohomology of each sheaf (9).

Give $Z_i$ charge 1 for $i\in I$, $X_j$ charge $-1$ for $j\in J$, and
all other labels charge zero. The charge then measures the left side
of (8). On chart $a$ a basis of $K$ has labels $Z_i$ for $i\ne a$,
given by $e_i-(y_i/y_a)e_a$. The missing label $Z_a$ occurs in
$𝒪(1)$. For each column $j$, the two exterior factors involving $𝖷$
therefore use a subset of the $n$ labels $Z_iX_j$, without
repetition. Their total charge is at most the right side of (8).

* On the union of the charts with $a\in I$, the affine coordinates
  $y_i/y_a$ and their differentials have nonpositive charge.
  Intersections of these charts invert only coordinates of charge
  zero. Thus the same bound holds on the Čech complex of this open set.
* For cohomology supported on the complement, use the charts with
  $a\notin I$. There the complement is cut out by the $|I|$ coordinates
  $y_i/y_a$ with $i\in I$. The local cohomology of a free module along
  these coordinates uses strictly negative powers of each of them, by
  tensoring the localization complexes of one variable. This subtracts
  at least $|I|$. Exterior powers of the cotangent bundle of projective
  space add at most $|I|$ from the differentials of these coordinates.
  Intersections again invert only coordinates of charge zero.

The localization sequence proves (8). The cases of empty or full $I$
also follow directly from nonnegativity and equal totals. This argument
bounds the homology, even though individual free terms before
cancellation can lie outside the polytope.

For each infeasible margin and each $p$ the reduced complex is
therefore acyclic. Split it into pairs over the field, lift their bases
homogeneously and cancel these pairs over $S$. The complex is
initially infinite, so this needs a finiteness argument. The ordinary
degrees $2(m-p)-n+|r|$ of the generators are bounded below and only finitely
many generators occur in each degree. After the constant part of the
differential is split, every entry of positive degree strictly lowers
the generator degree. Iterated substitutions therefore terminate on
each generator. This leaves exactly the feasible terms and proves the
first part of Theorem 1. There are finitely many of them, since the
total flow is at most $n^2$.

## 5. The second rank condition and the correction

Let $J$ be the ideal of $L$ generated by the entries of $A$. On the
dense stratum where $A$ has rank one and $B$ has rank $n-1$, the
adjugate of $B$ is proportional to $A$, since both have the same image
and kernel. Thus there is a nonzero function $\xi$ in the fraction
field of $L$ such that

$$ \mathrm{adj}(B)=\xi A. $$

By the formula for complementary minors, $\xi$ has weight $v$.
Multiplication by $\xi$ identifies $vJ$ with the ideal of $L$
generated by the minors of size $n-1$ of $B$. By
`bdd_hook_circular.md`, §8, the proof of (12) following (11), this is
the full ideal of $Z_{1,n-2}$ in the conormal variety. In that argument
the highest weight vectors that vanish on the stratum of smaller rank
are divisible by the trailing minor of size $n-1$. Stability of the
ideal of minors and complete reducibility give the equality of ideals.
Setting $A$ equal to zero in $L$ gives exactly $ℂ[B]/(\det B)$, by the
grading in $A$ and because the determinant hypersurface is reduced.
Hence there are exact sequences

```math
0\longrightarrow J\longrightarrow L\longrightarrow S/(A,\det B)\longrightarrow0,\qquad 0\longrightarrow vJ\xrightarrow{\xi}L\longrightarrow R\longrightarrow0. \qquad\text{(10)}
```

Lift the first quotient map to a chain map $F\to Y$ and take its
mapping fibre. This resolves $J$, with terms $F_i\oplus Y_{i+1}$ and a
temporary term $Y_0$ in degree $-1$. The surjection onto that last free
module splits. Lift the second injection from the twisted fibre to $F$,
using zero on the split contractible part. Its mapping cone is exactly
(2), including that part. The lifts can be chosen equivariantly, by
homogeneous splittings. Taking Euler characters gives (3).

For later use let $H_i:=\mathrm{Tor}^S_i(L,ℂ)$ and
$\overline Y_i:=Y_i\otimes_Sℂ$. The long exact sequences of (10) show
that $\mathrm{Tor}^S_i(R,ℂ)$ is a subquotient of

```math
H_i\oplus v H_{i-1}\oplus v\overline Y_i. \qquad\text{(11)}
```

This holds as representations of the product of the two general
linear groups acting on the two index spaces and the independent
scaling by $\beta$. The entries of $A$ transform as $𝖹\otimes𝖷$ and
those of $B$ as the dual twisted by $\beta$, and both $D$ and $v$ are
characters of this group. The argument does not require equivariant
choices of bases for the individual flows.

## 6. Lifting to the three-corner tangent cone

By `bdd_hook_germ.md`, §1, Theorem 1, (1)–(3), and §§2–4, the union
germ for the vertical strip of §2 is a smooth factor times the reduced
closure of

```math
AB=BA=UV\,1_n,\qquad \det A=(-1)^n U(UV)^{n-2},\qquad UV\ne0.
```

Indeed $\lambda/\nu$ has no horizontal adjacencies and $k-n$ vertical
ones, so the two remaining ranks are 1 and $n-2$. The pivot variables
$U$ and $V$ form a regular sequence that cuts out the variety of $R$.
Their weights are $D/\beta^{n-2}$ and $v$.

For three isolated corners this closure is the affine Plücker cone of
$\mathrm{Gr}(3,6)$, by the chart in
[the ambient theorem, §6](ambient_theorem.md#6-three-corners-and-the-plücker-cone).
The 20 Plücker variables are, up to signs, $U$, the nine entries of
$A$, the nine signed entries of $B$, and $V$. Here every variable has
ordinary degree one and the equations of the closure are homogeneous.
The actual tangent cone is therefore this cone times two free
translations, with two further linear equations of weights $q$ and $u$
in the ambient space. In this case $C=P_1=0$ in (5), and

```math
𝒩_1(T)=qt^6 K_{V_{T}}(\mathrm{TC}_{T})=qt^6(1-q)(1-u)K_R. \qquad\text{(12)}
```

**Lifting the resolution.** Let $G$ be the Plücker ring, a quotient of
$S[U,V]$. Reducing a minimal graded free resolution of $G$ modulo $U$
and $V$ gives a resolution of $R$, since the Koszul complex on these
variables is exact in positive degrees on $G$, and the reduction stays
minimal. Thus its free generators and their characters agree with those
of the minimal resolution of $R$ over $S$. Any finite graded resolution
(2) splits into that minimal resolution and pairs joined by units.
Lifting the pairs and the changes of basis gives a resolution of $G$
with the flow terms, which reduces to (2). Equivalently, one can lift
generators successively, since the successive syzygy modules also have
vanishing higher Tor against $S[U,V]/(U,V)$. These operations can be
done in each torus weight.

Extend by the two translation variables and tensor with the Koszul
complex of the two linear equations. This gives the resolution of the
coordinate ring of $\mathrm{TC}_T$ in its original ambient space. The
same operation on the minimal resolution gives a minimal resolution.
The two pivots are regular on the hook germ in all sizes. For $n > 3$,
however, the two sides of the displayed determinant identity have
different ordinary degrees, and this proof makes no claim that the
pivots remain regular on the tangent cone in those sizes.

## 7. Deriving the minimal Betti characters from the flows

Run

```sh
python3 -B checks/check_flow_plucker_resolution.py
```

from the root of the repository. The computation uses integers and
ranks over the rationals. The procedure and the reason why it
determines the answer are as follows.

**Step 1. Compute the Tor of the conormal variety.** There are 328
feasible margins, in 34 orbits under independent permutations of rows
and of columns. For fixed margins, a set $P$ of direct edges determines
$\rho$ and $\sigma$ by subtraction. There are 26,732 feasible forward
points in total. Compute the homology of (7) for one representative of
each orbit and $0\le p\le5$.

For $p\le2$ the invariant contraction resolution of §3 has no higher
Čech terms in cohomology, since every wedge uses fewer than three
differentials of $y$. Thus the whole truncated contraction complex is
used. In exterior degree $j$ a basis consists of the $j$-subsets of the
occupied endpoints. The corresponding homological degree is

$$ |P|+5-2p+j. $$

Reverse the sign of the logarithmic labels of $x$, so that contraction
becomes ordinary alternating deletion. The other differential deletes a
direct edge, with the corresponding inclusion of sets of endpoints. The
sign of the product on contraction is $(-1)^{|P|}$. For $p\ge3$ the
actual $p$-forms have no higher cohomology, by §3, and the kernel of
contraction in degree $p$ is used directly. At nonempty support a basis
consists of the contractions of the first endpoint wedged with $p$
others. After an inclusion of supports, the coefficients in the new
basis are the coefficients of the wedges that omit the new first
endpoint. These descriptions give the matrices in the function
`flow_tor`. The checker verifies that consecutive maps compose to zero
and computes their ranks by exact column elimination.

There is a separate exhaustive check of the bound for $n=3$. If some
row and some column both have total greater than three, toggling their
common edge leaves both endpoints occupied in the intermediate flow.
The edge differential is then the identity up to sign between the two
copies, so the complex is contractible. Otherwise exchange the two sets
of endpoints if necessary, so that every column total is at most three.
After the change of sign, the complexes of supports above are symmetric
in the two sets. The total is then at most nine. Up to independent
permutations of rows and columns, the checker finds zero homology for
all 14 excluded margins with every part at most three and for all 53
with a row total exceeding three.

The resulting numbers of generators inside the bound are

| Terms | Total generators |
| --- | ---: |
| $F$ from the bounded flows | 293,736 |
| Tor of the conormal variety | 2,176 |
| Resolution (2) | 588,496 |
| Upper bound (11) | 5,376 |

**Step 2. Use all six labels.** A character of the matrix problem has
the form $\beta^bZ^rX^c$ with $|r|=|c|$, allowing negative exponents.
Its ordinary degree is $d:=2b+|r|$, where $|r|$ is the signed sum of
the entries. Put $j:=-b$. The six Plücker exponents are

```math
(j+d-c_1,j+d-c_2,j+d-c_3,\ r_1-j,r_2-j,r_3-j). \qquad\text{(13)}
```

Their sum is $3d$. Indeed the first Plücker coordinate has weight
$U=D/\beta$, and replacing one of the first three labels $l$ by the
label $3+i$ multiplies the weight by $Z_iX_l/U$. Conversely, from a
six-tuple $e$ with sum $3d$, set $j:=d-e_4-e_5-e_6$. Then $b=-j$,
$r_i=j+e_{i+3}$ and $c_i=j+d-e_i$. This identifies the lattice
generated by the Plücker weights with the balanced characters of the
matrix problem. In particular the minimal Tor of the Plücker ring is
invariant under every permutation of the six exponents. The two chosen
pivot variables need not themselves be invariant under these
permutations.

In each homological degree take the minimum, over all these
permutations, of the multiplicity in (11), using zero for missing
weights. This gives upper bounds with ranks

$$ (1,35,142,303,735,1092,735,303,142,35,1). $$

Only two characters can now occur in more than one homological degree:
$\beta^2$ in degrees 2 and 3, and $\beta^5$ in degrees 7 and 8.
Moreover, in homological degree 2 and ordinary degree 4 the only
possible weight is $\beta^2$, and in homological degree 8 and ordinary
degree 10 it is $\beta^5$.

**Step 3. Exclude the two ambiguities.** A representation in either of
the last two positions must be a sum of copies of the corresponding
one-dimensional character. Such copies can be tested in (11) **before**
the permutation bounds are applied. If $T_i$ is the character of (11)
in degree $i$, take

```math
[\beta^b Z^0 X^0]\,T_i\prod_{a < l}(1-Z_l/Z_a)(1-X_l/X_a). \qquad\text{(14)}
```

This is the multiplicity of the representation that is trivial on both
index groups, at $\beta^b$. Indeed, multiplying a Schur character by
the Weyl denominator gives its alternating numerator divided by the
leading staircase monomial. A constant term requires the shifted
highest weight to be a permutation of the staircase, which forces
highest weight zero. This also works for Laurent characters, by
twisting with the determinant.

The checker obtains zero for both $(i,b)=(2,2)$ and $(i,b)=(8,5)$. By
(11) both ambiguities are excluded. Every weight can now occur in at
most one homological degree, so the signed Euler coefficient determines
its multiplicity. This is the calculation in the function `predict`.
It gives 1,432 distinct weights and the ranks

$$ (1,35,140,301,735,1080,735,301,140,35,1). $$

There are 936 further adjacent pairs to cancel in (11). The calculation
determines their multiplicities by degree and weight. It does not
compute the polynomial matrices of the two comparison maps of §5.

**Step 4. Independent comparisons.** Gruson, Sam and Weyman,
[*Moduli of Abelian varieties, Vinberg θ-groups, and free resolutions*, arXiv:1203.2575v2, pp. 30–31, displays immediately before Remark 6.11](https://arxiv.org/pdf/1203.2575v2#page=30),
list the minimal resolution in characteristic zero, in Schur modules,
for $\mathrm{Sym}(\bigwedge^3ℂ^6)$. The checker expands their
partitions by successive horizontal strips, taking the complementary
partitions in the six by seven rectangle for the second half. The
resulting characters agree with Step 3 in every weight and homological
degree. The published list is used only for this comparison.

For the union tangent cone, include the two linear equations as in §6.
The minimal ranks in the original ambient space are

$$ (1,37,211,616,1477,2851,3630,2851,1477,616,211,37,1). $$

Finally specialize $\beta=qu$ and $M_{ij}=qw_i/w_j$, with three
independent cell weights $w_i$. The alternating character of these
14,016 generators, multiplied by $qt^6$, agrees in all 865 terms with
the separate [direct enumeration](../../../checks/check_flow_tangent_cone.py)
of (12).

## 8. Scope of the construction

The proof gives a resolution indexed by flows **decorated** with
exterior labels and a choice of summand. Already in the three-corner
example, the number of undecorated points, the ranks before and after
cancellation, and the number of nonzero Euler coefficients all differ.
No basis of the coordinate ring and no toric degeneration is claimed.
For several intermediate vertices the missing steps include an analogue
of the critical equations of §3 that produces the block weights, and a
proof of the analogue of (8) for its homology. The change of frame in
the general ambient theorem must also be incorporated for horizontal
overlaps. The constructions of §§3–7 are written proofs and exact
computations. Section 9 records the Lean statement and the implications
proved without assuming a construction.

## 9. The flow resolution conjecture

Take nonempty inputs with positive ordinary Littlewood–Richardson
coefficient. In [`MacdonaldFlowCone`](../../../StanleyConj/MacdonaldFlowCone.lean)
the predicate
[`MacdonaldFlow.SchurSupported`](../../../StanleyConj/MacdonaldFlowCone.lean)
is this positivity alone.
[`MacdonaldFlow.Cone.FlowResolutionConjecture`](../../../StanleyConj/MacdonaldFlowCone.lean)
adds the two conditions that the inputs are nonempty. Schur support
already implies that the sizes match.

**Which cone and which ambient space.** Let $W$ be the skew module of
the [ambient theorem, §§2–4](ambient_theorem.md). In this paragraph use
the notation of that note, so $D$ is the character of the space of
endomorphisms of $W$ over $ℂ$, $M$ is the mixed hook character and
$D_s$ is the character of the direct slots. Equation (10) and the trace
identity in §3 of that note give an equality of actual characters,

$$ 𝒱_s+M+qD=V_{T}+D_s+\beta D. $$

A [`MacdonaldFlow.Cone.Presentation`](../../../StanleyConj/MacdonaldFlowCone.lean)
prescribes this character and the dimension of $𝒱_s$. It requires an
isomorphism between its homogeneous quotient ring and the quotient of
the chart ring by the lowest forms of the ideal of the union
correspondence. The maps in both directions preserve the two torus
weights and the ordinary degree. In particular the presentation keeps
the scheme structure.

**Which terms are grouped.** A fibre $b$ fixes the entire set $P$ of
occupied direct slots, with their levels, and the two total margins
$r$ and $c$. All intermediate routings with these data belong to the
fibre. Denote its physical sum by

$$ N_b:=\sum_{F\in b}W_\mu(F)Z^rX^c. $$

The conjecture asks for a finite equivariant free resolution of this
cone ring over the ambient polynomial ring, with each free generator
$g$ assigned to a feasible fibre $b(g)$. Write $i_g$ for the
homological degree of $g$, and $a_g$ and $d_g$ for its two torus
exponents. At the physical nodes each fibre must satisfy

```math
N_b=q^{a(\mu)}t^{k(k+1)/2}\sum_{g:\,b(g)=b}(-1)^{i_g}q^{a_g}u^{d_g}.
```

The proposed condition
[`MacdonaldFlow.Cone.ExteriorLabels`](../../../StanleyConj/MacdonaldFlowCone.lean)
also compares the lists of generators **before** the alternating
character is taken. Subtract the contributions of the direct slots from
the margins. For each resulting pair of margins of the flow through the
intermediate vertex, one multiset of homological degrees and refined
weights must work for all feasible sets of direct slots. Each occupied
direct slot adds one to the homological degree, its physical weight to
the torus character (in additive notation), and one to the ordinary
grading. This is how the exterior generators of §3 behave. For one
intermediate vertex,
[`MacdonaldFlow.fibre_injective_one`](../../../StanleyConj/MacdonaldFlowCone.lean)
proves that the direct slots and the margins determine every forward
coordinate.

**Why the grouping is necessary.** Use the supported square
$T=((2,2),(2);(2,2,2))$ of the
[ambient theorem, §7](ambient_theorem.md#7-a-two-by-two-square-on-a-wall).
Take no direct edges, and send one unit from a source to the sink of
the same column. There are four routings. Write $z=t/q$. Multiply each
physical summand by $1+z$ before setting $q=2$ and $t=-2$.

| Routing | Value after multiplication |
| --- | ---: |
| First vertex only | −1260 |
| Second vertex only | −1260 |
| Both vertices with the edge of type A | 2520 |
| Both vertices with the edge of type B | 0 |

For instance, in the second row only the words $e_1^2$ and $e_2$
contribute. With the coefficients $A$ and $B$ of `bdd_kernel_flows.md`,
§5, (13), the summand of that routing before multiplication is

$$ qt(q-1)\left(A\beta^2(1+z)(1-z)+B\beta\frac{(1-z)(2+z)}{2(1+z)}\right). $$

Here $qt$ is the common node product of a column of height two. At the
specified point $B=-315$ and $\beta=-1$, which gives the second row.
Any Laurent polynomial multiplied by $1+z$ vanishes at this point, so a
finite list of generators for each individual routing with its original
rational weight is impossible. The four values sum to zero.

The [checker](../../../checks/check_flow_tangent_cone.py), run as

```sh
python3 -B checks/check_flow_tangent_cone.py --size 13
```

checks these values and exact division by $2(1-z)^2(1+z)$ over the
integers for each of the 85 pairs of margins of the flow through the
intermediate vertices. Restoring a set of direct slots and the node
monomial multiplies by a signed monomial, so this checks all 4,624
fibres of the 194,878 points. The
[stabilization note](stabilization.md) uses this integrality to
construct the required exterior labels for the square. It proves the
general statement from the written ambient and kernel formulas and the
existence of graded free resolutions. Its construction allows
identity pairs.

**Lean implications.** In
[`MacdonaldFlowResolution`](../../../StanleyConj/MacdonaldFlowResolution.lean)
the definition
[`MacdonaldFlow.FreeTerms.Resolution`](../../../StanleyConj/MacdonaldFlowResolution.lean)
requires exactness in every refined weight. A single
polynomial-linear map must induce the differential on all graded
pieces of a given homological degree, and the same holds for the
augmentation.
[`MacdonaldFlow.FreeTerms.Resolution.kPoly_eq_sum`](../../../StanleyConj/MacdonaldFlowResolution.lean)
proves the formula for the K-polynomial as a signed sum of shifts, by
rank-nullity, cancellation of successive images and the formula for
the zero ideal.
[`MacdonaldFlow.FreeTerms.Resolution.kEval_eq_sum`](../../../StanleyConj/MacdonaldFlowResolution.lean)
specializes the result to the plane characters.

[`MacdonaldFlow.Cone.RealizesWeights.integral_fibre`](../../../StanleyConj/MacdonaldFlowCone.lean)
constructs an integral Laurent polynomial for every fibre from the
assumed fibre identities.
[`MacdonaldFlow.Cone.ambientSpaceTheorem_of_flowResolutionConjecture`](../../../StanleyConj/MacdonaldFlowCone.lean)
proves the implication to
[`MacdonaldFlow.Cone.AmbientSpaceTheorem`](../../../StanleyConj/MacdonaldFlowCone.lean).
It needs only exactness and the fibre identities. The condition on
exterior labels is a further requirement on the proposed construction.

The converse, under two additional hypotheses, is
[`MacdonaldFlow.Cone.flowResolutionConjecture_iff_ambientSpaceTheorem`](../../../StanleyConj/MacdonaldFlowDiagramCriterion.lean).
The [ambient theorem](lean_formalization.md#scope-and-proof-dependencies)
is proved, as
[`MacdonaldFlow.Cone.ambientSpaceTheorem_holds`](../../../StanleyConj/MacdonaldFlowAmbient.lean),
for nonempty inputs on Schur support. This gives the total alternating
character. To obtain the labels of the generators and the differentials
by [stabilization](stabilization.md#5-geometric-inputs-and-lean-status),
the Lean proof still requires two explicit hypotheses.
[`MacdonaldFlow.Cone.GradedResolutionTheorem`](../../../StanleyConj/MacdonaldFlowDiagramCriterion.lean)
asserts that homogeneous quotients of polynomial rings in finitely many
variables of degree one have finite graded free resolutions. This is
Hilbert's syzygy theorem, which is not formalized here.
[`MacdonaldFlow.Cone.FreeDiagramFormula`](../../../StanleyConj/MacdonaldFlowDiagramCriterion.lean)
asserts that, for the first-column input, one family of integral
coefficients expresses the routing sums at all reachable margins of the
flow through the intermediate vertices, before the physical
specialization. It compares `bdd_kernel_flows.md`, §1, Theorem 1, with
`bdd_lattice_diagrams.md`, §1, Theorem 1. Both are written results.
Their comparison has a written argument in
[stabilization, §4](stabilization.md#4-integral-fibres-from-the-free-diagram-formula) and is not proved in Lean. Given the ambient theorem, these two
hypotheses imply the conjecture by
[`MacdonaldFlow.Cone.flowResolutionConjecture_of_freeDiagrams`](../../../StanleyConj/MacdonaldFlowDiagramCriterion.lean).
