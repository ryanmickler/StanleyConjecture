# The correction in Geometric KTT and the equivariant Macdonald coefficient

**Written proof, 27 December 2026.** Lean proves the factorization in
Section 1. In Geometric KTT the vertical
scaling of the parent cone differs from that of the product by a
correction. The correction can be chosen separately on the two factors. We give a finite
procedure to compute it from the first derivatives along the
collision and the quadratic equations of the two smaller cones.
In many cases ranks of matrices of first derivatives suffice for
the multiplicities. Section 7 gives two worked examples.

We use [Hamiltonian separation](horn_separation.md), especially
Sections 1–2. The source of GKTT is R. Mickler's
Statement 1.2 in the KTT tangent cones note of 8 December 2026,
identified there. This note also treats the linear equations of the
cones in the ambient tangent spaces, which the coefficient requires.
[Lean proves (1)](geometric_ktt.md#the-stronger-ambient-comparison) and
[(2) with independent joint character lattices](geometric_ktt.md#the-coefficient).
The character identity also holds for every supplied
compatible refinement. Constructing maximal tori is outside the Lean
statement. The existence proof separates the two children by an
auxiliary vertical grading. It does not require the algorithm in
Section 5, whose identification of a particular representative
remains a written argument.

## 1. Factorization

Work over the complex numbers. Let $T=(\mu,\nu;\lambda)$ have
positive ordinary Littlewood–Richardson coefficient. Let A and B
be the selected and complementary triples of a tight essential
Horn inequality. More generally the argument needs only a supported
row splitting with $e(T)=e(A)+e(B)$, where e denotes the Zariski
tangent dimension of the union. This holds by the separation
theorem at a tight **positive** Horn index with $c_T=c_A c_B$.
For an empty factor use the identity and the trivial correction.

For each triple U use the ambient Hilbert tangent product $V_U$
and the scheme tangent cone $C_U$ in it. Let $\rho_U(q,v)$ denote
horizontal scaling by q and vertical scaling by v. Use polynomial
coordinate weights under substitution, as in
[the equivariant coefficient, Sections 1 and 5](../geometric_symmetries/equivariant_macdonald.md#1-the-class-and-the-signed-monomial).
In particular $v=t^{-1}$ in the Macdonald coefficient. We call
$\rho_U$ the physical action and its torus the physical torus, to
distinguish it from the larger tori below.

**Theorem.** There are commuting corrections on the factors,
one-parameter subgroups $\gamma_A,\gamma_B$ of the respective
linear cone stabilizers centralizing the two plane scalings.
There is a linear identification of ambient spaces taking $C_T$
to the scheme product $C_A\times C_B$ and taking the physical
action to

```math
 \rho_T(q,v)\ \longmapsto\ \big(
 \rho_A(q,v)\gamma_A(v),\ \rho_B(q,v)\gamma_B(v)\big).
 \qquad\text{(1)}
```

Choose maximal tori on the two factors containing the indicated
actions and transport their product to T. Write $\zeta_A,\zeta_B$
for independent additional elements of these tori and $\zeta$ for
their transport. We use relative notation in this note,

```math
 G_U(q,t;\zeta_U):=
 (-1)^{|\delta|}q^{n(\alpha')+n(\beta')}
 t^{|\delta|+n(\delta)}
 K_{V_U}\big(C_U;\rho_U(q,t^{-1})\zeta_U\big),
 \qquad U=(\alpha,\beta;\delta).
```

Here $n(\delta):=\sum_i(i-1)\delta_i$ in one-based row numbering.
The K-polynomial is the alternating character of the Tor groups
at the origin. At $\zeta_U=1$ this is the ordinary Macdonald
coefficient by Claim K. The parameters in the signed monomial
stay fixed when the torus is evaluated.

Write $a_j,b_j$ for the heights in column j of the two output
diagrams. Then

```math
  G_T(q,t;\zeta)=t^\Delta\,
 G_A\big(q,t;\gamma_A(t^{-1})\zeta_A\big)
 G_B\big(q,t;\gamma_B(t^{-1})\zeta_B\big),\qquad
 \Delta:=\sum_j a_j b_j .
 \qquad\text{(2)}
```

In particular the ordinary coefficient on the left uses the two
**shifted equivariant coefficients** on the right. A direction of
horizontal and vertical degrees $(i,j)$ and correction weight r
contributes the character $q^i t^{-j-r}$ before the extra variables.
For the physical coefficient there is no need to choose a basis
of a maximal torus. Independent scalar multiplication of all
coordinates on the parent restricts to the same scalar on both
children. This last observation concerns ordinary dilation of
the tangent cone, and Lean proves
[the refined equivariant product](geometric_ktt.md#the-theorem). A construction that first cuts a germ by extra
equations, such as the saturated hook coefficient, requires its
own compatibility argument.

## 2. The symplectic quotient of the tangent space

Write $S_U$ for the union tangent space inside $V_U$, equipped
with the restriction of the signed Hilbert symplectic form of
[the separation proof, Section 2](horn_separation.md#2-a-criterion-for-a-prescribed-row-splitting).
Define

```math
 R_U:=S_U^\perp,\qquad W_U:=S_U/R_U,\qquad
 L_U:=V_U/S_U .
```

The initial ideal is closed under brackets of two of its elements
for the constant symplectic form. Indeed the lowest possible
degree part of a bracket is the bracket of the two lowest forms,
possibly zero. The linear equations of the cone span the annihilator
of $S_U$. Their Hamiltonian vector fields are constant translations
by $R_U$ preserving the cone ideal. To see this, exponentiate the
constant derivatives on each polynomial. In particular
$R_U\subseteq S_U$, and $W_U$ is symplectic. The cone in $S_U$
is the inverse image of a cone $D_U$ in $W_U$. In coordinates along
$R_U$, taking derivatives and restricting to a complement recovers
every coefficient of every equation. This argument works for the
scheme ideal. We do not require the translations by $R_U$ to be
all the translations preserving the cone.

For the physical torus the spaces $L_U$ and $R_U$ pair perfectly
with multiplier qv. With equivariant choices of complements the
ambient presentation is therefore

```math
 C_U=R_U\times D_U\times\{0\}
 \quad\text{in}\quad R_U\oplus W_U\oplus L_U .
 \qquad\text{(3)}
```

The directions in R are free. The directions in L are set to zero
and each contributes one Euler factor. In particular
$\dim W_U=2e(U)-4|\delta|$.

## 3. The collision filtration

Identify the separated tangent at $P_1$ with $S=S_A\oplus S_B$
by translating the first factor back to zero. Use the analogous
identifications for V, R and W. Let Y denote **centred** vertical
scaling on the two factors. For nonzero s let $M_s$ be the
differential of global vertical scaling by s from $P_1$ to $P_s$.
The points and path are those of (2) of the separation proof.
Measure the order of a vector in the smooth ambient chart in a
regular local frame at zero. A regular invertible change of frame
does not affect that order. Define the descending filtration

```math
 F^k S:=\{w\in S:\mathrm{ord}_{s=0}(M_s w)\ge k\},\qquad
 F^k W:=\mathrm{image}(F^k S\to W).
 \qquad\text{(4)}
```

Negative orders are allowed. The following computation of F
uses the two child tangent spaces. It does not use a chosen flow.

**Matrix for (4).** Work in one of the three diagrams at a time
and number columns from zero. In column j let a and b count
the two sets of rows reaching that column of this diagram. Take
the relation

$$ g_j=x^j(y-1)^a y^b. $$

Include the first empty column. In the translated factor use the
local variable $z=y-1$. For the ideal variations in the two
factors let $u_j,w_j$ denote their remainder variations of
$x^j z^a$ and $x^j y^b$, respectively. The remainder variation
of $g_j$ is the unique polynomial in the parent cell basis with
these two residues,

```math
 (1+z)^b u_j\quad\text{at }1,\qquad
 (y-1)^a w_j\quad\text{at }0.
 \qquad\text{(5)}
```

Indeed an ideal variation is a module map from the ideal to
the quotient. In each target column i the Chinese remainder
calculation uses the two heights **of column i**. Terms below
the leading term of $g_j$ lie in the parent cell basis, so their
remainder variations are zero. Thus the entries of (5) at
$x^i y^l$ scale under $M_s$ by

$$ s^{a+b-l},\qquad\text{with horizontal degree }j-i. $$

These chart coefficients detect the order. The relations generate
the ideal, and at the monomial point their variations determine
an ideal variation injectively. Thus the differential into the
list of coefficients has a left inverse regular near zero.
Keep the common kernel of all rows with $a+b-l < k$ and project
to W. Equivalently contract with the signed trace form on S to
quotient by its radical. This computes (4) by linear algebra.

**Why the filtration is split by a cone action.** We may take
the separating Hamiltonian H of Section 2 of the separation proof
to have bidegree $(1,0)$. For vertical degree zero average over
the vertical unit circle. The path transforms by $P_s\mapsto P_{zs}$
and the form has vertical weight one. Consequently the differential
of every pullback of H in this average at $P_s$ is still
$\iota_{\dot P_s}\omega$. The ideal is invariant, and averaging
is holomorphic on a small invariant neighbourhood. The horizontal
weight stays one. For the resulting local flow $\Phi_s$,

$$ Y^{\mathrm{global}}_z\Phi_s=\Phi_{zs}Y^{\mathrm{global}}_z. $$

This identity is local, wherever the trajectories involved are
defined, by uniqueness of the differential equation. Work first
at a sufficiently small nonzero $\epsilon$. Transport parent
vertical scaling by $\Phi_\epsilon$ to the tangent at $P_\epsilon$,
then by global scaling by $1/\epsilon$ to $P_1$. Denote the
resulting cocharacter by D. For an original tangent vector v of
vertical weight k the corresponding transported vector w satisfies

```math
 M_s w=(s/\epsilon)^k\,d\Phi_s(v).
```

This follows by scaling the short trajectory from zero to
$\epsilon$ to the one from zero to s. Equivalently one can use
the identity near $\epsilon$ and analytic continuation in s.
The derivative of the flow is a regular invertible frame near
zero, so $F^k S$ is exactly the sum of D weight spaces of weight
at least k. The same is true after quotienting by R because
the flow is symplectic and the plane actions are conformally
symplectic. Horizontal scaling is unchanged.

## 4. Why the correction separates into two factors

Use infinitesimal generators d and e of D and Y on W, normalized
so that a character $z^k$ has generator k. At $P_\epsilon$ the
transport of the global vertical Euler field is the global field
minus $\epsilon X_H$. This follows by differentiating

```math
 \Phi_\epsilon Y^{\mathrm{global}}_z\Phi_{-\epsilon}
   =\Phi_{\epsilon(1-z)}Y^{\mathrm{global}}_z .
```

In the disjoint product chart the global Euler field differs from
the centred one by $\epsilon$ times the common y translation of
the first factor. That translation has a Hamiltonian in the union
ideal, the signed x trace difference with the sign fixed by
$\iota_{X_H}\omega=dH$. The difference of the two Euler fields
after transport is therefore Hamiltonian with a function in the
ideal whose differential vanishes at the separated point. Global
rescaling to $P_1$ preserves this assertion, up to a constant
multiplier of the function.

Its linearization is Hamiltonian for the quadratic Taylor term.
Restrict this quadric to S. It belongs to the ideal of the product
cone in its span. Neither factor has a linear equation in its span.
Consequently every quadratic equation there is a sum of two pure
quadrics, with no mixed term. By (3) they descend to W. Hence

```math
 d=e+\big(X_{Q_A}\oplus X_{Q_B}\big),\qquad
 Q_i\in I(D_i)_2,\qquad \deg_x Q_i=1 .
 \qquad\text{(6)}
```

The horizontal degree follows from commutation with horizontal
scaling and the weight of the symplectic form. In particular D on W preserves the two summands
and all the subspaces $F^k W$ split across the factors.
This conclusion need not hold for the unquotiented space S.

## 5. Computing a commuting representative

The next steps apply to each factor separately. Write W, F, e and
Y for the corresponding objects there, D for the transported
action and I for the ideal of the cone in W.

**Linear step.** With the constant symplectic form on W, solve
for a quadratic polynomial Q and a matrix d,

```math
 Q\in I_2,\qquad \deg_x Q=1,\qquad
 d=e+X_Q,\qquad (d-k)F^k\subseteq F^{k+1}.
 \qquad\text{(7)}
```

Here $X_Q$ denotes the matrix of the Hamiltonian vector field.
These are linear equations. At a jump k impose the displayed
inclusion. Between jumps also require preservation of F, which
already follows from the inclusions at the jumps.
Equation (6) gives consistency. To obtain $I_2$ one can take the
equations of the child union through order two. Take all linear
combinations of generators with zero linear term and restrict
their quadratic terms to the tangent space. They descend to W.
Indeed multiples of the linear terms vanish on the tangent space,
so no higher jets are needed. If equations are unavailable, a
finite presentation is obtained by elimination from the dense
distinct-point graph in the monomial chart. Introduce coordinates
of ordered distinct points, evaluate each standard monomial
basis there and invert the three evaluation determinants.
The chart remainders are given by the three interpolation systems.
The kernel of this parametrization defines the reduced union by
density. This general procedure can be expensive.

Every solution integrates to a cocharacter preserving the whole
scheme cone. In a basis adapted to F the diagonal blocks of d
are distinct integer scalars, with only strictly filtration-raising
off-diagonal blocks. Thus d is semisimple. Equivalently the product
of $d-k$ over the distinct jumps kills W by (7). For the ideal
assertion, the constant Poisson bracket on W preserves I when
both inputs lie in I. Indeed extend equations from W independently
of R and L using a symplectic complement to R in S. The extended
equations vanish on the original cone and the bracket restricts
to the bracket on W. Thus $X_Q$ preserves I, as does e. The
induced action of d preserves each homogeneous part of I and
splits it into eigenspaces. This proves the assertion even when
I has higher generators or the cone is nonreduced.

Write $D(z)=z^d$ for the cocharacter obtained from a solution.
Any two solutions give conjugate actions. If $D'$ is a second
one, the limit of $D'(z)D(z)^{-1}$ as z tends to zero is an
invertible triangular matrix with identity diagonal blocks.
In fact on a D eigenvector of weight k, it retains its weight k
component for the second splitting because the vector lies in
$F^k$. This limit intertwines D and $D'$, preserves the cone and
commutes with horizontal scaling. Thus the choice of solution
does not change the graded cone up to isomorphism.

**Commuting step.** Replace D by a conjugate $\widehat D$
commuting with Y, inside the group generated by D and Y. Then

```math
 \gamma(z):=\widehat D(z)Y(z)^{-1}. \qquad\text{(8)}
```

The following are three ways to perform this step.

1. **If Y preserves F**, solve (7) with the additional linear
   equations $[d,e]=0$. Averaging the original solution over
   the unit circle of Y proves consistency. Indeed the Y action
   is conformally symplectic and preserves the space of Hamiltonian
   matrices in (7). On each physical weight space of bidegree
   $(i,j)$, take the dimension drop from $F^k$ to $F^{k+1}$
   in that space. This is the multiplicity of correction weight
   $k-j$. Computing the multiplicities needs only (4).
2. **If d preserves the increasing Y filtration**, keep just its
   Y block diagonal. A sufficient condition is that all quadrics
   in (7) have vertical degrees at least one, allowing sums of
   such degrees. In fact a term of vertical degree b maps a vector
   of weight j to one of weight $j+1-b$. Conjugating by $Y(z)$
   and letting z tend to infinity gives the block diagonal.
   It is conjugate to d inside the cone stabilizer. To see this,
   let $P_k$ be the spectral projectors of d and $\bar P_k$
   their block diagonals. The block diagonal of each $P_k$
   is the corresponding projector for the new action. Both
   cocharacters belong to the closed group generated by D and Y.
   For conjugacy one can use the elementary argument below.
   The multiplicity rule then uses the induced filtration on the
   weight j quotient of the increasing Y filtration. In taking
   this quotient, first intersect with weights at most j, then
   project to weight j. This order is necessary when F mixes
   vertical weights.
3. **In general** the following bounded polynomial problem gives
   a commuting representative with no triangularity hypothesis.
   Put $m=\dim W$. Form words
   $P=\prod_{i=1}^{m^2}D(z_i)Y(w_i)$ and an independent word
   $P'$ of the same form. Solve
   $[g d g^{-1},e]=0$ with $g=P(P')^{-1}$ and all parameters
   nonzero. These are Laurent polynomial equations, as
   $D(z)=\sum_k z^k P_k$. Use $\widehat D=gDg^{-1}$.
   This last method is a finite construction, with no claim
   of efficient complexity.

Here are details of the group arguments in the last two steps.
For step 2 we use the following elementary conjugacy fact.
In a closed matrix group let a cocharacter D preserve an
increasing integral weight filtration for Y. Let B be its block
diagonal. Then D and B are conjugate inside the group. Indeed
$D(z)B(z)^{-1}$ is in the strictly triangular unipotent group
with identity diagonal blocks that also belongs to the given
closed group. Denote this intersection by U. Both actions
normalize U. Filter U by the number of steps by which the
off-diagonal terms lower the filtration. On each successive
quotient the difference is an additive cocycle for conjugation
by B. It is a coboundary by averaging over the unit circle.
More explicitly if $f(zw)=f(z)+B(z)\cdot f(w)$, its mean a
satisfies $f(z)=a-B(z)\cdot a$ on that circle, hence on the
whole torus by algebraicity. The mean lifts to U at that step.
Indeed the image in the additive matrix block is a vector space,
since each element u gives all powers $\exp(t\log u)$ by polynomial
continuation from integral powers. Conjugating by the inverse of
a lift removes that block. Induction gives the asserted conjugacy.

For step 3 take the Zariski closures of the sets of words of
successive lengths starting from the identity. They are nested
irreducible varieties. Once a dimension repeats, right multiplication
by either torus preserves that closure, so it is the closed group
they generate. Dimension is at most $m^2$, so the prescribed word
length suffices. The image of the word map contains a dense open
subset there by [Chevalley's theorem, Stacks 054K](https://stacks.math.columbia.edu/tag/054K).
Two translates of that open set intersect, so every element has
the form $P(P')^{-1}$. In this connected group the two tori lie
in conjugate maximal tori by Milne, [*Algebraic Groups*, 2022
online edition, Theorem 17.10, PDF p. 366](https://www.jmilne.org/math/Books/iAG2022.pdf#page=366).
This proves solvability. All these matrices commute with horizontal
scaling. The conjugacy argument needs no reductivity assumption.

The result is a representative, with the choices of ordering and
conjugation specified by the computation. GKTT does not specify a
unique matching between the transported vertical weights and the
ordinary vertical weights. The spectrum alone does not identify
a grading on a given presentation of a cone. One can use (7)–(8)
for the action itself, or use a separately verified presentation
with the desired physical specialization.

## 6. Linear equations and the full torus

On W this proves (1). On L use the lists of weights of the
ambient Hilbert tangent spaces with the union tangent weights
removed, including multiplicities. Within each horizontal degree
order the parent and combined child lists by increasing vertical
degree, breaking ties by A before B and then by any fixed basis
order. The lengths agree because the flow is horizontally
equivariant on the ambient spaces and on the union tangents.
For a matched parent degree k and child degree j put

$$ \gamma(z)=z^{k-j} $$

on that child coordinate. The paired free direction in R gets
the opposite correction. This works since both physical
symplectic forms have the same multiplier qv. Equation (3)
then gives (1) on the full ambient spaces. This matching on
linear normals is a choice. The signed monomial in (2) does
not depend on it.

**Maximal tori.** The two full ambient stabilizers act separately
on the product. Their chosen product torus is maximal. Here is
one proof which also identifies what happens to the intrinsic
geometric symmetry groups. Replace each scheme cone by its
quotient, inside its span, by its full translation space Z. The
resulting cone spans its space and has zero translation space. On a product of two such
quotients every infinitesimal linear symmetry is block diagonal.
Indeed apply the corresponding derivation to an equation f of
the first factor. The part of degree one in the second variables
says that the derivatives of f along the columns of the off-diagonal
block lie in the first ideal, since the second ideal has no
linear forms. Each such column is a translation by exponentiation,
hence zero. Interchanging the factors proves the other assertion.
Over the complex numbers the identity component is therefore the
product of the two intrinsic identity components, as can also be
seen by exponentiating near the identity.

For the full ambient stabilizer, restriction to the successive
quotients of $0\subseteq Z\subseteq S\subseteq V$ gives the
general linear groups on Z and L and the intrinsic stabilizer
on $S/Z$. Independent block diagonal actions lift by (3) with
Z in place of R. The kernel is unipotent and has no nontrivial
torus. Translation spaces add under products, so the maximal
ranks add. This proves maximality. It permits additional discrete
symmetries such as exchanges of isomorphic factors.

**Proof of (2).** Over the ground field the tensor product of
two equivariant free resolutions is a free resolution of the
product. Equivalently the two Koszul complexes at the origins
tensor together. Thus before taking alternating sums the Tor
representation in degree k is the direct sum of the tensor
products in bidegrees adding to k, on restriction to the
two factor groups. The K-polynomials multiply. In the
normalizing monomial the signs multiply and the q exponents
add because they sum arm lengths in each input. For the output
the t exponent differs by

```math
 n(\lambda)-n(\lambda_A)-n(\lambda_B)
 =\sum_j\left(\binom{a_j+b_j}{2}
              -\binom{a_j}{2}-\binom{b_j}{2}\right)=\Delta .
```

This proves (2) as a character identity. It uses the geometric
definition of the coefficient. Passing to the usual Macdonald
coefficient uses [Claim K and physical specialization](../geometric_symmetries/equivariant_macdonald.md#5-physical-specialization).

If the two child coefficients are defined with extra symmetries
acting trivially on L, keep their ordinary normal factors and
apply (8) on W only. At the physical point in the normal variables
one must then multiply the right side of (2) by

```math
 \frac{E_T}{E_A E_B},\qquad
 E_U:=\prod_{(i,j)\ {\rm on}\ L_U}(1-q^i t^{-j}).
 \qquad\text{(9)}
```

This is the same formula after replacing the two child Euler
products by the parent one. Formula (2) with all normal parameters
avoids division.

## 7. Exact calculations

A Sage script computed the examples below from the tangent bases of the two children, found as in
[the tangent dimension calculation](horn_separation.md#8-exact-checks). Like the scripts
described there, it is not in this repository. It implements (4)–(5), the rank rules of Section 5 and the
matching on L. It uses the signed trace form to take the quotient
in (4). A column of the resulting pairing matrix indexed by
$(i,j)$ detects a vector of degree $(1-i,1-j)$.

### The six upward and six downward shifts

Use the KTT tangent cones note, Theorem 2.3, Corollary 2.4 and
Example 2.5, pp. 3–4. Here

```math
 \begin{aligned}
 T&=((2,1,1),(2,1,1);(3,2,2,1)),
\\ A&=((1),(1);(2)),\qquad B=((2,1),(2,1);(3,2,1)).
 \end{aligned}
```

On $W_B$ the calculation gives the following multiplicities.
$W_A$ is zero.

| Horizontal degree | Centred vertical degree | Shift −1 | Shift 0 | Shift +1 |
|---:|---:|---:|---:|---:|
| −2 | 3 | 0 | 0 | 1 |
| −1 | 2 | 0 | 0 | 4 |
| 0 | 1 | 0 | 4 | 1 |
| 1 | 0 | 1 | 4 | 0 |
| 2 | −1 | 4 | 0 | 0 |
| 3 | −2 | 1 | 0 | 0 |

In particular the degree $(0,1)$ has five directions and just
one of them moves. The ranks agree in every joint degree with
the explicit representative of Corollary 2.4. In the matrix
coordinates of that note it acts on $a_{ij}$ with exponent
$\theta^c_j-\theta^r_i$ for

$$ \theta^r=(0,1,1),\qquad \theta^c=(0,0,1). $$

The paired coordinates $b_{ji}$ have opposite shifts, and the
two pivots $a_p,b_p$ have shifts $-1,+1$, respectively.
The [linear equation matching](#6-linear-equations-and-the-full-torus)
gives this list. The rows include multiplicities.

| Factor | Horizontal degree | Centred vertical degree | Shift |
|---|---:|---:|---:|
| A | 0 | 1 | 0 |
| A | 0 | 1 | 1 |
| A | 1 | 0 | 0 |
| A | 2 | 0 | −1 |
| B | 0 | 1 | 1 |
| B | 1 | 0 | 0 |

The two output columns of A meet heights three and two in B.
Thus $\Delta=5$. With $v=t^{-1}$ the linear factors of the
shifted children multiply to

$$ (1-v)(1-v^2)^2(1-q)^2(1-q^2 t). $$

The script checked (2) at the physical point as an equality in
$ℚ(q,t)$. It computed the parent in the power-sum basis
from Sage's Macdonald J functions with the Macdonald scalar product.
On the right it used the matrix representative above for
the twenty Plücker coordinates, the six indicated linear factors
and the monomial ratio $t^5$. It evaluated the Grassmannian
K-polynomial by the chain recursion of
[the Plücker check](../../checks/check_flow_tangent_cone.py),
function `grassmann`. Matching the twenty multiplicities alone
would not have checked this K-polynomial identity.

### Two singular children

There is an essential split with both child coefficients equal to
two. Take

```math
 \begin{aligned}
 A&=((2,1),(4,3,2);(5,4,3)),
\\ B&=((5,4),(2,1);(6,5,1)),
\\ T&=((5,4,2,1),(4,3,2,2,1);(6,5,5,4,3,1)).
 \end{aligned}
```

The one-based index sets are $`I=K=\{3,4,5\}`$ and $`J=\{1,2,3\}`$.
Thus the index coefficient is one. The equality is $12=3+9$.
The parent has ordinary multiplicity four and $\Delta=27$.

Both children have the Plücker cone of $\mathrm{Gr}(3,6)$ after
removing the vertex by the strip theorem. The first rank rule
gives zero correction on all twenty directions of $W_A$. On
$W_B$ it gives four corrections by three, four by minus three
and twelve zeros. In every joint degree this agrees with taking
the shifts of the three occupied columns to be $(0,0,3)$
in the row and column lists of B. Explicitly the degree change
of $a_{ij}$ is the j-th entry minus the i-th, with opposite
changes for $b_{ji}$ and zero for the pivots. This compares the
joint multiplicities. The test uses only the two size-twelve
tangent calculations and (5). It does not construct equations
for the size-twenty-four parent.

### Range of the checks and limits

At the rank of the output, each of the 242 tight essential splittings of the 73 ordered
triples of ordinary multiplicity above one through size nine passed the first rank rule.
There were 162 distinct ordered factor pairs. The checks compare the whole tangent character
before reduction, the reduced character after the shifts, the opposite shifts on symplectic
pairs and the horizontal multiplicities of the linear equations. The unrestricted polynomial
conjugation algorithm of Section 5 is a written construction, and the rank checks do not
implement it. The general result gives a procedure for $\gamma$ up to choices, without a
uniform box-by-box rule.
