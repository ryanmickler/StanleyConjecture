# Geometric symmetry groups of vertical strips in at least four columns

**Theorem.** Work over ℂ. Let $T=(\mu,\nu;\lambda)$, where
$\nu=(2,1^{s-2})$ and λ/μ is a vertical strip of s boxes in n distinct
columns. Let C be the Littlewood–Richardson coefficient of T. Then
C = n − 1. Suppose $C\ge 3$ and write
$P(n,n):=(GL_n\times GL_n)/\Delta 𝔾_m$, with one common scalar
subgroup. The geometric symmetry group of T is

$$ G_n\simeq 𝔾_a^{d_n}\rtimes\left((P(n,n)\times 𝔾_m^2)\rtimes C_2\right),\qquad d_n:=2n^2+\binom{n}{2}^2. $$

The identity component has unipotent radical the displayed vector
group. Transposition represents the second component. The dimension,
rank and geometric Weyl group are

$$ \dim G_n=4n^2+1+\binom{n}{2}^2,\qquad \mathrm{rank}G_n=2n+1,\qquad W_n\simeq(S_n\times S_n)\rtimes C_2. $$

There are no restrictions on column heights or gaps beyond the strip
hypothesis. The group is taken on the quotient by the vertex. An
identification of the groups for two strips need not identify the
plane torus actions.

**Scope and sources.** The passage from the triple to the matrix cone
uses Theorem 2.3(i)–(iii), pp. 3–4, of the working note *The factorization
of King, Tollu and Toumazet and the tangent cones of the union
correspondence* (8 December 2026). It gives membership in the union
correspondence and identifies the tangent cone modulo its vertex with
that of $Y_n$ at zero modulo its vertex. We use this written theorem,
including its germ comparison, as an input. The matrix result below
is independent of it.

Lemma 5.2(a)–(c), p. 7, of the same note shows that the strip
hypothesis is automatic for this hook input when C ≥ 3. In a vertical
strip the first letter of the Littlewood–Richardson word is 1 and
the second 1 can start any of the other n − 1 columns. The remaining
letters are forced in increasing order. Outside the vertical case the
coefficient is at most one. Thus the formula covers all triples of the
stated family with C ≥ 3, including exchanges of the two inputs.

The definitions of the GSG and GWG are those of the positivity notes,
§58.1. Theorem 58.4(c) there already gives the Weyl group. The component
limits in §1 and the candidates for the shears come from §7 of
*The lattice group and the zeta characters from the tangent cone of the
union correspondence* (8 December 2026). That report computes vector
fields for the reduced components at n = 4 and 5. Here we prove the
classification of **all** linear automorphisms of the scheme for every
n ≥ 4. Sections 1–3 prove the group formula directly. Section 4 proves
the stronger assertion that the quadrics generate the full ideal.
Section 5 determines the filtration proposed after Consequence 7.2
of the report. The Lean theorem
[`UnionCorr.StripCone.mem_linSymm_iff_normalForm`](../../StanleyConj/ZetaStripClassification.lean)
proves the matrix group membership criterion of §§2–3 in both directions
for every n ≥ 4. It uses the scheme ideal directly.
[`UnionCorr.StripCone.stripGSGEquivOfCoeff`](../../StanleyConj/ZetaStripGSG.lean)
proves the two semidirect products on complex points.
[`finrank_shearParameters`](../../StanleyConj/ZetaStripCoefficients.lean)
counts the independent additive parameters. The statements about the
unipotent radical, connected components, dimension of the full algebraic
group and maximal torus rank are written arguments. The passage from
triples to the matrix model and the additional assertions in §§4–5
are separate from that theorem.

## 1. The support and a nonzero square-zero class

Write a and b for the pivot coordinates and A and B for square
matrices of size n. Write $1_n$ for the identity matrix. Let $Y_n$ be the reduced closure of the graph

$$ b\ne 0,\qquad A=\mathrm{adj}(B)/b,\qquad a=-\det(B)/b^2. $$

Write I for the homogeneous ideal of its tangent cone at zero, generated
by the lowest ordinary homogeneous parts of all polynomials vanishing on
the graph. Let $I_2(A)$ denote the ideal of 2 × 2 minors of A. We have

```math
J:=\big(bA,\ AB+ab\,1_n,\ BA+ab\,1_n,\ I_2(A)\big)\ \subseteq\ I.
```

Indeed the two product relations hold on the graph. The entries of
$bA-\mathrm{adj}(B)$ have lowest forms bA. By the complementary
minor identity, the minor of A on rows i, j and columns k, l equals
$-(-1)^{i+j+k+l}a$ times the minor of B obtained by deleting rows k, l
and columns i, j. This follows first for invertible B by taking minors
of its inverse and then on the closure. The term with a has degree
n − 1, strictly greater than two. This is where n ≥ 4 matters.

Define the following three closed sets.

```math
L_1:=\{A=0,\ a=0\},\qquad L_2:=\{A=0,\ b=0\},\qquad M:=\overline{\{b=0,\ \mathrm{rank}A=1,\ AB=BA=0\}}.
```

They give exactly the zero set of J. If b is nonzero the point is on
$L_1$. If b is zero, A has rank zero or one. The last set M is
irreducible because over nonzero rank-one A the condition on B is a
vector bundle of rank $(n-1)^2$, and a is free. In M the points with
A zero are exactly those with b zero and B singular. Indeed B must be
singular by closure, and for any such B there are nonzero x and y with
$Bx=0$ and $y^{𝖳}B=0$. Let A tend to zero along the line
through $xy^{𝖳}$. These facts also show that none of the
three sets is contained in the union of the other two.

All three occur in the tangent cone. For $L_1$, use graph points with
$B=tB_0$ and $b=tc$ for nonzero c and take the limit after dividing all
coordinates by t. For M use

$$ B=t(B_0+t^{n-3}B_1),\qquad b=t^{n-2}c,\qquad \mathrm{rank} B_0=n-1,\quad c\ne0. $$

After division by t, A tends to $\mathrm{adj}(B_0)/c$ and a tends
to $-\mathrm{tr}(\mathrm{adj}(B_0)B_1)/c^2$. These exhaust
the open part of M with A nonzero and B of rank n − 1, since the
adjugate spans the space of admissible A there. That part is dense by
the vector bundle description.

For $L_2$ we need the first infinitesimal neighborhood as well.
Fix any invertible $B_0$ and nonzero $a_0$. Work over the ring

$$ D:=ℂ[t,e]/(e^2+t^{n-3}\det(B_0)/a_0). $$

The following scaled point lies on the graph after t is inverted.

```math
(a,A,B,b)=t\,(a_0,-a_0 e B_0^{-1},B_0,e).
```

Indeed e is then invertible and both graph formulas follow from its
square. The ring D is free over $ℂ[t]$ with basis 1, e. For a
vanishing polynomial of order m substitute the scaled point, divide
by $t^m$ and reduce modulo t. This is valid because the divided
expression is in D and D injects into its localization. Consequently
every element of I vanishes at

$$ (a_0,-a_0 e B_0^{-1},B_0,e)\quad\text{over}\quad ℂ[e]/(e^2). $$

Setting e to zero gives a dense subset of $L_2$. Keeping e proves
that the class of ab is nonzero. In the cone ring its annihilator is

$$ \mathrm{Ann}(ab)=(A,b),\qquad (ab)^2=0. $$

The inclusion of the displayed ideal follows from $bA=0$ and
$ab^2=0$, the latter obtained by multiplying the product equation by
b. For the reverse inclusion, a polynomial killing ab must vanish at
every $(a_0,0,B_0,0)$ tested above, by comparing coefficients of e.

The support spans the whole coordinate space, since it contains the
individual coordinate axes. The vertex is zero. A vertex direction
differentiates the quadrics into linear forms in I, which must vanish
identically. Differentiating bA forces its b and A entries to vanish,
and differentiating the product equations forces its a and B entries to
vanish. This proves that no further quotient is needed on the matrix side.
[The Lean proof](../../StanleyConj/ZetaStripVertex.lean) works for n ≥ 3.
It isolates the linear coefficients by their torus weights and uses the
diagonal product equations alone to detect the vertex directions.

## 2. The proposed transformations preserve the whole scheme

For g and h invertible and u and v nonzero scalars, define

$$ (a,A,B,b)\longmapsto (v a,\ gAh^{-1},\ u hBg^{-1},\ u b/v). $$

These transformations form a group L with kernel the common scalar
in g and h in this parametrization. They preserve I. To see this
directly, put $d=\det(h)/\det(g)$ and choose a nonzero t satisfying
$t^{n-3}=u^{n-2}v d$. Divide the displayed transformation by t.
Substitution in the two graph equations shows that this divided
transformation preserves the graph. Linear graph symmetries preserve
I, and the remaining homothety preserves I by homogeneity. Simultaneous
transposition of A and B also preserves the graph and acts on the pair
of groups by $(g,h)\mapsto(h^{-𝖳},g^{-𝖳})$.

The proposed additive group U consists of the shears

$$ (a,A,B,b)\longmapsto(a+\ell(A),\ A,\ B+bB_1+\nabla f(A),\ b). $$

Here ℓ is a linear functional, $B_1$ is constant, f is a linear
combination of 2 × 2 minors of A and the gradient is for the trace
pairing $df(A)[H]=\mathrm{tr}(\nabla f(A)H)$. The parameters
are independent and addition gives composition. The minors are
independent since each monomial with distinct rows and columns belongs
to just one such minor.

First consider $B\mapsto B+bB_1$.
Every element of I vanishes on both linear components, so belongs to

$$ (A,a)\cap(A,b)=(A,ab). $$

The difference after the substitution belongs to $(bA,ab^2)\subset J$,
so the substitution and its inverse preserve I.

For the other shears use the constant symplectic form pairing a with b
and A with B by the trace. The open graph is the graph of the
differential of $\det(B)/b$, so it is Lagrangian. The Poisson bracket
of two vanishing polynomials therefore vanishes on the graph. Taking
the degree $r+s-2$ part for orders r and s shows that I is closed
under brackets of its elements, by the product rule. In particular
the Hamiltonian derivation of any quadric in I preserves I. For f
these flows translate B by multiples of its gradient. For $b\ell(A)$
the flow translates a by a multiple of ℓ and B by a constant matrix
times b. In each case A and b are fixed, so the flows are linear
shears and the exponential on any polynomial is a finite sum. Removing
the B translation already proved gives the pure a translation.

Thus U preserves the scheme. L and transposition normalize U by
substitution, since changes of bases and transpose preserve the space
of 2 × 2 minors. An element of L acting by a shear must be the identity by comparison
of the diagonal blocks. Transposition interchanges the two families of
maximal linear spaces in the rank-one cone of A, while L and U preserve
each family.

## 3. Exhaustion of the group

Every linear symmetry preserves M because it is the unique nonlinear
component. Its span is $b=0$ since M contains the a-axis and all
individual A and B axes. Of the two linear components, only $L_2$ lies
in this span. Thus both linear components are fixed. Their intersection
is the B-space. The vertex of M is precisely the a-axis. Indeed, for
a translation preserving M, the product equations at all points with
A zero and B of rank one force its A entry to vanish. Taking B zero
and A of rank one then forces its B entry to vanish.

Preserving these spaces forces the form

$$ a'=v a+\ell(A),\qquad A'=P(A),\qquad B'=Q(B)+R(A)+bB_1,\qquad b'=w b, $$

with P and Q invertible and v and w nonzero. The projection of M
onto the A-space is exactly the rank-at-most-one locus. Hence P is a
left-right change of bases, possibly followed by transpose. Here is
an elementary justification. The maximal linear spaces in this locus
fix one of the two projective factors of $xy^{𝖳}$, since the
sum of two rank-one matrices has rank two if both factors are
independent. Distinct spaces in the same ruling intersect trivially
and spaces in opposite rulings intersect in a line. After a possible
transpose, P preserves the two rulings. Applying changes of bases to
the images of the coordinate rulings makes P diagonal on the matrix
units. The scalar matrix of these diagonal coefficients has rank one
by applying P to the all-ones matrix. Its row and column factors are
absorbed by diagonal changes of bases.

Compose with the transformations from §2 to set P to the identity,
$v=w=1$ and $\ell=B_1=0$. This uses $u=vw$ for the original two
scalar factors. For rank-one A, put

```math
H_A:=\{B: AB=BA=0\}.
```

Preservation of M implies $R(A)\in H_A$ and $Q(H_A)=H_A$. For each
nonzero rank-one B the intersection of the spaces $H_A$ containing
B is its line. Indeed one may independently vary x in the kernel
of B and y in its left kernel in $A=xy^{𝖳}$. Thus every
matrix in the intersection factors through the one-dimensional
quotient by the kernel of B and takes values in its image. It follows
that Q fixes all rank-one lines. The matrix units and their pairwise
sums within rows and columns force $`Q=c\,\mathrm{id}`$.

Write $`T_{ij,kl}=R(E_{kl})_{ji}`$, where $`E_{kl}`$ is a matrix unit.
The two conditions on $R(xy^{𝖳})$ are

$$ R(xy^{𝖳})x=0,\qquad y^{𝖳}R(xy^{𝖳})=0. $$

Comparing coefficients shows that T is skew in i, k and separately in
j, l. It is therefore symmetric under interchange of the two index
pairs. The quadratic $f(A)=\mathrm{tr}(AR(A))/2$ is a linear
combination of the minors by these skew symmetries, and its trace
gradient is R. Remove that shear. The remaining transformation scales
B by c alone. Applying it to the product equation gives

```math
c AB+ab\,1_n\equiv (1-c)ab\,1_n\pmod I.
```

Section 1 forces $c=1$. This is the constraint that would be lost by
passing to the reduced cone. It completes the group classification.

Since L is connected reductive, U is the unipotent radical. A maximal
torus S is obtained from diagonal g and h and the two scalars. It has
rank $2n+1$. The only S-fixed shear is zero, as is seen by varying
the two scalars. The image in the quotient by U of a normalizing
element normalizes S there, and has a lift normalizing S inside the
displayed reductive group with transpose. The remaining element of U
normalizing S must centralize S and hence is trivial. This gives
the two symmetric groups from permutation matrices and the additional
involution swapping them, as claimed.

## 4. The quadrics generate the scheme ideal

We prove $I=J$ independently of any Hilbert-series computation. The
additional input is an incidence calculation for matrices of rank one.

### Incidence lemma

In the polynomial ring in A and B put

$$ K:=(I_2(A),AB,BA). $$

Then K is radical. Moreover $K+(\det B)$ is the prime ideal of the
closure of the part with A of rank one.

**Proof.** Give A and B separate degrees. The ideals and loci respect
both scalings, so work in bidegree $(p,q)$. Substitute $A=xy^{𝖳}$.
Modulo the minors, degree p in A identifies with bidegree $(p,p)$ in
x and y. Indeed all pairings of a fixed multiset of row indices with a
fixed multiset of column indices are equivalent by interchanging two
columns using a minor. Different pairs of multisets give distinct
monomials after substitution.

Suppose $p\ge1$ and a polynomial vanishes on the locus with A of rank
one. Its substitute vanishes when x and y are nonzero and

$$ Bx=0,\qquad y^{𝖳}B=0. $$

We show that it is a polynomial combination of these linear equations
in B. The degrees of the coefficients in x and y will be $(p-1,p)$
and $(p,p-1)$ respectively. For $q=0$ the assertion is immediate.
For positive q work on $X=ℙ^{n-1}_x\times ℙ^{n-1}_y$.
Write W for the space of linear functions of B and E for the subbundle
of $W\otimes 𝒪_X$ spanned by the equations. They have constant
rank $2n-1$, since in bases adapted to x and y they specify a column
and a row with one common entry. The single relation is the equality
of the two expressions for $y^{𝖳}Bx$. Thus we have

$$ 0\longrightarrow D\longrightarrow F\longrightarrow E\longrightarrow0,\qquad D=𝒪(-1,-1),\qquad F=𝒪(-1,0)^n\oplus 𝒪(0,-1)^n. $$

The Koszul complex for the equations, taken in degree q in B and
twisted by $(p,p)$, has terms

$$ C_i=(\bigwedge^i E)(p,p)\otimes\mathrm{Sym}^{q-i}W,\qquad 0\le i\le\min(q,2n-1). $$

It resolves the corresponding symmetric power of the quotient by E,
with the same twist. This follows locally by choosing the equations as
part of a basis. Our polynomial is a section of $C_0$ mapping to zero
in the quotient, since its restriction to each allowed B-space vanishes.
It lifts to a global section of $C_1$ provided

$$ H^{i-1}(X,(\bigwedge^i E)(p,p))=0\qquad(i\ge2). $$

Indeed, take successive short exact sequences of images in the
resolution. The obstruction first lies in the first cohomology of the
image of $C_2$, which injects into the second cohomology of the image
of $C_3$, and so on until it vanishes.

To prove the vanishing, resolve the exterior power by the terms
$D^{\otimes j}\otimes\bigwedge^{i-j}F$ in positions j from 0 to i.
The maps wedge with the included line D and the resolution is exact
by locally splitting off that line. After twisting it suffices by
the same exact-sequence argument to have

$$ H^{i-1+j}\big(X,𝒪(p-j-r,p-j-s)\big)=0,\qquad r+s=i-j,\quad r,s\ge0. $$

Use the Stacks Project, [Lemma 30.8.1, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
and [Lemma 33.29.1, Tag 0BED](https://stacks.math.columbia.edu/tag/0BED),
checked 12 December 2026. On each factor positive cohomology can occur
only in degree n − 1 and requires a twist at most −n. On the product
the only possible positive degrees are therefore n − 1 and 2n − 2.

* In degree n − 1 we have $i+j=n$. Both $j+r$ and $j+s$ are at most
  i, hence at most n. Neither twist reaches −n since p is positive.
* In degree 2n − 2 we have $i+j=2n-1$. Both twists would have to be
  at most −n, requiring $2j+r+s\ge2n+2p$. But $2j+r+s=i+j$.

Thus the lift exists. It further lifts from E to F since
$H^1(X,D(p,p))=0$. This gives precisely the two coefficient bidegrees
claimed above. Factor a y from each monomial multiplying an entry of
Bx and an x from each monomial multiplying an entry of the other
equations. This gives entries of BA and AB with remaining coefficients
of equal degree in x and y. They descend to polynomials in A and B.
This proves ideal membership for positive p.

For p zero, vanishing on the whole locus of K requires vanishing for
all B, by taking A zero. Vanishing on the rank-one closure requires
vanishing just on singular B, hence divisibility by the determinant.
The determinant is irreducible since the locus of singular matrices
is the closure of the rank n − 1 orbit and the determinant has a
simple zero there. The rank-one incidence closure is irreducible by
§1. This proves both assertions. ∎

### Equality of the ideals

The lemma gives the identity of radical ideals

$$ J+(ab)=(b,K)\cap(a,A). $$

Indeed K is contained in $(a,A)$, and modulo K the intersection of
the ideal generated by b with $(a,A)$ is $b(a,A)$ since b is a free
variable. Both sides describe the reduced support from §1. Therefore
every element of I is congruent modulo J to $`ab\,h(a,B)`$, using
$bA=ab^2=0$ modulo J. Evaluating at the dual numbers in §1 gives
$`a_0 e\,h(a_0,B_0)=0`$ for every nonzero $`a_0`$ and invertible $`B_0`$.
It follows that h is identically zero. This proves $I=J$ for every
n ≥ 4.

## 5. The four filtration quotients

Let R be the cone ring and put $\delta=\det B$. The chain proposed
in §7 of the zeta report is

$$ 0\subset (b^2)\subset(b)\subset(b,\delta)\subset R. $$

Its successive quotients, as modules over the ambient coordinate ring,
are exactly the following. Brackets indicate the generator, so its
degree and torus character supply the corresponding shift.

| Quotient | Module | Reason |
| --- | --- | --- |
| $(b^2)$ | $`ℂ[B,b]\,[b^2]`$ | A and a kill $b^2$. Restriction to $`L_1`$ detects every remaining coefficient. |
| $(b)/(b^2)$ | $`ℂ[a,B]\,[b]`$ | A and b kill the class. Evaluation in the dual numbers of §1 detects every remaining coefficient. |
| $(b,\delta)/(b)$ | $`ℂ[a,B]\,[\delta]`$ | Modulo b, $A\delta=0$ by the product equation. Restriction to $`L_2`$ detects every remaining coefficient. |
| $R/(b,\delta)$ | $ℂ[M]$ | Apply the prime ideal assertion of §4 with a free. |

In particular the generic multiplicities along M, $L_1$ and $L_2$ are
1, 1 and 2. This also gives the character identity by additivity with
the three indicated shifts. For a grading compatible with the original
graph one can take weights n − 2 on a and A and weight one on B and b.
All weights are positive. On each graded piece the filtration by powers
of the maximal ideal at zero is finite, so passage from the graph ring
to its associated graded preserves the character of any commuting torus
acting on the graph and preserving that grading.

In the coordinate grading of the zeta report, §1, write $t_{ij}$
for the weight of the entry of A in row i and column j. The weight
of the opposite entry of B is $\beta-t_{ij}$. The weights satisfy
$t_{ij}+t_{kl}=t_{il}+t_{kj}$. Put $h_p:=\sum_i t_{ii}-(n-1)\beta$,
so a and b have weights $h_p+\beta$ and $-h_p$. The positive grading
above is obtained by setting all $t_{ij}=n-2$ and $\beta=n-1$.
The determinant has weight $\beta-h_p$. Write K for the Hilbert
numerator with respect to the common polynomial ring, using $e^w$
for a function of weight w. Additivity now gives the identity from
the report after Consequence 7.2 directly for K-polynomials.

$$ K(Y_n)=K(M)+e^{-2h_p}K(L_1)+\left(e^{-h_p}+e^{\beta-h_p}\right)K(L_2). $$

This deduction requires no formula for the individual numerator of M.

## 6. The lattice of boxes

Let n = C + 1. An n × n lattice that indexes the coordinates of the matrix variety is a
rearrangement of boxes of the triple. Mickler's *Macdonald Littlewood–Richardson
coefficients via congruences* (`wall_factorization_2.tex`, 7 December 2026, Lemma 2.18 and
Definition 2.21) constructs it, starting from the staircase triple

```math
(\delta_C,(2,1^{C-1});\delta_{C+1}),\qquad \delta_r:=(r,r-1,\dots,1),
```

whose Littlewood–Richardson coefficient is C. For C = 2 it is $T_\star$.

![The staircase triple with C = 3, its boxes labelled, and the 4 by 4 lattice of its boxes](../../docs/hook-lattice.svg)

The figure shows C = 3, with the boxes labelled as in Lemma 2.18 of the manuscript. The
lattice has the box $b_0$ of the second input in the top-left corner, the boxes $c_{ij}$
with $i\ge 1$ of the output on and below the diagonal, and the boxes $a_{ji}$ of the first input above the
diagonal, where they are written $\bar a_{ji}$. The four grey boxes are not in the lattice.
The box $p$ is the pivot.

This lattice, and the matrix of the Macdonald monomials of its boxes defined below, which
has tropical rank one, led us to the matrix variety form of the union correspondence for
these triples ([How the geometry was found](../../HIGHLIGHTS.md#how-the-geometry-was-found)).

For a box with arm $a$ and leg $\ell$ write $M:=q^{a+1}t^\ell$. The upper Macdonald hook of the
box is $1-M$ and its lower hook is $1-tM/q$. Each lattice box $(i,j)$ has a monomial
$M_{ij}$. On and below the diagonal $M_{ij}$ is the monomial $M$ of the box, so that its
upper hook is $1-M_{ij}$. Above the diagonal the lower hook of $a_{ji}$ is $1-M_{ij}^{-1}$.
For the staircase triple $M_{ij}=q^{i-j+1}t^{i-j}$.

For any triple of the family, Lemma 2.18 of the manuscript names the corresponding boxes.
Count the rows and columns of a diagram from one, and number the columns of the strip λ/μ
from the left starting at zero. Let column $j$ of the strip be column $\gamma_j$ of the
diagram, with boxes in rows $\tau_j$ to $\varrho_j$. Proposition 2.24 of the manuscript
proves that

```math
M_{ij}=\zeta^{\mathrm r}_i\,\zeta^{\mathrm c}_j,\qquad \zeta^{\mathrm r}_i:=q^{\gamma_i}t^{-\tau_i},\qquad \zeta^{\mathrm c}_j:=q^{1-\gamma_j}t^{\varrho_j}.
```

The exponents of the $M_{ij}$ therefore form a matrix of tropical rank one, and the hooks
of the $n^2$ lattice boxes depend on $2n-1$ parameters (Proposition 2.25). Lean proves
these expressions for the hooks for every vertical strip in n columns
([`UnionCorr.Hook21Mac.lower_triangle` and `upper_triangle`](../../StanleyConj/Hook21BddSquare.lean)).
In place of $b_0$ it uses the bottom box of the first strip column of the output, which has
the same monomial. The row and column characters $`\zeta^{\mathrm r}_i`$ and
$`\zeta^{\mathrm c}_j`$ are the zeta characters. In the indexing of the report on zeta
characters cited above, the torus of the triple acts on the entry in row i and column j of
the matrix A of §1 with the weight of $`M_{ij}`$ (Theorem 3.1 and Corollary 3.2 of
the report).

**Wall factorization.** Mickler found this lattice in work on the family $\nu=(2,1^k)$ from
March to August 2026. The draft *Macdonald Littlewood–Richardson coefficients via
subdivision algebra* (`macd.tex`, 2 August 2026) arranges the boxes of the staircase triple
in the lattice and records that the exponents of the $`M_{ij}`$ form a matrix of tropical rank
one. It proposes a formula for the core of the triple, the factor of the Macdonald coefficient that
remains after the exterior and observer factors are removed. For Jack polynomials the core
is $P_C$. The formula is built from the subdivision algebra of Mészáros (*Root polytopes,
triangulations, and the subdivision algebra* I and II, Trans. Amer. Math. Soc. 363 (2011)).
The manuscript *Wall factorization from a fractional subdivision* (`wall_factorization.tex`,
14 August 2026) conjectures that for every triple of the family the core is, up to a
monomial unit, a product of hooks on each of the $n^2$ lattice walls $`M_{ij}=1`$ and on the
wall where the lower hook of the pivot box $p$ vanishes. It derives this factorization at
each wall where the pivoted triple has Schur coefficient one and the hooks of its Jack
diagram match those of a diagram of the triple, box by box, modulo the hook that vanishes on
the wall. The derivation assumes
[Mickler's pivot congruences](../../HIGHLIGHTS.md#pivot-congruences) and the Macdonald
form of Conjecture 8.5 for the pivoted triple. Lean now proves the pivot congruences, and
the Macdonald form of Conjecture 8.5 up to its three cited results. The manuscript constructs
a lattice factor in the variables $`x_{ij}=\eta M_{ij}/(1-M_{ij})`$, with $\eta=1-t/q$, and
checks by computer that it has the required wall factorization at every lattice wall for
n = 3, …, 6. The December version proves this (`wall_factorization_2.tex`, Theorem 5.1,
using the triangulations of Theorem 4.18). *Hidden Structure* had treated $T_\star$ through
all ten of its boxes, in the Petersen model. The lattice gives a description that is the
same for every C.

## Reproduction and provenance

The proof is uniform in n. As independent checks, run from the
repository root with SageMath 10.9.

```sh
sage -python -B checks/gsg_strip_cones.py
sage -python -B checks/gsg_strip_groups.py
```

The [cone check](../../checks/gsg_strip_cones.py) compares initial ideals
over the rationals at n = 4, 5 and checks the [catalogue](symmetry_groups.md)
representatives. The [group check](../../checks/gsg_strip_groups.py)
constructs J directly in the graph coordinates, solves for its linear
stabilizer Lie algebra and computes the Weyl order by lifting
permutations. These finite checks are separate from the proof.

| n | C | Independent quadrics | GSG dimension | Rank | Weyl order |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 3 | 83 | 101 | 9 | 1,152 |
| 5 | 4 | 174 | 201 | 11 | 28,800 |
| 6 | 5 | 332 | 370 | 13 | 1,036,800 |
| 7 | 6 | 587 | 638 | 15 | 50,803,200 |

The manuscript sources were checked in the companion repository under
`hidden_structure_2/` on 12 December 2026. The SHA-256 digests refer to
the versions read.

* `ktt_tangent_cones_note.tex`, Theorem 2.3 and its proof using Lemmas
  2.1 and 2.2 and the window germ theorem,
  `5595d986f56c2239786d061c900123a96adc22eed75750ac0e9faf5806bb047a`.
* `zeta_symmetry_report.md`, Theorem 7.1, Consequence 7.2 and the two
  discussions of the filtration and automorphisms in §7,
  `ea2cafa21d9cdbe1a360353f859f4c3bfb4ce1d136b1898b0debac30b45479ed`.
* `positivity_notes.md`, §58, terminology of 9 December 2026,
  `f4b491c8491fb27ad379e5ec2f4b0399c49651599b77d535229ada2f19761f18`.
