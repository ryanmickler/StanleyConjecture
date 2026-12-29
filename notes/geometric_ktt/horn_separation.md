# Geometric KTT (GKTT) and Hamiltonian separation

**Written proof, 27 December 2026.** R. Mickler calls Statement 1.2
of the KTT tangent cones note **Geometric KTT (GKTT)**. At an
essential Horn equality the tangent cone of the union correspondence
is the product of the two tangent cones, with a correction to the
torus action of the plane. The proof moves the selected rows away
from the others by a Hamiltonian flow that preserves the correspondence.
It therefore identifies the analytic germs and not only the cones.
Section 7 gives a tight Horn inequality of index coefficient two for
which separation fails. Section 9 gives an argument which does not use
the theorem of King, Tollu and Toumazet as an input.

The source statement is in *The factorization of King, Tollu and
Toumazet and the tangent cones of the union correspondence*,
note of 8 December 2026 for R. Mickler, Definition 1.1, Statement
1.2 and Proposition 1.3, pp. 1–3 (`ktt_tangent_cones_note.tex`, unpublished).
We use one-based row numbers in place of the note's zero-based
numbers. The germ statement, the test by tangent dimension and
the proof for all essential indices are the deductions here.
[The main note](geometric_ktt.md) describes the Lean proof of Statement
1.2 and of the stronger ambient comparison. Lean integrates the polynomial
Hamiltonian field on all finite neighborhoods and uses the resulting
maps of the scheme cones. Analytic integration on a neighborhood of
the path remains a written argument.

## 1. Statement and proof outline

Work over the complex numbers. The torus of the plane scales the
coordinates x and y. We call these the horizontal and the vertical
scaling. Write $T=(\mu,\nu;\lambda)$,
$|\lambda|=|\mu|+|\nu|$, $c_T=c^\lambda_{\mu\nu}$ and let
$X_T$ denote the germ of the reduced union correspondence at the
monomial triple. A triple is supported if $c_T>0$. This is
equivalent to membership of the monomial point by
[the support theorem](../stanley_8_5/smoothness_and_8_5.md#conventions-and-inputs),
including the empty cases.

Pad the three diagrams to rank n with zero rows. For increasing
k-subsets $I,J,K$ of $1,\ldots,n$, with $0 < k < n$, define

```math
 \pi(I):=(i_k-k,\ldots,i_1-1),\qquad
 h:=c^{\pi(K)}_{\pi(I)\pi(J)}.
```

The **Horn index coefficient** h and the coefficient $c_T$
play different roles. A Horn inequality has $h>0$. It is essential
when $h=1$. Suppose it is tight, so that

$$ \lambda(K)=\mu(I)+\nu(J). $$

Here $\rho(I)$ sums the specified row lengths. Write A for the
triple of selected rows and B for the triple of complementary rows.
We call T the parent and A and B its children.

**Geometric KTT (Statement 1.2).** Suppose $c_T>0$ and $h=1$.
There is a linear isomorphism of Zariski tangent spaces identifying
the scheme tangent cones

$$ \mathrm{TC}_T\simeq\mathrm{TC}_A\times\mathrm{TC}_B. $$

After quotienting by the spaces of translations preserving the
cones, the isomorphism intertwines horizontal scaling. It intertwines
vertical scaling with the product vertical action composed with
a one-parameter group $\gamma$ of linear automorphisms commuting
with both scalings of the plane. The empty case is described below.

**Hamiltonian separation theorem.** Assume the selected rows
give a tight Horn inequality with $h>0$, that $c_T>0$ and that

$$ c_T=c_A c_B. \qquad\text{(1)} $$

Then a local Hamiltonian preserving the union takes its monomial
point along the family (2) below. In particular there is an
isomorphism of analytic germs and hence of their completions,

$$ X_T\simeq X_A\times X_B. $$

Differentiating gives a linear isomorphism identifying the scheme
tangent cones. Section 6 shows how to compose it with a linear
automorphism of the product cone to obtain the equivariance in
GKTT even before quotienting by the translation spaces.

For $h=1$, (1) is the factorization of King, Tollu and Toumazet,
[*Factorisation of Littlewood–Richardson coefficients*](https://doi.org/10.1016/j.jcta.2008.06.005),
JCTA 116 (2009), Definition 1.2 and Theorem 1.4, p. 315.
The statement and its padding convention were compared with
pp. 314–315 of the article. Section 9 replaces this input for $h=1$ by
a direct argument. For $c_T=0$, both factors
cannot be supported, since supported row sums are supported by
Proposition 1.3 of the same note, or the specialization in Section 2.
This is the empty case of Statement 1.2.

The proof has five steps.

1. For any supported row splitting, equality of tangent dimensions
   suffices to integrate its prescribed separation path.
2. A tight equality selecting different fractions of the rows of
   different lengths gives a Hamiltonian moving the support apart.
   This first flow may perform a different splitting.
3. Repeat that construction until every remaining tight selection
   is proportional on every row length. Use flags to compare the
   given Horn splitting with the resulting smaller triples.
4. A partial selection in one of these smaller triples would give
   the same row summand on both sides of the original splitting.
   Equality (1) forces each such common summand to have multiplicity
   one. Its repetitions are smooth and may be split freely.
5. Regroup the resulting triples. Upper semicontinuity in both
   stages forces equality of tangent dimensions along the prescribed
   splitting. Apply Step 1.

## 2. A criterion for a prescribed row splitting

This section needs no Horn hypothesis. Let A and B be supported
triples whose row multisets combine to give T in each diagram.
For $\rho=\mu,\nu,\lambda$ and positive column number j, let
$a_{\rho j},b_{\rho j}$ count rows reaching that column from the
two factors. The path in the three Hilbert charts has ideals

```math
 I_\rho(s):=\bigoplus_{j\ge1}
 x^{j-1}(y-s)^{a_{\rho j}}\,y^{b_{\rho j}}ℂ[y].
 \qquad\text{(2)}
```

Call the triple of ideals $P_s$. This is the path of the KTT
tangent cones note, equation `eq:Iz`. The two sequences of
exponents decrease, so these are ideals with the indicated
monomial bases. At $s\ne0$, disjoint union gives the two factors,
with A translated in y by s. The union germ at $P_s$ is their
product. The disjoint-support argument is
[the smoothness proof, Lemma 5](../stanley_8_5/smoothness_and_8_5.md#analytic-versions-of-lemmas-4-and-5).
It works in analytic neighbourhoods of the distinct
supports, or by the étale comparison there. At zero the ideals
specialize to the monomial triple. Thus T is supported.

Write $e(U)$ for the dimension of the Zariski tangent space of the
union at a supported triple U. Upper semicontinuity gives

$$ e(T)\ge e(A)+e(B). \qquad\text{(3)} $$

**Lemma.** Equality in (3) is necessary and sufficient for a local
holomorphic Hamiltonian preserving the union to have $P_s$ as its
trajectory for small s. One may choose an autonomous Hamiltonian
whose flow commutes with scaling x.

**Proof.** Necessity follows from the germ isomorphism. For the
converse use the symplectic form on the smooth product of Hilbert
charts,

```math
 \omega=\omega_\mu+\omega_\nu-\omega_\lambda,\qquad
 \omega_\rho=\mathrm{tr}(dX_\rho\wedge dY_\rho),
```

where $X_\rho,Y_\rho$ are the multiplication matrices. The union
is Lagrangian on the dense distinct-point graph. Its reduced ideal
is closed under brackets of two elements of the ideal. A Hamiltonian
in this ideal therefore preserves the union as an analytic space.
Indeed the derivatives of local ideal generators along its field
are linear combinations of the generators. The linear differential
system and the inverse flow give preservation of the ideal. See
[the trace calculation and Lemma 4](../stanley_8_5/smoothness_and_8_5.md#3-separation-of-supports-inside-the-singular-locus).

At $s\ne0$ the velocity of (2) is common y translation of A.
On that factor its contraction with the form is minus the
differential of the sum of the two input x traces minus the output
x trace. This trace difference vanishes identically on the union
by density. The form adds under disjoint union, as is seen on
distinct points, so the contraction annihilates the whole union
tangent at $P_s$.

Take local union equations $f_i$ whose differentials at zero form
a basis of the annihilator of that tangent space there. Their
differentials remain independent along the path near zero. By
equality in (3) they span the annihilator throughout. Solve

```math
 \iota_{\dot P_s}\omega=\sum_i b_i(s)\,df_i(P_s)
```

using a minor invertible at zero. The coefficients are holomorphic.
The identity holds in all coordinates for nonzero s and extends
to zero. We may use equations of x weight one. Indeed the path is
fixed by scaling x, the form has x weight one, and projection to
that weight in the displayed identity leaves the left side
unchanged. One may project the equations by circle averaging on
an invariant neighbourhood, or start with homogeneous chart
equations.

Write $\lambda_A$ for the output partition of A.
If $|\lambda_A|>0$, use the regular function
$u:=\mathrm{tr}(Y_\lambda)/|\lambda_A|$. It is invariant under
scaling x and takes value s on $P_s$. Then

$$ H:=\sum_i b_i(u)f_i $$

vanishes on the union and has the required differential along
the path. With $\iota_{X_H}\omega=dH$ its field has the
prescribed velocity. It commutes with x scaling by the matching
weights of the form and H. If A has empty output take the zero
Hamiltonian. This proves the lemma.

## 3. A separating Hamiltonian from unequal row fractions

At this step choose the rank to be the length of the output.
For each diagram $\rho$ and each positive row length d let
$m_{\rho d}$ count its rows of that length, and $a_{\rho d}^*$
count those selected by a tight Horn inequality. Call the
selection proportional if for a single scalar u

```math
a_{\rho d}^*=u\,m_{\rho d}\quad\text{for all }\rho,d.
```

A tight inequality without this property separates the germ into
some proper supported row splitting, with equality of tangent
dimensions. It need not give the prescribed splitting at this step.

**Proof.** Use [the Horn equation of Lemmas 1–2](../stanley_8_5/smoothness_and_8_5.md#1-a-polynomial-identity-giving-all-horn-equations).
On independently moving the j-th column of diagram
$\rho$ in x, its row polynomial in row i becomes

```math
 p_{\rho,i}(t)=\prod_{p\le\rho_i}(t-\xi_{\rho p}).
```

The parameters are taken to first order. On this family the
coefficient of $t^{-1}$ in the extracted determinant quotient,
divided by the positive index coefficient, is the negative sum
of the selected input root sums plus the selected output root
sum. In particular there is a union equation f with

```math
 df(\delta\xi)=-\sum_{\rho,j}\sigma_\rho
      a_{\rho j}\,\delta\xi_{\rho j},\qquad
 (\sigma_\mu,\sigma_\nu,\sigma_\lambda)=(1,1,-1).
 \qquad\text{(4)}
```

Here $a_{\rho j}$ counts rows reaching column j among those
selected by the current inequality. We use x weight one as in
Section 2. This determinant equation is defined before restriction
to the column motion. Its differentials in (4) are ambient tests
even though arbitrary motions do not stay on the union. We vary
the parameters separately. Their tangent vectors need not be
independent when columns have equal heights.

The symplectic pairing of the column motions with
the row motions can be computed from an explicit family. For a
diagram $\rho$, take the ideal generated for $i\ge1$ by

```math
 \prod_{p\le\rho_i}(x-\xi_p)\prod_{r < i}(y-\eta_r).
```

Use only through the first empty row. The leading monomials
bound the quotient by the cells of $\rho$. For distinct lists
of parameters the ideal is that of the grid points
$(\xi_p,\eta_i)$ indexed by those cells. Hence the standard
monomials give a free basis everywhere, by polynomial reduction
and independence over the generic point. The pulled back form
is $\sum_{(i,p)\in\rho}d\xi_p\wedge d\eta_i$ on the distinct
locus and thus everywhere.

The Hamiltonian trajectory for f starting at the monomial triple
is fixed by x scaling. If it remained supported at a single
ordinate, the fixed-locus description in Lemma 5 would make it
common vertical translation by some $u(s)$, holomorphic by the
trace. All three diagrams have the same ordinate by equality of
cycles. Its velocity at zero paired with each individual column
motion would give (4) with $a_{\rho j}$ replaced by
$u'(0)\rho'_j$. Taking consecutive differences would make the
selection proportional, a contradiction. Thus the trajectory
has nearby points with several ordinates.

At any such point the primary factors are translated monomial
triples. Their row lists combine to the original ones. The product
of germs there and the local flow give equality of tangent
dimensions. This proves the assertion.

**Termination.** Repeat the separation on each smaller supported
triple as long as a nonproportional tight inequality exists at
its output rank. The output size strictly decreases in each child.
This gives a list of supported triples $U_i$ with

$$ T=\bigsqcup_i U_i,\qquad e(T)=\sum_i e(U_i), \qquad\text{(5)} $$

where the union symbol denotes multiset union of rows on each
side. Every tight inequality in any remaining triple selects
proportional counts. If one input is empty the union germ is a
smooth diagonal, and one can immediately separate the individual
rows into smooth triples with the same dimension sum.

## 4. A restriction on common row summands

We prove a numerical obstruction for a tight Horn splitting with
any positive index coefficient. Suppose $A=C\sqcup A_0$ and
$B=C\sqcup B_0$, with C and the two remainders supported. The
common summand includes the same number of slots on all sides,
padding the inputs by zeros as necessary. Then

```math
 c_A c_B-c_T\ \ge\ \binom{c_C}{2}. \qquad\text{(6)}
```

In particular (1) implies $c_C=1$. This is the step where ordinary
LR factorization prevents a common singular summand.

### The determinant spaces

Use one width w at least $\lambda_1$ for all diagrams. For a triple
$U=(\alpha,\beta;\delta)$ of rank r, including padding, take the
three decreasing lists

```math
 d^1=\alpha,\qquad d^2=\beta,\qquad
 d^3=(w-\delta_r,\ldots,w-\delta_1).
```

Choose three ordered bases F of a common r-space V and three
ordered bases G of the dual of a common w-space Q. On
$\mathrm{Hom}(V,Q)$ form the determinant $\Theta_U(F,G)$ of the
$rw$ scalar equations

```math
 G^j_p(M F^j_i)=0,\qquad
 j=1,2,3,\quad 1\le i\le r,\quad 1\le p\le d^j_i .
```

Fix equation and coordinate orders. The signs of block
permutations are constant. Write $H_U$ for the span as functions
of F of these determinants as G varies.

We use Belkale, [*Geometric proof of a conjecture of Fulton*,
arXiv:math/0511664v1, Section 3.5, p. 6](https://arxiv.org/pdf/math/0511664#page=6),
with the Schubert cells and map test of Sections 2.1–2.3 and
Definition 2.4. The determinant sections span the invariant section
space of dimension $c_U$. Here the part $d^j_i$ requires the
i-th vector to map into the common kernel of the first $d^j_i$
covectors. The preceding vectors already do so. The third
partition is the rotated complement, giving the ordinary LR
coefficient by the Schubert product. See also
[the flag conventions of the smoothness proof](../stanley_8_5/smoothness_and_8_5.md#flag-proof-of-lemma-3-used-in-lean).
Equivalently, the diagonal evaluations of Section 3.5 give
$c_U$ independent determinant sections, and the determinant
transformation law puts them in the invariant space of that
dimension. In rank zero use a single constant section.

Two elementary observations will be useful.

* Upper triangular changes of the ordered bases F multiply the
  determinant by a nonzero scalar independent of G. Earlier
  vectors have all the tests imposed on later ones.
* Interleave ordered bases on two summands according to any row
  splitting into smaller supported triples, reversing the output
  order for the third list. The determinant becomes the product
  of the smaller determinants with the **same** G, up to a
  constant sign. Indeed each block contains exactly the required
  number of equations on maps out of its summand.

In particular, if the determinant is nonzero and a subspace S
has jump sets $P_j$ in the three flags, then

```math
 \sum_{j=1}^3\sum_{i\in P_j}d^j_i\le w\dim S. \qquad\text{(7)}
```

The jump set records where intersection with S increases as one
takes successive initial spans. Choose adapted ordered bases
whose vectors at the jumps lie in S, using upper triangular
changes. The equations on those vectors depend only on the
restriction of the map to S and must be independent.

### The global incidence plane

Use an $\ell=n-k$ plane S and prescribe jump sets

```math
 P_1=I^c,\qquad P_2=J^c,\qquad
 P_3=\mathrm{rev}(K^c),\qquad \mathrm{rev}(i)=n+1-i.
```

The third set is put in increasing order. The Schubert problem
has intersection number h. In fact the partitions of the first
two Schubert conditions are the transposes of $\pi(I),\pi(J)$
and the last is the rotated complement of the transpose of
$\pi(K)$ in the $\ell$ by k rectangle. This follows by counting
the omitted indices after each jump. See Fulton,
[*Eigenvalues, invariant factors, highest weights, and Schubert
calculus*, arXiv:math/9908012v3, (21)–(23), pp. 16–17, and
Proposition 3, p. 22](https://arxiv.org/pdf/math/9908012#page=17).

Since $h>0$, for generic flags there is such a plane with exactly
those jump sets. For arbitrary flags there is a plane with jumps
componentwise no later than prescribed, by projectivity of the
closed incidence correspondence. Tightness says that the sum in
(7) for the prescribed jumps is $\ell w$, because
the complementary triple has matching sizes.

### Injection and the common summand

Restriction to interleaved direct sums of flags of B and A gives

```math
 H_T\longrightarrow H_B\otimes H_A,\qquad
 \Theta_T(-,G)\longmapsto
 \pm\Theta_B(-,G)\otimes\Theta_A(-,G). \qquad\text{(8)}
```

Here flags are evaluated on ordered bases, with fixed volume
conventions. The map is injective. Indeed take generic F and an
incidence plane as above. Adapt the three bases to S and choose a
basis of the ambient space adapted to S. The equations using the
jump vectors depend only on the restriction of M to S. They
form a square block of size $\ell w$ by tightness. In the other
diagonal block the nonjump vectors project to the three quotient
bases. Thus the same product as in (8) computes the determinant
at F, up to a nonzero factor depending on F and the choices but
independent of G. Any linear combination vanishing after restriction
therefore vanishes for generic F and hence identically.

Now restrict each side again using its common C summand. Fix
generic ordered bases for each remainder. Each resulting map
$H_A\to H_C$ and $H_B\to H_C$ is onto. Indeed the determinant
for a remainder is nonzero on a nonempty open set of G for this
choice of remainder bases. On that open set restriction produces
each determinant for C times a nonzero scalar. The determinants
indexed by that open set still span by polynomial dependence
and density.

The tensor product of the two maps is onto $H_C\otimes H_C$.
The image of (8) under it lies in the symmetric square, since
each determinant uses the same G on both copies of C. The
codimension is at least the dimension of the alternating square.
This proves (6).

## 5. Comparing the prescribed split with the smaller triples

Use the list in (5). Add zero-output rank-one triples if
the original Horn problem uses extra padded rows. They make no
difference to the germs. Use the output rank for each
nonempty $U_i$.

**Claim.** Within each $U_i$ one can allocate to B the same
fraction of the occurrences of every length on all three sides,
so that across all i the prescribed multisets of B are obtained.
Different $U_i$ may use different fractions. The remaining rows
give A.

**Allowed perturbations.** In one nonempty $U_i$ vary one
coordinate for each distinct positive length in each diagram,
keeping occurrences of the same length in that diagram together
and fixing zero rows. The three diagrams have separate coordinates
even at identical lengths. Impose just the signed total size
equation

```math
 \sum_d m_{\mu d}\delta\mu_d+
 \sum_d m_{\nu d}\delta\nu_d-
 \sum_d m_{\lambda d}\delta\lambda_d=0. \qquad\text{(9)}
```

Here the subscripts d label the length classes in this triple.
At each tight Horn inequality of $U_i$ the variation of its
two sides agrees by proportionality. All strict inequalities,
positive lengths and strict orderings persist for sufficiently
small variations. The Horn criterion therefore gives supported
triples after clearing denominators, for a small rational step
in both signs of every direction of a rational basis of (9).
We use the Horn criterion in the form of
[the smoothness proof, Section 1](../stanley_8_5/smoothness_and_8_5.md#1-a-polynomial-identity-giving-all-horn-equations),
citing Fulton, v3, (10), Theorems 11–12 and 17. Use the same
conclusion for the unperturbed triple. These choices are finite.

**Simultaneous choice of flags.** For each $U_i$ choose three
ordered bases for which a nonzero determinant of Section 4 exists
for each of these finitely many triples. Each condition contains
a dense open set of ordered bases since the corresponding
coefficient is positive. G and the rectangle width may change
when clearing denominators. Inequality (7), after cancelling
the width term and undoing the scaling, uses the same jump sets
for all these tests.

Interleave the three lists on the direct sum according to T,
preserving each internal ordering and using any consistent order
at ties. Take an incidence plane with jumps no later than
$P_1,P_2,P_3$. The torus scaling the different summands preserves
all three flags. Take the limit of the plane under a one-parameter
subgroup with distinct weights on the summands. In the projective
Grassmannian the limit exists, still satisfies the closed incidence
conditions and splits as $\bigoplus_i S_i$. Its jumps are the
interleaved jumps for the $S_i$.

For these jumps the total left side of (7) is at least $\ell w$
because earlier jumps in decreasing lists cannot decrease it.
But (7) applied separately in the smaller triples bounds the
sum above by $\sum_i w\dim S_i=\ell w$. Equality follows.
In each list every jump thus has the same row value as its
prescribed jump, since all individual discrepancies are
nonnegative. This gives exactly the row multisets of B. Equality
also holds in (7) for each $S_i$.

In one such triple, let b count how many jumps of each length
occur on each side, returning to the original output ordering.
The signed sum of their row lengths vanishes by equality. On
every perturbation just constructed the signed sum is at most
zero by (7). Using the two signs proves that its differential
vanishes on (9). Hence b is proportional to the whole vector
of multiplicities, with a single scalar for the three sides.
The output has no zero rows, so the scalar is
$\dim S_i/\mathrm{rank}(U_i)$, where rank here is its number of
output rows. The padded zeros of the two inputs have that same
fraction because all three lists of jumps have size $\dim S_i$.
This proves the claim.

**A proper fraction gives only smooth factors.** Suppose that the
fraction is strictly between zero and one. Divide the multiplicities
of all lengths in $U_i$, including input zeros, by their common
greatest divisor m. Denote the resulting triple by C. By integrality
and coprimality the two pieces are p copies and $m-p$ copies of C
in row multiset union, with $0 < p < m$. The triple C is supported.
Indeed after transposition the partitions of $U_i$ are m times
those of C, so the homogeneous Horn criterion applies. All positive
repetitions are supported by row union.

Doing this in every smaller triple shows that A and B contain
the same C with supported remainders whenever such a proper
fraction occurs. By (6) and (1), $c_C=1$. Fulton's multiplicity-one
theorem applied after transposition gives multiplicity one for
every repetition, including $U_i$. We use Knutson, Tao and Woodward,
[*The honeycomb model of GL(n) tensor products II*, v2, Section 6.1,
p. 26](https://arxiv.org/pdf/math/0107011#page=26).
By [the smoothness theorem](../stanley_8_5/smoothness_and_8_5.md)
all those germs are smooth of twice their output sizes. Thus
subdividing $U_i$ into its two designated pieces preserves
the sum of tangent dimensions in (5).

**Regrouping.** After these subdivisions, form A from its assigned
pieces and B from the rest. Applying (3) to each regrouping and
then (5) gives

```math
 e(T)\ \ge\ e(A)+e(B)\ \ge\ \sum_i e(U_i)=e(T).
```

The lemma of Section 2 then constructs the Hamiltonian for
the prescribed path (2). This proves the germ assertion.

## 6. The torus of the plane

The germ map from Section 2 is equivariant for scaling x.
The disjoint-support product identification is also equivariant
for this scaling, which fixes both centres. Passing to associated
graded rings gives an x-equivariant linear isomorphism on tangent
spaces taking the scheme cone to the product cone. Indeed the
tangent cone of a product over the ground field is the product
of the tangent cones, by the total maximal-ideal filtration.

In the linear automorphism group of the product cone, let $T_x$
denote horizontal scaling. Let $Y_0$ denote vertical scaling
transported from T and $Y_1$ ordinary vertical scaling on the
two factors in their centred coordinates. Both are cocharacters
of the centralizer of $T_x$. This is a linear algebraic group.
The stabilizer of the homogeneous ideal is closed, as can be seen
by imposing preservation of its finite-dimensional homogeneous
pieces through the largest generator degree.

The images of $Y_0$ and $Y_1$ lie in the identity component of
the centralizer. By conjugacy of maximal tori there, choose g
centralizing $T_x$ such that $gY_0g^{-1}$ and $Y_1$ lie in a
common torus. We use Milne, [*Algebraic Groups*, 2022 online
edition, Theorem 17.10, PDF p. 366](https://www.jmilne.org/math/Books/iAG2022.pdf#page=366).
Composing the cone isomorphism with g, take

$$ \gamma(z):=gY_0(z)g^{-1}Y_1(z)^{-1}. $$

This is a cocharacter commuting with the torus of the plane on the product.
Every linear cone automorphism preserves its space of translations,
so it descends to the quotient by the vertex. This gives exactly
the correction allowed in Statement 1.2. The argument proves
existence. It gives neither a canonical cocharacter nor a formula
for its individual weights. It makes no assertion that the GSG of
a product cone is the direct product of the two groups.
[The correction and coefficient formula](gktt_weights.md) constructs
the two cocharacters on the factors and accounts for the linear
equations in the Hilbert tangent product.

## 7. A tight Horn inequality which admits no separation

Use one-based indices in rank six and take

```math
 \begin{aligned}
 T&=((2,2,1,1),(2,2,1,1);(3,3,2,2,1,1)),
\\ I=J&=\{1,3,5\},\qquad K=\{2,4,6\},
\\ A=B&=((2,1),(2,1);(3,2,1)).
 \end{aligned}
```

The index partitions are $(2,1),(2,1),(3,2,1)$. Hence $h=2$.
The equality is $6=3+3$. Here $c_T=3$ and $c_A=c_B=2$.
For example, conjugating the two triples gives Kostka counts
with two-row shapes $(4,2)$ and $(2,1)$ and contents $(2,2,2)$
and $(1,1,1)$ respectively. Indeed the conjugate skew diagrams
consist of three disjoint rows of length two and one, respectively.
By Pieri the possible shapes after two strips in the first calculation
are $(4),(3,1),(2,2)$, each with a unique last strip. In the second
they are $(2),(1,1)$. In particular (1) fails.

The tangent dimensions are

$$ e(T)=45,\qquad e(A)=e(B)=22. $$

In the parent the difference is three columns of height two.
The [capacity-two presentation, Sections 1–2](../inprogress/macdonald_flow_polytope/chessboard_resolution.md#2-the-91-equations)
has three smooth parameters and 42 remaining
coordinates with quadratic initial equations. For the children
the Grassmannian cone has 20 tangent coordinates and two smooth
parameters, as in the KTT note, Section 1, example following
Proposition 1.3. Section 8 gives a separate exact calculation
of all three numbers by the subset equations.

In fact **no point with two or more distinct supports has this
germ**, even without any torus condition. For any nonempty local
output of size d the ambient Hilbert product has dimension $4d$.
The signed x and y trace equations vanish on the union and have
independent differentials. This follows by translating the output
alone in each plane direction, which gives nonzero diagonal
entries of magnitude d. Thus the tangent dimension is at most
$4d-2$. The disjoint product at r distinct supports has tangent
dimension at most $4|\lambda|-2r$. For $r\ge2$ the bound is 44.
A local isomorphism from the parent is impossible.

Notice the roles of the two multiplicities. The obstruction uses
a nonessential index of multiplicity two, with a parent of
multiplicity three. The theorem has no upper bound on the
multiplicity of the parent.

### Numerical factorization alone does not suffice

The positive Horn index in Section 1 matters even if (1) is known.
Use multiset union of rows and take

```math
 \begin{aligned}
 A&=((2,1),(2,1);(3,2,1)),
\\ B&=((2,1,1,1),(3,3,2,1);(4,4,3,2,1)),
\\ H&=((2,1,1),(3,2,1);(4,3,2,1)),
\\ T&=A\sqcup B=H\sqcup H.
 \end{aligned}
```

The ordinary coefficients satisfy $c_T=6=c_A c_B$ with $c_A=2$
and $c_B=3$. Indeed, after transposition the parent skew Schur
function for the second input is the product of four complete
functions of degree two. Its coefficient at $(6,2)$ is the Kostka
number for content $(2,2,2,2)$, equal to $10-4$ by Jacobi–Trudi.
For A and B the skew diagrams before transposition are vertical
strips in three and four occupied columns. In each the hook input
has second column of height one, giving multiplicity one less than
the number of occupied columns by the same two-row calculation.

The KTT tangent cones note, Theorem 2.3 and Remark 2.6, gives
$e(A)=22$, $e(B)=45$ and $e(H)=37$ after exchanging the inputs.
For a strip in p columns in this range the matrix factor has
$2p^2+2$ tangent coordinates and the smooth part has dimension
$2N-p^2-1$, where N is the output size. Thus (3) gives

$$ e(T)\ge 2e(H)=74>67=e(A)+e(B). $$

At rank eight all 1,024 index choices for the displayed A have
$h=0$. An exact computation confirms the index count and the ordinary
coefficients. The tangent obstruction here uses the written strip
theorem.

## 8. Exact checks

The tangent dimension of the union at a monomial triple was also computed exactly over
the rational numbers, from the linearized equations of the union in a monomial chart.

* The calculation gives 45 for the parent and 22 for each child in the example of
  Section 7. Of the 115 ordered proper supported row splittings of that parent, 86 have
  tangent dimensions with sum 24, 28 have sum 34 and one has sum 44.
* For output size at most nine there are 73 ordered triples with $c_T>1$. They have 242
  tight essential splittings at the rank of the output. Ordinary factorization and
  equality in (3) hold for all of them.

The Sage scripts use a criterion for membership in the union from separate work in
progress and are not in this repository. The proof in Sections 2–6 does not use these
calculations. It uses the scheme-theoretic union, the Horn equations, the determinant
sections, the factorization (1), and smoothness at multiplicity one, which Lean proves as
`UnionCorr.StanleySmooth.statementS_holds`.

## 9. A proof without the numerical theorem

**Written proof, 29 December 2026, not formalized in Lean.** For
$h=1$ Sections 1–5 use the theorem of King, Tollu and Toumazet as an
input. By (1) the triples A and B are supported, and in Section 5
a common summand C has $c_C=1$. This section proves both facts
directly with the determinants of Section 4. The Lean proof of
Geometric KTT uses the numerical theorem, which Lean proves with no
admitted result.

**Proposition.** Let $c_T>0$ and let a tight Horn inequality of index
$h>0$ select A and B as in Section 1.

* **(a)** The coefficients $c_A$ and $c_B$ are positive, and
  $c_T\le c_A c_B$.
* **(b)** Let $h=1$, $A=C\sqcup A_0$ and $B=C\sqcup B_0$, with C and the
  two remainders supported as in Section 4. Then $c_C=1$.
* **(c)** If $h=1$, then $c_T=c_A c_B$.

Geometric KTT needs only the support of A and B and part (b). Part (c)
is the theorem of King, Tollu and Toumazet, proved here for
comparison.

### Support and the inequality

We use the notation of Section 4 and regard F as a triple of n by n
matrices whose columns are the ordered bases, and G as a triple of w
by w matrices. Then $\Theta_T$ is a polynomial in the entries of F and
G. For a triple F of invertible matrices, a **plane for F** is an
$\ell$-dimensional subspace S whose jump sets in the three flags are
exactly $P_1,P_2,P_3$. Choose a basis of S. Let $F_S$ be a triple of ordered
bases of S given by jump vectors, written in this basis, and let $F^S$
be the bases of the quotient by S given by the other columns. Another
choice of the basis or of the jump vectors multiplies
$\Theta_B(F_S,\cdot)$ by a nonzero constant, by the first observation in
Section 4. The calculation which shows that (8) is injective gives

```math
 \Theta_T(F,G)=a\,\Theta_B(F_S,G)\,\Theta_A(F^S,G),\qquad a\ne0,
 \qquad\text{(10)}
```

where a depends on F and the choices but not on G. This holds for every
F which has a plane S, since the calculation uses only tightness and the
jump sets of S. It does not use that A and B are supported.

**Proof of (a).** Generic flags have a plane, because $h>0$. The left
side of (10) is nonzero for generic F and G, because $c_T>0$. So
$\Theta_A$ and $\Theta_B$ are not zero, and $c_A$ and $c_B$ are positive.
Injectivity of (8) gives the inequality. ∎

### The factorization at index one

Let $h=1$. For $j=1,2,3$ let $R_j$ be the group of invertible block upper
triangular n by n matrices whose diagonal blocks correspond to the
groups of equal entries of the list $d^j$ of T. For g in $GL_n$ and $p_j$ in
$R_j$,

```math
 \Theta_T(gFp,G)=\det(g)^w\,\prod_{j,b}\det(p_{j,b})^{d^j_b}\,\Theta_T(F,G),
 \qquad\text{(11)}
```

where b runs over the diagonal blocks and $d^j_b$ is the entry of the list
on the block. Indeed the substitution $M\mapsto Mg$ on $\mathrm{Hom}(V,Q)$ has
determinant $\det(g)^w$. The q-th covector of $G^j$ tests the columns with
$d^j_i\ge q$, which form an initial union of blocks. For each q the
matrix $p_j$ therefore contributes the product of $\det(p_{j,b})$ over
these blocks, and the product over q gives the exponents $d^j_b$.

**Lemma 1.** There are polynomials $\Phi_A$ and $\Phi_B$ in F and G with
$\Theta_T=\Phi_A\Phi_B$ and the following property. Let F be a triple of
invertible matrices for which $\Theta_T(F,\cdot)$ is not zero, and let S be a
plane for F. Then $\Phi_B(F,\cdot)$ is a nonzero multiple of
$\Theta_B(F_S,\cdot)$.

**Proof.** Let Z be the variety of pairs (S, F) for which S is a plane
for F. The group $GL_n$ acts transitively on the subspaces S. For fixed S
the condition on each matrix of F describes one orbit of the product
of the stabilizer of S and the upper triangular group, which is
connected. So Z is irreducible. By Kleiman's transversality theorem
([*The transversality of a general
translate*](https://www.numdam.org/item/CM_1974__28_3_287_0/),
Compositio Math. 28 (1974), 287–297) the closed Schubert intersection
for a generic F has exactly h points, all with the prescribed jump
sets. Since $h=1$, a generic F has exactly one plane S(F). The
projection from Z to the triples F is dominant and injective over a
dense open set. In characteristic zero it is
therefore birational, and S(F) is a rational function of F.

Choose a basis of S(F) and jump vectors with coordinates in the field
ℂ(F) of rational functions in the entries of F. Then (10) is an identity
in the polynomial ring over ℂ(F) in the entries of G. Multiply
$\Theta_B(F_{S(F)},G)$ by a rational function of F so that it becomes a
polynomial $\Phi_B$ in F and G whose coefficients, as a polynomial in
G, have no common factor. By Gauss's lemma $\Phi_B$ divides $\Theta_T$ in the
polynomial ring ℂ[F, G]. Put $\Phi_A:=\Theta_T/\Phi_B$.

The property holds for F in a dense open set $M_1$, on which S(F) is the
only plane, the chosen vectors are regular and still form a basis of
S(F) and jump vectors, and the rational function used to define $\Phi_B$
is regular and nonzero. Let $Z'$ be the open subset of Z on which
$\Theta_T(F,\cdot)$ is not zero. On $Z'$ the polynomials
$\Phi_B(F,\cdot)$ and $\Theta_B(F_S,\cdot)$ in G are not zero, and jump
vectors can be chosen regular locally, because the jump sets are
constant on Z. Other choices change $\Theta_B(F_S,\cdot)$ only by a nonzero
constant. So both polynomials define morphisms from $Z'$ to the
projective space of polynomials in G of bounded degree. The two
morphisms agree where F lies in $M_1$. This is a nonempty open subset of
the irreducible variety $Z'$, because $M_1$ and the set of F with
$\Theta_T(F,\cdot)$ not zero are both dense and open. So they agree
on $Z'$. ∎

The last step matters below. The lemma is applied to flags which are
split along S. These are special and may have further planes.

**Lemma 2.** For g in $GL_n$ and $p_j$ in $R_j$,

$$ \Phi_B(gFp,G)=\chi(g,p)\Phi_B(F,G), $$

where χ does not depend on F or G. The same holds for $\Phi_A$ with
another character.

**Proof.** The group of all (g, p) is connected, and by (11) it preserves
$\Theta_T$ up to scalars. So it permutes the finitely many irreducible
factors of $\Theta_T$, taken up to scalars. The action on polynomials of
bounded degree is algebraic, so the stabilizer of each factor is a
closed subgroup of finite index. In a connected group it is the whole
group. Hence the group preserves every divisor of $\Theta_T$ up to
scalars. ∎

### A common summand has multiplicity one

**Proof of (b).** Let r be the rank of C, and choose positions for the
rows of C in B and in A. For triples x and $x'$ of r by r matrices,
interleave x with fixed generic bases $v_B$ for $B_0$, and $x'$ with fixed
generic bases $v_A$ for $A_0$. Interleaving the results as in (8) gives a
triple $F(x,x')$, which is split along S, the span of the vectors for
B. By the second observation in Section 4, for generic x and $x'$,

```math
 \Theta_T(F(x,x'),G)=\pm\,\Theta_C(x,G)\,\Theta_{B_0}(v_B,G)\,
 \Theta_C(x',G)\,\Theta_{A_0}(v_A,G)
```

is a nonzero polynomial in G. Lemma 1 with the plane S shows that
$\Phi_B(F(x,x'),\cdot)$ is a nonzero multiple of

$$ \Theta_C(x,\cdot)\Theta_{B_0}(v_B,\cdot). \qquad\text{(12)} $$

In flag j the i-th columns of x and $x'$ stand at two positions of T with
the same entry of $d^j$, namely the i-th entry of the list of C. Let $p_j$ be
the permutation matrix that exchanges these positions for every i.
It lies in $R_j$. Let g exchange the two copies of the r-dimensional
space. Then

$$ F(x',x)=gF(x,x')p. $$

By Lemma 2 the polynomials $\Phi_B(F(x,x'),\cdot)$ and
$\Phi_B(F(x',x),\cdot)$ are proportional. Use (12), and (12) with x and $x'$
exchanged, and divide by $\Theta_{B_0}(v_B,\cdot)$. So $\Theta_C(x,\cdot)$ and
$\Theta_C(x',\cdot)$ are proportional for generic x and $x'$. Fix one generic
$x'$. Then $\Theta_C(x,\cdot)$ lies on one line for x in a dense set, and
hence for all x. The functions $\Theta_C(x,\cdot)$, for all x, span a space
of the same dimension as the functions $\Theta_C(\cdot,G)$, for all G. By
Section 4 this dimension is $c_C$. So $c_C\le1$, and $c_C=1$ since C is
supported. ∎

### The product formula

**Proof of (c).** For G and $G'$ consider the polynomial in F

$$ f_{G,G'}(F):=\Phi_A(F,G)\Phi_B(F,G'). $$

By Lemma 2 it satisfies the transformation law of $\Theta_T$ in (11),
because the product of the characters of $\Phi_A$ and $\Phi_B$ is the
character of $\Theta_T$. A polynomial in F which satisfies (11) for all g
and all upper triangular p is an invariant section as in Section 4.
The determinants span the space of these sections, so $f_{G,G'}$ lies in
$H_T$.

Let F be interleaved from generic bases $y_B$ and $y_A$. By Lemma 1 there is
a nonzero u with $\Phi_B(F,\cdot)=u\Theta_B(y_B,\cdot)$. It can depend on
$y_B$ and $y_A$ but not on G. Dividing the product formula in (8) by
$\Phi_B$ gives $\Phi_A(F,\cdot)=\pm u^{-1}\Theta_A(y_A,\cdot)$. In $f_{G,G'}$ the
factors u and $u^{-1}$ cancel. So the restriction (8) takes

$$ f_{G,G'}\longmapsto\pm\Theta_B(\cdot,G')\otimes\Theta_A(\cdot,G). $$

Since G and $G'$ are independent, these elements span the tensor product
$H_B\otimes H_A$. So (8) is onto, and (a) gives $c_T=c_A c_B$. ∎

In (8) both factors use the same G. The polynomials $\Phi_A$ and $\Phi_B$ make
it possible to use two different ones.

### Consequences for Geometric KTT

For $h=1$ replace the two uses of (1). Section 2 needs A and B to be
supported, which is part of (a). In Section 5, when a triple $U_i$ is
divided by a proper fraction, C is a common summand of A and B with
supported remainders, and (b) gives $c_C=1$. The rest of the proof is
unchanged. It still uses the support theorem, the Horn criterion,
Fulton's multiplicity-one theorem and smoothness at multiplicity one.
The Lean proofs of these four theorems do not depend on the numerical
theorem. Parts (a)–(c) use none of the four. They use Kleiman's theorem
and the results of Belkale and Fulton quoted in Section 4.

The hypothesis $h=1$ cannot be weakened to $h>0$ in (b) or (c). In the
example at the beginning of Section 7 one has $h=2$, $A=B$, $c_A=2$ and
$c_T=3$. There $C=A$ is a common summand with empty remainders.

### Relation to the literature

Part (c) was proved earlier in the following papers. The remark below
concerns one step of the second proof.

* King, Tollu and Toumazet, Theorem 1.4, cited in Section 1.
* Derksen and Weyman, [*The combinatorics of quiver
  representations*](https://doi.org/10.5802/aif.2636), Ann. Inst.
  Fourier 61 (2011), Theorem 7.14, pp. 1123–1124, with semi-invariants
  of quivers.
* Roth, [*Reduction rules for Littlewood–Richardson
  coefficients*](https://arxiv.org/abs/1004.5133v1),
  arXiv:1004.5133v1, Theorem 3.1.1, pp. 10–14, for all semisimple
  groups. Step 1 of that proof also uses that a map of degree one is
  birational. Corollary 3.1.7, p. 14, gives the inequality of (a) for
  every nonzero index.

According to its abstract, Ressayre, [*Reductions for branching
coefficients*](https://arxiv.org/abs/1102.0196v2), arXiv:1102.0196v2,
gives a reduction rule for every regular face of the cone of a branching
problem and generalizes results of Brion, Derksen–Weyman and Roth. We
have not read this paper.

The passages of Derksen and Weyman and of Roth were read on
29 December 2026. We did not find the factorization in Lemma 1 there,
or part (b) for an arbitrary common summand C. For a summand C which is
stable in the sense of the following remark, (b) follows from a result
in the article of Derksen and Weyman cited there. We have not made a
wider search.

**Remark on the proof of Derksen and Weyman.** For dimension vectors α
and β they write $α\circ β$ for the dimension of the space of
semi-invariants of weight $⟨α,\cdot⟩$ on the representations of
dimension β (Definition 2.5). It is 0 if $⟨α,β⟩\ne 0$. If it is not 0,
it is the number of α-dimensional subrepresentations of a general
representation of dimension $α+β$ (Theorem 2.10). The proof of
Theorem 7.14 takes the σ-stable decompositions of dimension vectors
$β_1$ and $β_2$ with $β_1\circ β_2=1$. It states on p. 1124 that their
stable summands $γ_i$ and $δ_j$ form disjoint sets, because
$γ_i\circ δ_j=1$ for all i and j. Both statements can fail when equal
rows of T are divided between A and B.

For example, take $T=((1,1,0),(0,0,0);(1,1,0))$ and select rows
2, 3 of μ, rows 1, 2 of ν and rows 2, 3 of λ. Then $h=1$,
$A=((1,0),(0,0);(1,0))$ and $B=((1),(0);(1))$. The quiver has arms
$x_1\to x_2\to c$, $y_1\to y_2\to c$ and $z_1\to z_2\to c$, and
$β_1+β_2$ is 1, 2, 3 along each arm. The vector $β_1$, which belongs
to B, is 1 at $x_1$, $x_2$ and c and 0 at the other vertices. The
weight σ is 1 at $x_2$ and $z_1$, −1 at c and 0 at the other vertices.
Let κ be the dimension vector which is 1 at $x_2$ and c, and let $κ'$
be 1 at $z_1$, $z_2$ and c. Both are σ-stable. Write $ε_v$ for the
simple dimension vector at a vertex v. The σ-stable decompositions, in
which the coefficient 2 means a summand that occurs twice, are

```math
 β_1=κ\dotplus ε_{x_1},\qquad
 β_2=κ\dotplus κ'\dotplus ε_{y_1}\dotplus 2\cdot ε_{y_2}\dotplus ε_{z_2}.
```

So κ occurs in both. Since $⟨κ,κ⟩=1$, $κ\circ κ=0$. The arXiv version
(math/0608288v2, p. 47) has the same sentence.

The theorem itself holds, by the other two proofs and by (c). The
published article also contains what is needed at this step. The Claim
in the proof of Theorem 5.1, pp. 1101–1102, concerns the σ-stable
decompositions of the members of a Schur sequence. It says that an
imaginary stable summand occurs in only one of them. There σ lies in the
relative interior of a face, but the proof of the Claim does not use
this, so it applies to $β_1$ and $β_2$. Hence a stable summand γ which occurs in both
decompositions is a real Schur root, and the representations of
dimension γ have a dense orbit (Lemma 2.15). So the space of their
semi-invariants of weight σ has dimension at most one, as in the proof
of Lemma 4.2. It is not zero, because γ is σ-semistable. Therefore all
its symmetric powers have dimension one. Theorem 3.16, which describes
the semi-invariants by symmetric powers, then gives the same product as
for disjoint sets. We did not find the Claim in the arXiv version.

When γ corresponds to a common summand C as in (b),
the dimension of this space is $c_C$, and (b) gives another proof that
it is one.
