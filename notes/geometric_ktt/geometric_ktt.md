# Geometric KTT

**Lean proof, with seven cited published results** ([listed below](#the-cited-results)).
King, Tollu and Toumazet (KTT) proved that a Littlewood–Richardson coefficient is a product of two
smaller ones when an essential Horn inequality is an equality. Geometric KTT is the corresponding
statement for the tangent cones of the union correspondence. R. Mickler stated it as Statement 1.2
of an unpublished note of 8 December 2026 (`ktt_tangent_cones_note.tex`, pp. 1–3).

This is the main note. Two supporting notes give the written arguments:

- [Hamiltonian separation](horn_separation.md): the proof, two examples that show why its
  hypotheses are needed, and an argument that does not use the theorem of King, Tollu and Toumazet.
- [The correction and the Macdonald coefficient](gktt_weights.md): the correction to the vertical
  scaling, the formula for the coefficient, and worked examples.

## The theorem

Let $T=(\mu,\nu;\lambda)$ be a triple of partitions with $|\lambda|=|\mu|+|\nu|$. Write $c_T$ for
its Schur coefficient, $I_T$ for the corresponding monomial point, $𝔏$ for the union correspondence
and $\mathrm{TC}_T$ for the tangent cone of $𝔏$ at $I_T$, as a scheme. Choose sets I, J and K of
rows of μ, ν and λ. Let A be the triple formed by the chosen rows and B the triple formed by the
remaining rows. Assume two conditions.

- The chosen rows of μ and ν have the same total length as the chosen rows of λ.
- The sets I, J and K have the same number of elements, and the Schur coefficient of
  $(p(I),p(J);p(K))$ is one. Here $p(I)$ is the partition with parts $i_a-a$, where
  $i_0 < i_1 < \cdots$ are the elements of I and rows are numbered from 0.

Together they say that an essential Horn inequality of T is an equality. We call T the parent and A
and B its children. The torus of the plane scales the two coordinates x and y. We call these the
horizontal and the vertical scaling. The weight of a coordinate is a pair (horizontal, vertical).

**Geometric KTT.**

- (a) $I_T$ lies on $𝔏$ if and only if $I_A$ and $I_B$ lie on the union correspondences of A and B.
- (b) In that case a linear isomorphism of tangent spaces identifies the cones,

$$ \mathrm{TC}_T\cong\mathrm{TC}_A\times\mathrm{TC}_B. $$

- (c) The torus of the plane acts on the cones by a horizontal and a vertical scaling. The two cones
  have common linear coordinates in which the horizontal scalings agree. The vertical scalings
  differ there by a one-parameter group that preserves the cone and commutes with both.

The Schur coefficients of T, A and B may be larger than one. The Lean theorem is
[`UnionCorr.KTT.kttStatement_holds`](../../StanleyConj/GenKTTTheorem.lean), which proves
[`KTTStatement`](../../StanleyConj/GenKTT.lean).

**Example.** Let $T=((2,1,1),(2,1,1);(3,2,2,1))$. Choose the row numbered 1 in each input and the
row numbered 2 in the output. Then $A=((1),(1);(2))$ and $B=((2,1),(2,1);(3,2,1))$. Here $c_A=1$,
so $\mathrm{TC}_A$ is a linear space of dimension 4, and $c_T=c_B=2$. The cone $\mathrm{TC}_T$ is the
product of $\mathrm{TC}_B$ and this linear space. The heights of the output columns are 1, 1 in A and
3, 2, 1 in B. Therefore $\Delta=5$ in the formula below. The [second supporting
note](gktt_weights.md#the-six-upward-and-six-downward-shifts) computes the correction.

**The equivariant Geometric KTT product.** The isomorphism extends to the ambient tangent spaces of
the Hilbert schemes, with a separate correction $\gamma_A$ and $\gamma_B$ on each factor
([`geometricKTT_holds`](../../StanleyConj/GenKTTAmbientTheorem.lean)). Write $a_j$ and $b_j$ for
the heights of column j in the output diagrams of A and B. The equivariant Macdonald coefficients
of the three triples then satisfy

```math
G_T(q,t;\zeta)=t^{\Delta}\,G_A\big(q,t;\gamma_A(t^{-1})\zeta_A\big)\,
 G_B\big(q,t;\gamma_B(t^{-1})\zeta_B\big),\qquad \Delta:=\sum_j a_j b_j,
```

where $\zeta_A$ and $\zeta_B$ are independent elements of the tori acting on the two factors and
$\zeta$ is the pair. At $\zeta=1$ the left side is the Macdonald coefficient $G_T(q,t)$. The
right side then uses the equivariant coefficients of A and B at the corrections, and not their
ordinary Macdonald coefficients. The Lean theorem is
[`equivariantMacdonald_factorization`](../../StanleyConj/GenKTTMacdonald.lean).

**The refined equivariant Geometric KTT product.** The isomorphism is linear, so it also respects the
dilation of the cones. Let u be the parameter of the dilation and put $t=su$. The refined equivariant
Macdonald coefficient $G_T(q,s,u;\zeta)$ has u as a further variable. A weight with horizontal degree
i, vertical degree j and dilation degree d now has the value

$$ q^i(su)^{-j}u^d, $$

and the signed monomial in the definition of the coefficient is taken at $t=su$. The product is

```math
\begin{aligned}
G_T(q,s,u;\zeta)={}&(su)^{\Delta}\,G_A\big(q,s,u;\gamma_A((su)^{-1})\zeta_A\big)
\\ &\cdot G_B\big(q,s,u;\gamma_B((su)^{-1})\zeta_B\big)
\end{aligned}
```

for all nonzero elements q, s and u of any field and all independent $\zeta_A$ and $\zeta_B$. The
coordinates are chosen before these parameters. At $u=1$ this is the equivariant product. The Lean
theorem is
[`scaledEquivariantMacdonald_factorization`](../../StanleyConj/GenKTTScaled.lean). Neither formula
asserts that the coefficients are nonnegative.

Here u is the ordinary dilation of the cones of T, A and B. The results for hook inputs also use
dilation variables. In general these are defined differently, in
[the equivariant expansion](../hook_family/refined_equivariant.md#which-characters-are-allowed) by
weights on the matrix entries and in [its companion](../hook_family/scaled_dilation.md) after cutting
the germ by two further equations. The product above does not apply to them directly.

## Geometric KTT implies the numerical theorem

The theorem of King, Tollu and Toumazet follows from Geometric KTT. In Lean,
[`GeometricKTT.lrCoeff_factorization`](../../StanleyConj/GenKTTNumerical.lean) assumes the
statement of Geometric KTT and concludes

$$ c_T=c_A c_B $$

at every essential Horn equality, also when $c_T=0$. More generally, let T, A and B be any three
triples with $|\lambda|=|\mu|+|\nu|$ for each. If they have simultaneous coordinates as in the ambient
form of the theorem, then $c_T=c_A c_B$
([`SplitCoordinates.lrCoeff_eq_mul`](../../StanleyConj/GenKTTNumerical.lean)). This version has no
Horn condition.

**The argument.** Let $\varepsilon_1$ and $\varepsilon_2$ be the characters of the horizontal and
the vertical scaling and $\sigma$ the character of the dilations. The equivariant class of
$\mathrm{TC}_T$ in the ambient tangent space is a polynomial in these three. Put
$\varepsilon_1=2$, $\varepsilon_2=0$ and $\sigma=-1$. Then
$\varepsilon_1+\varepsilon_2+2\sigma=0$, and the class of the cone has the value

$$ (-1)^{|\lambda|}c_T\Pi_T,\qquad \Pi_T:=\prod_b(2a(b)+1), $$

where b runs over the boxes of μ, ν and λ, and a(b) is the arm of b in its partition. This follows from
the [theorem on Stanley sums](../stanley_sums/degeneration.md#consequences). The value depends only on
the horizontal weights and the dilation, because $\varepsilon_2=0$. Geometric KTT says that these
agree for T and for A and B together. The class of a product of cones is the product of the classes,
so

$$ c_T\Pi_T=c_A c_B\Pi_A\Pi_B. $$

The signs agree because $|\lambda|$ is the sum of the output sizes of A and B. It remains to compare
the products. The horizontal weights of the ambient space of T are $a(b)+1$ and $-a(b)$ for the boxes
b. If h is one of them, then $2h-1$ is $2a(b)+1$ or its negative. The product of the numbers $2h-1$
over all coordinates is therefore $\Pi_T^2$ up to sign. The coordinates of T are those of A and B
together, so $\Pi_T=\Pi_A\Pi_B$ and $c_T=c_A c_B$.

**Example.** In the example above, $\Pi_T=3\cdot 3\cdot 135=1215$, $\Pi_A=3$ and
$\Pi_B=3\cdot 3\cdot 45=405$. Both sides of the identity are 2430, with $c_T=c_B=2$ and $c_A=1$.

**What this shows.** The argument uses Theorems 1 and 2 of Haiman and no other admitted result. It
does not use hives or the Lean proof of the numerical theorem. However, our proof of Geometric KTT
in Lean uses the numerical theorem in steps 1 and 3 below. So this section shows that the geometric
statement contains the numerical one. In Lean it is not an independent proof of the numerical theorem.
The [supporting note](horn_separation.md#9-a-proof-without-the-numerical-theorem) gives a written
argument for steps 1 and 3 that does not use the numerical theorem. It is not formalized.

## Outline of the proof

Call a triple U supported if $I_U$ lies on the union correspondence, and write $e(U)$ for the
dimension of the tangent space of the correspondence at $I_U$.

1. **Support.** A triple is supported exactly when its Schur coefficient is positive. The row union
   of two supported triples is supported, for any choice of rows. For an essential split of a
   supported T, the theorem of King, Tollu and Toumazet shows that A and B are supported. This is (a).
2. **A separated point.** Translate the part of $I_T$ that belongs to A vertically by s, and call the
   resulting point $P_s$. For $s\ne0$ the two parts have different supports, so near $P_s$ the
   correspondence is the product of those of A and B. As s tends to 0, $P_s$ tends to $I_T$. Therefore
   $e(T)\ge e(A)+e(B)$.
3. **Equality at an essential split.** Hamiltonian fields separate $I_T$ into supported triples
   $U_i$ with $e(T)=\sum_i e(U_i)$, until every further tight Horn inequality selects the same
   fraction of the rows of every length. Determinant sections from Schubert calculus show that the
   rows of each $U_i$ can be divided between A and B. If both receive rows of $U_i$, the two parts
   are repetitions of one triple with Schur coefficient one. The correspondence is smooth there,
   and the tangent dimensions add. Regrouping gives $e(A)+e(B)\ge e(T)$.
4. **Transport along the path.** When equality holds, one polynomial in the ideal of the
   correspondence has a Hamiltonian field whose velocity is that of $P_s$ along the whole path. Its
   exponential on finite neighborhoods identifies the tangent cones at $I_T$ and $P_1$. The cone at
   $P_1$ is the product, which gives (b).
5. **The vertical scaling.** The isomorphism respects the horizontal scaling. The two vertical
   scalings act on the space of linear forms of the cone. Conjugacy of maximal tori makes them
   commute, and their difference is the correction in (c).
6. **The coefficient.** The isomorphism extends to coordinates on the ambient tangent spaces of the
   Hilbert schemes. The K-polynomial of a product is the product of the K-polynomials. The factor
   $t^\Delta$ comes from the signed monomial that relates the K-polynomial to the coefficient.

The remaining sections follow these steps in Lean. Equation numbers refer to the
[written proof](horn_separation.md).

## The Lean results

Names below are in `UnionCorr.KTT` unless a longer name is given. In Lean a splitting
(`IsSplitting`) is a choice of rows satisfying the first condition of the theorem, and
`IsEssentialHorn` is the second. A split is tight and essential when both hold. Rows beyond the
length of a partition have length zero.

| Conclusion | Lean result | Scope |
| --- | --- | --- |
| Support of both children implies support of T | `splittingOnUnion` | Any row splitting, Proposition 1.3 (i) |
| Support of T is equivalent to support of both children | `onUnion_iff_of_isEssentialHorn` | All essential splits, Statement 1.2 (a) |
| Linear product of the scheme tangent cones | `coneProdIso_of_essential` | Every supported essential split, part (b) |
| Simultaneous ambient coordinates | `RowUnion.splitCoordinates` | A row union of supported size-matched children with additive tangent dimensions |
| Ambient Geometric KTT | `geometricKTT_holds` | Every supported essential split |
| Simultaneous ambient coordinates at any positive Horn index | `splitCoordinates_of_factorization` | T supported and $c_T=c_A c_B$ |
| $e(T)=\sum_i e(U_i)$ for the pieces of step 3 | `decompose_proportional_eq` | Positive output size, matching sizes and membership in the union |
| The Hamiltonian of step 4 | `RowUnion.hamiltonian_collision` | Supported children, nonempty moving output and equality in (3) |
| Division of the pieces between A and B, with the restriction maps | `flagAllocation_holds` | Positive Horn index, tightness, support of parent and children, and proportional selections on every piece of the given row decomposition |
| Equality in (3) | `tangentDim_split_of_essential` | Every supported essential split |
| Compatible maps on all finite neighborhoods | `jetTransport_of_essential` | Every supported essential split |
| Horizontal linear identification of the cones at the origin and disjoint point | `coneTransport_of_essential` | Every supported essential split |
| Linear product and twisted chart actions | `SplitCoordinates.coneProdIso` and `SplitCoordinates.twistedStableIso` | Given simultaneous coordinates and, for the twist, support of both children |
| Statement 1.2 | `kttStatement_holds` | All essential splits, parts (a)–(c) |
| $c_T=c_A c_B$ from the product of the cones | `SplitCoordinates.lrCoeff_eq_mul` | Any three triples of matching sizes with simultaneous coordinates |
| Geometric KTT implies the numerical theorem | `GeometricKTT.lrCoeff_factorization` | All essential splits, with the statement of Geometric KTT as hypothesis |
| Equivariant Geometric KTT product | `equivariantMacdonald_factorization` | Every supported essential split, with the Macdonald coefficient as a special case |
| Refined equivariant Geometric KTT product | `scaledEquivariantMacdonald_factorization` | Every supported essential split, nonzero q, s and u in any field |

The [support proof](../../StanleyConj/GenKTTSupport.lean) uses
the row-union inequality after transposing the diagrams. When both
children have positive coefficient the parent does too. At an
essential index, ordinary KTT factorization gives the other implication
and forces both children to have multiplicity one whenever the parent
does. The smoothness theorem then identifies the three cones with
linear spaces of dimensions twice their output sizes. This proves
part (b) in the multiplicity-one case. Dimensions alone do not identify the
horizontal torus representations in part (c).

## The geometric reduction

Write $e(T)$ for the Zariski tangent dimension of the union at its
monomial point, `Triple.tangentDim`. The main difficulty is that a
Hamiltonian found this way may split the rows differently from the prescribed
split. The goal is the equality

$$ e(T)=e(A)+e(B). $$

1. **Find a separated point.** A [`SeparationTest`](../../StanleyConj/GenKTTSeparation.lean)
   consists of a direction in the ambient Hilbert tangent product and
   a linear extension of its contraction with the signed symplectic
   form. The extension must be invariant under horizontal doubling
   and vanish on the single-support branch of `fixed_decomposition`.
   If the direction is outside the union tangent, a union equation
   detects it. The polynomial Hamiltonian construction and restriction
   to the horizontal fixed locus give a field on which the derivative
   of the test is nonzero. The field preserves the two ideals.
2. **Keep the tangent dimension.** In [`GenKTTIncidence`](../../StanleyConj/GenKTTIncidence.lean)
   we impose the tangent equations on as many vectors as there are
   dimensions at the origin. One determinant tests independence of
   the vectors. A second tests independence of the differentials
   of equations. Together they enforce the two opposite dimension
   bounds at the new point. `SeparationTest.split` gives a
   point with disjoint supports and the same tangent dimension as the origin.
   This argument does not construct an analytic flow along a specified path.
3. **Repeat on smaller outputs.** Étale lifting at disjoint supports
   gives the [upper bound](../../StanleyConj/GenKTTEtale.lean) by the
   sum of the two smaller tangent dimensions. The two lifted input
   velocities determine the output velocity. At one support point,
   [translation](../../StanleyConj/GenKTTTranslation.lean) back
   to the origin is injective on tangent vectors. Strong induction
   gives [`decompose_monomial`](../../StanleyConj/GenKTTDecomposition.lean).
   The pieces $U_i$ are supported, their column heights add on each
   diagram, and every test direction is tangent on each piece.

The [geometric lower bound](../../StanleyConj/GenKTTGeometricBound.lean)
applies to the same list. Combining the two inequalities gives (5)
as an equality in [`decompose_proportional_eq`](../../StanleyConj/GenKTTReduction.lean).

$$ e(T)=\sum_i e(U_i). $$

The relative input translation proves the size identity
`Triple.terminal.balanced`. Independent column motions give the
stronger conclusion of [Section 3](horn_separation.md#3-a-separating-hamiltonian-from-unequal-row-fractions).
At the output rank n of a terminal piece, fix any tight Horn index
of size k and positive index coefficient. For any of its three
diagrams $\rho$, write $a_{\rho j}$ for the number of selected rows
reaching column j. The theorem [`Triple.terminal.proportional`](../../StanleyConj/GenKTTProportion.lean)
gives

$$ n a_{\rho j}=k\rho'_j. $$

Subtracting consecutive equalities gives the same proportion for
each positive row length. The theorem `split_of_not_proportional`
therefore finds a separated point with the same tangent dimension
whenever a selection violates this equality. `decompose_proportional`
proves the assertion about every piece of the list at once. This
step allows an empty input. It does not require numerical KTT.

4. **Split a shared summand.** The [alternating-square argument](../../StanleyConj/GenKTTAlternating.lean)
   uses the injective restriction to the tensor product, the two
   surjections to the space for C, and invariance after exchanging
   the two copies of C. Given these maps and their dimensions,
   the image misses at least the dimension of the alternating square.

$$ c_{A}c_{B}-c_{T}\ge\binom{c_{C}}{2}. $$

At ordinary factorization, a supported common summand has coefficient
one. For a proper proportional split, [`GenKTTRepetition`](../../StanleyConj/GenKTTRepetition.lean)
constructs a common diagram triple by reducing the fraction and dividing
all column heights by the reduced denominator. The Horn criterion
gives support after division. Transposition, stretching and smoothness
give tangent dimension additivity for the repetitions.

5. **Regroup the pieces.** The [allocation](../../StanleyConj/GenKTTRegrouping.lean)
   places each piece entirely in A, entirely in B, or in both with
   a proper common fraction and the restriction maps just described.
   `Allocation.regroup` derives support and preservation of total
   tangent dimension. The lower bound (3) applied to A, B and T gives

$$ e(T)\ge e(A)+e(B)\ge\sum_i e(U_i)\ge e(T). $$

The [reduction](../../StanleyConj/GenKTTReduction.lean)
`tangentDim_split_of_factorization` works with a positive Horn index
and ordinary factorization. Essentiality supplies the latter
automatically.

## How the output term enters the Horn equation

Use zero-based columns. In each diagram let $f_\rho(d)$ be the sum
of the velocities of columns 0 through $d-1$, with $f_\rho(0)=0$.
Write $\sigma_\mu=\sigma_\nu=1$ and $\sigma_\lambda=-1$.
The velocity of column j is the consecutive difference $v_{\rho j}$.
Suppose the total velocities of the two inputs add to the output total:

```math
\sum_\rho \sigma_\rho \sum_j \rho'_j v_{\rho j}=0.
```

The [chart vector](../../StanleyConj/GenKTTColumn.lean) assigns
$f_\rho(d)$ to the horizontal predecessor of each border monomial
of abscissa exponent d. Its contraction with a tangent vector is
the trace of the ordinate matrix variation, weighting each diagonal
entry by its column velocity. The [translation formula](../../StanleyConj/GenKTTColumnTrace.lean)
makes the signed sum of these traces zero at every common vertical
translate. This gives [`tripleColumnTest`](../../StanleyConj/GenKTTColumnMotion.lean).

In the ring of dual numbers, with $\epsilon^2=0$, the monic row
polynomial for width w has the form

$$ X^w-\epsilon f_\rho(w)X^{w-1}. $$

The polynomial for a padded row is 1. With fixed monomial output,
[`nextCoeff_of_tight`](../../StanleyConj/GenKTTColumnOrder.lean)
gives zero for the sum of the next coefficients of the selected
input rows. This gives the comparison of columns between the two inputs.

For the moving output, associate a rectangle to each selected output
row. If the row has index r and width w, the rectangle has coordinates
$x,y$ with $x^w=y^{r+1}=0$. Each selected row has positive width.
In its own rectangle substitute

$$ x\longmapsto x+c,\qquad c:=\epsilon f_\lambda(w)/w. $$

Then $(x+c)^w=\epsilon f_\lambda(w)(x+c)^{w-1}$. The same relation
holds for a longer row below it since both sides vanish for that
width. Rows above r contribute zero by the ordinate relation.
[`column_output`](../../StanleyConj/GenKTTOutput.lean) proves
the normal form identity for every monomial. [Interpolation](../../StanleyConj/GenKTTInterpolation.lean)
therefore evaluates union equations on the translated rectangles.

Let P be the product of the selected input polynomials and let
$D:=\prod_j(X-c_j)^{w_j}$ over the selected output rows. By tightness
both have degree $m:=\sum_j w_j$ and reduce to $X^m$.
[The resolvent divisibility](../../StanleyConj/GenKTTShiftTests.lean)
uses the same Schur numerator as at the monomial output. The shifts
only change the abscissas in the denominator. Each shift annihilates
$P-D$. After canceling the monic shifted denominator, it also
annihilates the quotient. This lets [`shifted_order`](../../StanleyConj/GenKTTShiftOrder.lean)
use the ordinary last-box test on the difference, proving

$$ X^m\mid P-D. $$

Equating the next coefficients gives the signed identity on union
tangents in [`column_balance_of_union`](../../StanleyConj/GenKTTColumnBalance.lean).
On a terminal piece every velocity with matching totals is tangent,
so the selected velocities also have matching totals.

```math
\sum_\rho \sigma_\rho \sum_j a_{\rho j} v_{\rho j}=0.
```

Compare each column with the first output column. The latter has
height n and exactly k selected cells. Taking opposite contributions
to the signed total gives the displayed proportion for that column.
`Triple.terminal.proportionalRowSplit` identifies the selected
and complementary diagrams in `ProportionalRowSplit`.

## The disjoint point and the Hamiltonian

Let A and B be size-matched children whose monomial points belong to
their reduced unions. Suppose the rows of T are the multiset union of
their rows in all three diagrams. Translate A vertically by one unit
and keep B at the origin. [`RowUnion.centres`](../../StanleyConj/GenKTTDisjointPoint.lean)
constructs the resulting horizontally fixed point z. It uses the
[disjoint chart construction](../../StanleyConj/GenKTTCentres.lean)
also when a diagram is empty.

A vector in each child tangent gives a pair of points over the dual
numbers. [`JoinPoint.lift`](../../StanleyConj/GenKTTJoinPoint.lean)
joins them on all three diagrams at z. The graph equations make
the parent velocity unique and the [lift linear](../../StanleyConj/GenKTTJoinLinear.lean).
If the parent velocity vanishes, [both child velocities vanish](../../StanleyConj/GenKTTJoinInjective.lean).
In combination with the opposite étale bound, this gives
[`JoinPoint.tangentEquiv`](../../StanleyConj/GenKTTSymplecticJoin.lean).

Write $P_s$ for the curve obtained by vertical scaling of z.
The horizontal weight of each nonzero coordinate is zero, so its
vertical weight is positive. Hence the curve is polynomial even at
zero, where it gives the monomial point. The [curve calculation](../../StanleyConj/GenKTTCollisionPath.lean)
proves membership in the union for every s and gives

```math
\dim T_{P_s}𝔏=e(A)+e(B)\quad(s\ne0),\qquad
\dim T_{P_0}𝔏=e(T).
```

A Jacobian minor nonzero at zero remains nonzero at some nonzero
parameter. [Specialization](../../StanleyConj/GenKTTSpecialization.lean)
therefore gives (3). `RowUnion.geometric_bound` iterates the argument
for any finite list using only geometric membership and sizes.
`JoinPoint.constant_rank_iff` characterizes equality in (3) by
constant dimension over the whole curve.

### A single polynomial equation

Assume equality in (3) and positive output size for A. We proved
a stronger version of the differential identity in Section 2 of
[the written proof](horn_separation.md#2-a-criterion-for-a-prescribed-row-splitting).
The theorem [`RowUnion.hamiltonian_collision`](../../StanleyConj/GenKTTPathHamiltonian.lean)
produces a single polynomial H in the reduced union ideal with
weight (1,0). Write $\omega$ for the sum of the two input
trace forms minus the output form. For every complex s we have

$$ dH(P_s)=\omega(\dot P_s,-). $$

1. At parameter one, [the velocity](../../StanleyConj/GenKTTCollisionVelocity.lean)
   translates A and fixes B. The [simultaneous translation](../../StanleyConj/GenKTTTranslationPairing.lean)
   of A pairs to zero with its tangent by the abscissa trace
   equation. The three disjoint graphs are isotropic, so the signed
   forms add on related velocities. The tangent isomorphism above
   shows that the right side vanishes on the whole parent tangent.
2. [`tangent_transport`](../../StanleyConj/GenKTTTangentTransport.lean)
   gives a horizontal-equivariant linear isomorphism of the tangent
   at z with the tangent at zero. In matched bases each vector at
   zero is the lowest vertical component of the corresponding vector
   at z. Thus the [highest vertical part](../../StanleyConj/GenKTTConormalLeading.lean)
   of a covector annihilating the tangent at z annihilates the tangent
   at zero. It is the differential at zero of a union equation.
3. For the velocity covector, every nonzero entry has horizontal
   weight one and vertical weight at most zero. Let d be the
   largest vertical weight still to correct. Take the component of
   the equation of weight $(1,d)$. At z its differential [agrees
   in degree d](../../StanleyConj/GenKTTConormalWeight.lean) with
   the one at zero, and has no higher vertical degrees. Multiply
   by $u^{-d}$, where u is the [output ordinate trace](../../StanleyConj/GenKTTClock.lean)
   divided by the size of the moving output. Since $u(z)=1$ and
   the equation vanishes at z, the differential there is unchanged.
   The new equation has weight (1,0). Subtract its differential
   and continue over the finite set of lower degrees. This is
   [`VerticalConormal.lift`](../../StanleyConj/GenKTTHomogeneousLift.lean).
4. [Homogeneity](../../StanleyConj/GenKTTOrbitForm.lean) transports
   the identity to every nonzero parameter. Continuity gives it at
   zero. The normalized trace evaluates to s along the whole path.

## Allocation at the prescribed Horn index

[`flagAllocation_holds`](../../StanleyConj/GenKTTTangentSplit.lean)
proves the proposition `FlagAllocation`, the division of rows in step 3 of the outline. Both children are supported by ordinary
factorization when the parent is supported. The empty selection assigns
the whole list to B. Otherwise let a be the number of selected indices
and choose b large enough that all indices lie in the first $a+b$
positions and the complementary diagrams have at most b rows.

1. [The index calculation](../../StanleyConj/GenKTTHornIndex.lean)
   counts for each omitted label the selected labels after it. These are
   the row lengths of the transposed Horn partition. [Closed Schubert
   incidence](../../StanleyConj/GenKTTSchubert.lean) therefore supplies a
   b-plane in arbitrary row flags. Its jumps occur no later than the
   prescribed complementary jumps. Earlier jumps increase the selected
   column counts of the inputs. They decrease those of the output
   because the output order is reversed.
2. At a transverse pair of flags, [inequality (7)](../../StanleyConj/GenKTTFlagCount.lean)
   and size matching [force equality](../../StanleyConj/GenKTTTransverseColumns.lean)
   in every column. Equal rows can still have different labels.
   [Interleave the jumps](../../StanleyConj/GenKTTJumpInterleave.lean)
   and [adapt the three bases](../../StanleyConj/GenKTTAdapted.lean).
   This gives the same tests for nonvanishing as any other interleaving
   with the same child shapes. The [diagonal evaluations](../../StanleyConj/GenKTTFlagDiagonal.lean)
   prove injectivity using the [dimension upper bound](../../StanleyConj/GenKTTSectionBound.lean)
   for determinant sections. The [two restrictions and the flip identity](../../StanleyConj/GenKTTFlip.lean)
   give the required [common-summand maps](../../StanleyConj/GenKTTFlagIncidence.lean).
3. Independently choose [simultaneous flags](../../StanleyConj/GenKTTFlagLists.lean)
   for all terminal pieces, using both signs of each column perturbation.
   For the incidence plane of these flags take its intersection with the
   first block and projection to the remaining blocks. Repeat. The
   [local column counts](../../StanleyConj/GenKTTJumpColumns.lean) can
   move only in the same directions as in step 1. Summing (7) and
   using size matching forces equality in every column and on every
   [individual piece](../../StanleyConj/GenKTTFlagDominance.lean).
   Each proper cut is proportional. [The allocation](../../StanleyConj/GenKTTFlagAllocation.lean)
   assigns whole pieces at rank zero or full rank and uses the maps
   from step 2 for each proper cut.

## Transport of the scheme cone

The [polynomial field](../../StanleyConj/GenKTTSeparatingField.lean)
preserves the union ideal and has the prescribed velocity along
the whole curve. To construct it, solve the augmented symplectic system
up to a polynomial factor nonzero at the origin. Project the field to
bidegree $(0,-1)$. The factor on the curve becomes its value at zero,
so division by that scalar suffices. For an empty moving factor use
the zero field.

Let D be differentiation along this field, p a horizontally fixed
point, and m the exponent of the point ideal. The iterates of each
polynomial f [eventually vanish](../../StanleyConj/GenKTTJetNilpotent.lean)
modulo that power because repeated differentiation lowers the vertical
degree. The exponential below is therefore a finite sum in every jet
algebra, with a cutoff depending on f and m.

```math
 f\longmapsto\sum_{i\ge0}\frac{s^i}{i!}D^i f
 \pmod{𝔪_p^m}.
```

[Descent](../../StanleyConj/GenKTTJetDescend.lean) and the
[addition law](../../StanleyConj/GenKTTJetLaw.lean) give inverse
maps for opposite times. [`RowUnion.jetTransport`](../../StanleyConj/GenKTTJetTransport.lean)
identifies the images of the two union ideals at every order. These
maps commute with truncation and preserve horizontal weights.
Center the variables at each endpoint. Modulo quadratic terms the
two maps give inverse linear substitutions. For a lowest form of
degree d, [lifting to order at least d+1](../../StanleyConj/GenKTTJetCone.lean)
shows that the linear map preserves the cone equations. Apply this
in both directions. [`RowUnion.coneTransport`](../../StanleyConj/GenKTTConeTransport.lean)
gives the resulting linear change of the original chart variables.

## The scheme product

A tangent-space calculation at the disjoint point would give only the
linear equations. To recover the whole cone, use a complex algebra with
a residue map to ℂ whose kernel is nilpotent. The [joining and splitting
maps](../../StanleyConj/GenKTTDisjointGraph.lean) are inverse on
families over every such algebra. The lifted graph imposes the union
equations scheme-theoretically. At the level of ideals the product
construction uses disjoint supports in each of the three charts.

At order n test these maps on the [universal quotient](../../StanleyConj/GenKTTInfPoint.lean)
by the centered equations and all monomials of degree at least n.
Naturality under truncation gives the same linear substitution for
all orders at least two. A degree d lowest form can be tested at order
d+1. This proves that [the differentials](../../StanleyConj/GenKTTInfLinear.lean)
give inverse maps of cone rings. Taking lowest forms commutes with
[products in disjoint variables](../../StanleyConj/GenKTTProductInitial.lean).
Horizontal scaling preserves the graph, so
[`JoinPoint.horizontal`](../../StanleyConj/GenKTTDisjointHorizontal.lean)
chooses linear representatives of the required horizontal weight.

Compose transport to z, this identification at disjoint support and
translation of the moving child back to zero. The result is
[`RowUnion.horizontalProduct`](../../StanleyConj/GenKTTHorizontalProduct.lean).
Its hypotheses are row union, size matching and geometric support
of both children, and additivity of tangent dimension. This gives
part (b) without any group-theoretic input.

## The vertical twist

Let V be the span of the classes of the chart variables in the parent
cone ring. A horizontal isomorphism identifies V with the corresponding
space of the product. Work on V so that linear equations among the
variables cause no ambiguity. Write H for horizontal scaling and A and B
for the vertical scalings of the parent and the transported product.
The pairs (H,A) and (H,B) act diagonally on their own spanning families.

1. In GL(V) the subgroup generated by these actions is closed. Enlarge
   the two image tori to maximal tori in this subgroup and conjugate
   the second into the first. These are the [two published
   inputs](../../StanleyConj/GenKTTTori.lean) in this step.
2. A conjugating element g in that subgroup is a finite word in the
   original scalings and their inverses. Every letter commutes with H
   and acts on the entire cone ring. Thus the [lift of the inverse
   word](../../StanleyConj/GenKTTTorusLift.lean) is an algebra
   automorphism. It preserves horizontal weights on V.
3. Choose simultaneous eigenvectors x for the first torus. If x has
   horizontal and vertical weights r and s for the parent, its image
   under the inverse word has weights r and t for the second plane,
   for some integer t. [Weight projection](../../StanleyConj/GenKTTEigen.lean)
   gives homogeneous polynomial representatives even when several
   representatives define the same class.
4. Use one variable per generator and quotient by the kernel of
   evaluation at the x. The inverse word followed by the horizontal
   identification evaluates the same quotient in the product.
   The two gradings assign weights (r,s,1) and (r,t,1), where 1 is
   the degree of dilation. The common kernel is homogeneous for their
   difference. The [vertical correction](../../StanleyConj/GenKTTCommonPresentation.lean)
   is s minus t, with both stabilization dimensions zero.

The [result](../../StanleyConj/GenKTTTheorem.lean)
`kttTwistedEquivariance_holds` proves part (c). It does not determine
a unique conjugating element or a distinguished choice of weights.

## The stronger ambient comparison

[The ambient proof](../../StanleyConj/GenKTTAmbientTheorem.lean) uses
a choice of auxiliary vertical grading. It avoids the need to identify
the two summands of the transported symplectic generator.

1. Pass to any Hilbert tangent presentations P, Q and R of the
   parent and its two children. [Horizontal transport](../../StanleyConj/GenKTTAmbientHorizontal.lean)
   identifies the cone ring in P with the product ring in Q and R.
2. Let the vertical exponents of the variables in Q be $s_i$ and
   those in R be $t_j$. Choose an integer d outside the finite set
   of differences $s_i-t_j$. In R add d times the total degree to the
   vertical grading. Homogeneity of its ideal for both gradings makes
   this a valid torus action on the whole scheme. Even for isomorphic
   children, the horizontal and vertical weights of the linear terms
   then distinguish the two factors.
3. Apply conjugacy to the parent and this auxiliary product.
   A [homogeneous linear representative](../../StanleyConj/GenKTTAxisSeparation.lean)
   of vertical weight t can involve only variables of Q of exponent t
   or only variables of R of exponent $t-d$. No two variables of
   opposite types have the required shifted exponent. This identifies
   the original child weights on each representative. Choose an
   [independent spanning subset](../../StanleyConj/GenKTTPureForms.lean)
   and group its members according to their child. The origin belongs
   to each child cone, so setting the other variables to zero proves
   that the two lists are [bases on their respective factors](../../StanleyConj/GenKTTLinearFactors.lean).
4. In each of P, Q and R, [lift the basis](../../StanleyConj/GenKTTLiftBasis.lean)
   by linear forms of the required weights for the torus of the plane. Complete these
   forms to a basis with a homogeneous basis of the degree-one
   equations. This gives [new Hilbert tangent coordinates](../../StanleyConj/GenKTTAdaptedAmbient.lean).
   In each presentation the ideal is then the kernel of evaluation on
   the chosen generators, with the additional variables sent to zero.
5. For every row union, the [multiset of horizontal weights](../../StanleyConj/GenKTTAmbientCharacter.lean)
   of the full parent tangent space equals the sum of the corresponding
   child multisets. Indeed each row contributes its arm lengths in
   the two hook characters independently of its height. Cancel the
   matched basis vectors. The remaining [horizontal multiplicities](../../StanleyConj/GenKTTAmbientMatch.lean)
   agree and pair the extra linear equations.
6. The [kernel after this matching](../../StanleyConj/GenKTTAlignedKernel.lean)
   is the product ideal. The common generators agree by
   the ring isomorphism and the other variables evaluate to zero on
   both sides. The [product kernel calculation](../../StanleyConj/GenKTTProductKernel.lean)
   uses the tensor product of the quotient rings. No radicals enter
   this identification.

The proof gives existence of a simultaneous basis. It does not single
out the basis produced by the algorithm in Section 5 of
[the correction note](gktt_weights.md). On the symplectic side,
[`prodIdeal_quadric_hamiltonian_split`](../../StanleyConj/GenKTTHamiltonian.lean)
and `weightFiltration_prodMap` establish the separate linear algebra
steps given the Hamiltonian identity on the symplectic quotient.

## The coefficient

[The coefficient theorem](../../StanleyConj/GenKTTMacdonald.lean)
`equivariantMacdonald_factorization` uses the same presentation for
all character coefficients on the two independent joint lattices,
all substitutions from those lattices and every family of Macdonald
symmetric functions.
The construction does not claim that these tori are maximal. [`SplitCoordinates`](../../StanleyConj/GenKTTGrading.lean)
uses the tangent spaces of the three products of Hilbert schemes.
It requires a bijection of bases identifying the **scheme ideals**
and agreeing on horizontal weights. The ambient space includes
the directions cut out by linear equations. A product only in the
span of each cone would omit their Euler factors.

For a coordinate i in either child, let $b_i$ be its ordinary vertical
weight and $b'_i$ its weight transported from T. Put $r_i:=b'_i-b_i$.
The horizontal weight and total degree agree. Contracting the product
ideal to one side uses the origin of the other. This proves that
the transported action preserves the child scheme. Extracting the
two homogeneous components successively proves that their joint
grading, and hence the difference, preserves it too.
[`GenKTTAction`](../../StanleyConj/GenKTTAction.lean) constructs the
two corrections. [`GenKTTComparison`](../../StanleyConj/GenKTTComparison.lean)
gives the original twisted isomorphism with both stabilization
dimensions zero.

The [K-polynomial product](../../StanleyConj/GenKTTProduct.lean)
is convolution of characters. The [signed monomial](../../StanleyConj/GenKTTNormalization.lean)
has an extra factor $t^\Delta$. Each pair of output cells in the
same column but in different children contributes one to the leg sum
of T beyond the two child leg sums, and there are $\Delta=\sum_j a_jb_j$
such pairs. The [full identity](../../StanleyConj/GenKTTCoefficient.lean)
holds coefficientwise on every compatible character lattice, including
the dilation degree. Evaluating it gives the formula of
[the theorem](#the-theorem).

[`SplitCoordinates.eval_independent`](../../StanleyConj/GenKTTFactorization.lean)
uses separate substitutions for the children on the direct sum of
their two joint character lattices. The auxiliary elements may be set
to the identity. The corrections still contribute $t^{-r_i}$ in each
coordinate. Only the [comparison with symmetric functions](../../StanleyConj/GenKTTEvaluation.lean)
uses Claim K. The library name `macPair` denotes the norm-cleared
Macdonald coefficient here.

[`GenKTTScaled`](../../StanleyConj/GenKTTScaled.lean) keeps the dilation
degree. It writes the K-polynomial as an element of the group ring of
the lattice, where the product of characters is multiplication
(`Refinement.coneCharacter_split`), and evaluates at a torus element
over any field. The signed monomial at $t=su$ gives the factor
$(su)^\Delta$ (`scaledFactor_split`). On a coordinate with
$r_i=b'_i-b_i$ the correction contributes $(su)^{-r_i}$.
`scaledEquivariantMacdonald_one` identifies the value at $u=1$ with
the evaluation above.

## Dependencies of the main steps

The table lists the cited results on which each theorem depends, directly or through other
theorems, as reported by `#sorry_deps` from [`tools/SorryDeps.lean`](../../tools/SorryDeps.lean) on
29 December 2026. Apart from these results the proofs use only the standard axioms `propext`,
`Classical.choice` and `Quot.sound`. The [next section](#the-cited-results) gives the sources.

| Step | Theorems | Cited results |
| --- | --- | --- |
| Separation and the lower bound (3), given a point on the union | `column_balance_of_union`, `Triple.terminal.proportional`, `split_of_not_proportional`, `decompose_proportional_eq`, `RowUnion.geometric_bound` | none |
| The Hamiltonian and transport along the path, given equality in (3) | `RowUnion.hamiltonian_collision`, `RowUnion.separatingField`, `RowUnion.jetTransport`, `RowUnion.coneTransport` | none |
| The product of the cones, given equality in (3) | `RowUnion.coneProdIso`, `RowUnion.horizontalProduct` | none |
| The coefficient, given simultaneous coordinates | `SplitCoordinates.equivariantMacPair_split`, `SplitCoordinates.eval_independent`, `SplitCoordinates.scaled_split`, `SplitCoordinates.scaled_independent`, `scaledEquivariantMacdonald_one` | none |
| Comparison with the Macdonald coefficient | `SplitCoordinates.macPair_split`, `scaledEquivariantMacdonald_physical` | Haiman, Theorems 1 and 2, through Claim K |
| $c_T=c_A c_B$, given simultaneous coordinates or the statement of Geometric KTT | `SplitCoordinates.lrCoeff_eq_mul`, `GeometricKTT.lrCoeff_factorization` | Haiman, Theorems 1 and 2 |
| The vertical scaling and ambient coordinates, given equality in (3) | `RowUnion.product_and_twist`, `RowUnion.splitCoordinates` | the two results from Bruns and Gubeladze |
| Support of a row union | `splittingOnUnion` | both theorems of Haiman |
| Support at an essential split | `onUnion_iff_of_isEssentialHorn` | both theorems of Haiman |
| Division of the rows between A and B | `flagAllocation_holds` | both results each of Haiman and Belkale, and Fulton, (20)–(23) and Proposition 3 |
| Equality in (3), and the product of the cones, at an essential split | `tangentDim_split_of_essential`, `jetTransport_of_essential`, `coneTransport_of_essential`, `coneProdIso_of_essential` | the same five |
| Coordinates at a positive Horn index with $c_T=c_A c_B$ | `splitCoordinates_of_factorization` | all seven |
| The main theorems | `kttStatement_holds`, `geometricKTT_holds`, `equivariantMacdonald_factorization`, `scaledEquivariantMacdonald_factorization` | all seven |

None of our own results is admitted.

## The cited results

Lean admits these seven published results. Each docstring gives the source statement and explains
the translation. The first three are also used in the proof of [Conjecture 8.5](../stanley_8_5/smoothness_and_8_5.md).
The last four are used only here. They were compared with the cited passages on 27 December
2026. For Bruns and Gubeladze the preliminary version of 21 August 2008 was used, and its page
numbers were not compared with the published book.

| Input | Lean declaration |
| --- | --- |
| [Haiman, Theorem 1](../../StanleyConj/UnionProcesiFreeOpen.lean) | `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat` |
| [Haiman, Theorem 2](../../StanleyConj/UnionFKHaimanCited.lean) | `UnionCorr.haiman2001_theorem_2_monomial_fibre` |
| [Belkale, Section 3.5](../../StanleyConj/SmoothHornSections.lean) | `UnionCorr.StanleySmooth.Horn.Flags.belkale_0511664v1_sec_3_5_sections` |
| [Fulton, (20)–(23) and Proposition 3](../../StanleyConj/GenKTTSchubert.lean) | `UnionCorr.KTT.fulton_9908012v3_eq_23_schubert_incidence` |
| [Belkale, Section 3.5, determinant values](../../StanleyConj/GenKTTSectionBound.lean) | `UnionCorr.KTT.belkale_0511664v1_sec_3_5_determinant_sections` |
| [Bruns and Gubeladze, Proposition 5.1](../../StanleyConj/GenKTTTori.lean) | `UnionCorr.KTT.Tori.bruns_gubeladze_2009_prop_5_1_generated_group` |
| [Bruns and Gubeladze, Theorems 5.2–3](../../StanleyConj/GenKTTTori.lean) | `UnionCorr.KTT.Tori.bruns_gubeladze_2009_thm_5_2_conjugate_tori` |
