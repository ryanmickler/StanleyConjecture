# Refined equivariant nonnegativity for a hook input

Let $T=(\mu,\nu;\lambda)$, with $\nu=(1+r,1^l)$ and $N:=|\lambda|$.
Here $r$ is the arm length and $l$ is the leg length. Both may be zero.
The Lean theorem
[refinedHookNonnegativity_holds](../../StanleyConj/HookRibbonNonnegativity.lean)
applies to every pair of Young diagrams $\mu,\lambda$ and all such hooks.
For [the physical coefficient](#the-physical-coefficient-for-every-hook),
Lean also proves the integral mixed difference expansion and Ben Dali and
D'Adderio's Conjecture 3 for this entire family.

Write $G$ for the full equivariant Macdonald coefficient in the variables
$x=(x_i)$ of [an allowed chamber](#which-characters-are-allowed).
For each normal equation choose a Laurent monomial whose exponents are
all nonnegative or all nonpositive. The choice of sign is separate for
each equation. Then $G=0$ or there exist a sign $\varepsilon$,
an integer vector $m$ and a polynomial $P$ such that

```math
G=\varepsilon\,x^m P(x),\qquad
P(x)=\sum_{|\alpha|=2N}\left(\prod_i(x_i-1)^{\alpha_i}\right)H_\alpha(x),
\qquad H_\alpha\in ℕ[x].
```

The vector $m$ is the coordinatewise minimum of the Laurent exponents
of $G$. No variable divides $P$. The theorem gives existence of the
polynomials $H_\alpha$. It leaves open the corresponding expansion for
each individual Schubert contribution.

The [companion note](circular_complex.md) defines the simplicial complex
used in the proof, gives two small examples and outlines the parts of the
argument that this note only cites. It also lists the unpublished notes
named in the Lean files.

The geometric approach, to find the coefficient as an invariant of a variety
with a torus action and to prove nonnegativity by degenerating it, is
Mickler's. The [guide](../../HIGHLIGHTS.md#how-the-geometry-was-found)
describes how it developed.

The proof uses **one geometric grading for all chambers** of a supported
triple. Its main step is to compute the K-polynomial in a way that gives
exactly $2N$ differences in every summand. At higher multiplicity
the matrix and linear factors account for complementary parts of this count.

```mermaid
flowchart TD
    A["Union tangent cone"] --> B["Stabilized hook chart"]
    B --> C["Linear normal equations"]
    B --> D["Two regular sections of the matrix germ"]
    D --> E["Circular complex of matrices"]
    E --> F["Squarefree initial ideal"]
    P["Prefix counts and matching labels"] --> F
    Q["Boolean intervals of circular faces"] --> F
    F --> H["One summand per circular facet"]
    Q --> H
    H --> I["p² + 1 matrix factors"]
    C --> J["2N − p² − 1 linear factors"]
    I --> K["Common sign and 2N differences"]
    J --> K
```

## The three multiplicities

Let $c$ be the usual Littlewood–Richardson coefficient of the triple.
When $\mu\subseteq\lambda$, let $h,v$ count the horizontal and vertical
edges between adjacent cells of $\lambda/\mu$. By
[schurSupported_hook_iff and lrCoeff_hook_of_edges](../../StanleyConj/HookRibbonSchurMultiplicity.lean),
$c>0$ exactly when the containment holds, the skew size is $r+l+1$,
the skew shape contains no $2\times2$ square, and $h\le r$, $v\le l$.
On this support define the two residual ranks and the matrix size by

```math
a:=r-h,\qquad b:=l-v,\qquad p:=a+b+1.
```

The multiplicity is $c=\binom{a+b}{b}$. The connected components are
ribbons. Each has one fewer edge than cells, so their number is
$r+l+1-h-v=p$. This explains the matrix size.

| Multiplicity | Geometric statement | Consequence |
| --- | --- | --- |
| $c=0$ | [hook_torusCoefficient_zero](../../StanleyConj/HookRibbonGermUnion.lean) applies to every grading. | The coefficient vanishes. |
| $c=1$ | [The smooth grading](../../StanleyConj/HookRibbonSmoothGradingCoefficient.lean) separates the normal equations. | Their $2N$ Euler factors suffice. |
| $c>1$ | Both ranks are positive. [hook_germ_grading](../../StanleyConj/HookRibbonGermUnion.lean) constructs the grading on the union tangent cone. | Linear factors multiply the K-polynomial of a circular complex. |

The declaration [RefinedHookNonnegativity](../../StanleyConj/HookRibbonRefinedHook.lean)
gives the full quantifiers. In particular, the character formula in the
last two cases holds for arbitrary normal characters. Orientation enters
the proof of positivity.

## From the tangent cone to matrices

Suppose $c>1$. Let $A,B$ be square matrices of size $p$ and $U,V$ two
scalar coordinates. The [hook germ](../../StanleyConj/HookRibbonGerm.lean)
$Y_{a,b}$ is the reduced closure of the locus

```math
UV\ne0,\qquad AB=BA=UV I_p,\qquad
\det A=(-1)^p U(UV)^b.
```

For the chart see Codex, *The union germ and both limit dimensions for
an arbitrary hook*, Theorem 1, equations (1)–(3) (unpublished,
`bdd_hook_germ.md` at `52e4bc7`).
A [cone grading](../../StanleyConj/UnionMacEquivariant.lean) assigns a
character to each ambient coordinate. The cone ideal must be homogeneous,
and a projection of the characters must recover the plane weights and
ordinary tangent degree. This describes an action on the cone. No claim
of maximality of this torus is needed.

The [stabilized comparison](../../StanleyConj/HookRibbonGermTorus.lean)
allows extra polynomial variables on both sides of an equivariant
isomorphism of coordinate rings. It compares the union tangent cone
$`\mathrm{TC}_{T}`$ with the tangent cone of $`Y_{a,b}`$ at zero. The
[cancellation of free variables](../../StanleyConj/HookRibbonGermSplit.lean)
uses the absence of linear equations in the matrix cone for $a,b>0$
and a grading that distinguishes its coordinates. This is how the proof
obtains a grading of the original cone from the stabilized comparison.
Free variables contribute 1 to the K-polynomial. A missing ambient direction
of character $x^{w_e}$ contributes the Euler factor $1-x^{w_e}$.
The equality of ambient weights in `StabilizedGerm` counts these normal
directions, with multiplicities. Their index set $E$ satisfies

$$ |E|+p^2+1=2N. $$

Next, on $Y_{a,b}$ itself, set $U=0$ and then $V=0$. This gives the
**scheme fibre** $Z_{a,b}$ with vanishing ideal of the variety

```math
AB=BA=0,\qquad \mathrm{rank}\,A\le a,\qquad \mathrm{rank}\,B\le b.
```

[The section argument](../../StanleyConj/HookRibbonSection.lean) proves
regularity of $U$. The equality of ideals
[pivotFibre_holds](../../StanleyConj/HookRibbonPrefixSignatureTransfer.lean)
also gives [regularity of the second pivot](../../StanleyConj/HookRibbonPivotRadical.lean).
Each regular section removes a variable and its matching Euler factor.
Together with passage to the tangent cone this proves equality of
K-polynomials in the matrix grading,

$$ K(\mathrm{TC}_0 Y_{a,b})=K(Y_{a,b})=K(Z_{a,b}). $$

This step compares characters. It gives no isomorphism between
$`\mathrm{TC}_{T}`$ and $`Z_{a,b}`$. In particular, ordinary cone dilation
is available on $\mathrm{TC}_{T}$, while the weighted specialization
below has its own degrees.

Write $K_{a,b}(c')$ for this matrix K-polynomial evaluated in a chamber
$c'$, and $n(\rho)$ for the sum of the leg lengths in a diagram $\rho$.
The [restricted character formula](../../StanleyConj/HookRibbonGermCoefficient.lean)
and [torusCoefficient_eq](../../StanleyConj/HookRibbonEquivariantCoefficient.lean)
give the full coefficient, with the signed monomial of Claim K included,

```math
G=(-1)^N q^{n(\mu')+n(\nu')} t^{n(\lambda)+N}
\left(\prod_{e\in E}(1-x^{w_e})\right) K_{a,b}(c').
```

Here $q,t$ denote the images of the physical parameters under a field
map taking each to a Laurent monomial. The prefactor changes only the
sign and the Laurent shift of a nonzero coefficient. In the source
`UnionCorr.equivariantMacPair` is the character with this prefactor,
and `torusCoefficient` evaluates it on the chosen variables. Restriction
to the plane recovers the usual Macdonald coefficient by
[evalEquivariantMacPair_physical](../../StanleyConj/UnionMacEquivariant.lean),
using Claim K. This last identification is separate from the proof of
positivity of the equivariant character.

## Which characters are allowed

Use node characters $X_i,Y_i$ for $0\le i < p$ and the character $\beta$
of the symplectic form. In this section a chamber specifies exponents
for a character substitution. The monomial order used for the initial
ideal below is fixed independently. Put $D_i:=X_i/Y_i$ and $C_i:=Y_i/X_{i+1}$,
with $C_i$ defined only when $i+1 < p$.
A [matrix chamber](../../StanleyConj/HookRibbonChamber.lean) requires
nonnegative exponent vectors for the four types of monomial

$$ D_i,\qquad D_i/\beta,\qquad C_i,\qquad \beta C_i. $$

The exponent vector of $\beta$ must have both a strictly positive and a
strictly negative entry. These conditions make the oriented matrix
characters nonconstant ordinary monomials. A trivial normal character
is allowed and makes the whole coefficient zero.

For instance, [weightedHookNonnegativity](../../StanleyConj/HookRibbonNonnegativity.lean)
uses independent $q,s,u,L_i,W_i$ and any $k_A,k_B\in ℕ$. The
[weighted chamber](../../StanleyConj/HookRibbonWeightedChamber.lean)
and [physical substitution](../../StanleyConj/HookRibbonWeightedCoefficient.lean)
are

```math
\beta=q/s,\qquad D_i=q\,u^{k_A}L_i,\qquad C_i=s\,u^{k_B}W_i,
\qquad t=s\,u^{k_A+k_B}.
```

At fixed physical $q,t$, the degrees on $A,B,U,V$, respectively, are

$$ k_A,\qquad k_B,\qquad (a+1)k_A-bk_B,\qquad (b+1)k_B-ak_A. $$

Either pivot degree may be negative. The geometric grading also records
ordinary scalar dilation, in which tangent coordinates have degree one.
The expansion here uses differences in the independent chamber variables.
Replacing $s$ by $t/u^{k_A+k_B}$ is a Laurent substitution and need not
preserve positivity in differences.

For the [saturated coefficient with scaled dilation](scaled_dilation.md)
take the two regular sections before forming the tangent cone. Set $t=su$
and give each matrix entry degree one in $u$ at fixed $q,t$.
The [Lean proof](../../StanleyConj/HookRibbonScaled.lean) uses the same
intervals to determine the lowest power of $u$ and the common Laurent
monomial in the span and gap variables. It treats the smooth case using
the uncut linear cone.

## The faces and their Boolean intervals

The variety of circular complexes $Z_{a,b}$ has $2p^2$ matrix
coordinates. A second object, the **ordinary circular simplicial
complex** $\Delta$, has one site for each of these coordinates.
A face is a subset of a facet. To construct the facets, arrange the
sites on two lines, each with local order

$$ X_0,Y_0,X_1,Y_1,\ldots,X_{p-1},Y_{p-1}. $$

The second line reverses physical order and exchanges the two types of
vertex. On a line the sites are arrows $X_i\to Y_j$ for $i\le j$ and
$Y_i\to X_j$ for $i < j$. A chain of arrows of one type increases
strictly in both indices. The two lines have respective chain bounds
$(a,b)$ and $(b,a)$. A further inequality limits how many arrows of
two opposite chains can fit in a common interval. The exact inequality
and the following matching rule are in
[HookRibbonCircular](../../StanleyConj/HookRibbonCircular.lean).

On each line choose a largest allowed support. For each arrow type,
mark a source when deleting it from the start of the suffix lowers the
maximum chain length in that suffix. Read the positions in order.
A marked position opens an arc. An unmarked position closes the most
recent open arc if there is one. Draw the two matchings on the same
physical vertices. The pair of supports is a facet precisely when the
two matchings form no closed curve, including a doubled arc. Since
the two supports have sizes $\binom p2+a$ and $\binom p2+b$, every
facet has size $d:=p^2-1$.

### What the tour computes

Think of a facet $F$ as a choice at every comparison of two adjacent
positions. An occupied site keeps both positions fixed, and an empty
one exchanges them. The [tour](../../StanleyConj/HookRibbonToursGrid.lean)
follows these paths, joining physical outputs to the opposite line and
using the prescribed connections at the auxiliary positions. Record
in $D(F)$ each occupied site whose later input is visited first.
The theorem [circular_unique_completion](../../StanleyConj/HookRibbonIntervalPartitions.lean)
says that for every face $S$ there is exactly one facet $F$ with

$$ D(F)\subseteq S\subseteq F. $$

Consequently the closed Boolean intervals $[D(F),F]$ partition the
faces. A face can be contained in many facets. The lower endpoint
condition singles out the facet to which the face contributes.

The proof joins facets containing a prescribed face by exchanges that
keep the face fixed. The [connectivity argument](../../StanleyConj/HookRibbonCommonConnectivity.lean)
uses common complements of the matching labels. The tour orders the
facets. At a shared ridge, the two choices have opposite contact signs.
The [local test](../../StanleyConj/HookRibbonIntervalPartitions.lean)
on faces two sites short of a facet rules out two competing completions
whose added sites are both positive. These facts give a shelling with
restriction sets $D(F)$.

One part of the local test involves a finite calculation.
[The reduction for a shortest line](../../StanleyConj/HookRibbonShortestLine.lean)
restricts attention to the chords involved in competing completions.
In the connected case the resulting test has four to six active
chords. [The kernel calculation](../../StanleyConj/HookRibbonSmallTestTable.lean)
checks both starting colours, and
[smallTest_holds](../../StanleyConj/HookRibbonSmallTest.lean) applies
the result to the ordered comparisons. The bound of six is local.
The matrix size and the number of ribbons are unbounded.

[HookRibbonIntervalPartitions](../../StanleyConj/HookRibbonIntervalPartitions.lean)
proves `residual_unique_completion` for the **residual**
complex, whose matrix size is $a+b$. It uses a different connection
rule at the auxiliary positions. At a zero rank its lower endpoint is
empty. The coefficient proof here uses the ordinary size $a+b+1$.
The adjective “residual” in “residual ranks” does not change that size.

The ordinary tour follows GPT Astra 6.3, *Integral mixed differences
for every hook by a shelling of the circular complex*, §§3 and 7,
Theorem 8 (unpublished, `6a9e64d`). The residual construction is in *A
Boolean interval partition of the residual circular complex*, §§2 and 4–5
(unpublished, `559f43b`). The companion note outlines
[the tour](circular_complex.md#3-the-tour-and-the-intervals),
[connectivity](circular_complex.md#4-connectivity-over-a-face) and
[the local test](circular_complex.md#5-faces-two-sites-short-of-a-facet).

## Why these faces compute the K-polynomial

An interval partition evaluates a face sum. To apply it to the geometry
one must prove that the monomials supported on the faces are exactly
the standard monomials of the scheme fibre. A standard monomial is one
outside the initial ideal for the chosen monomial order. The distinction
between a monomial and its support matters here. Knowing that a product
of distinct coordinates is standard gives no such conclusion about its
powers.

Let $I$ be the ideal obtained by cutting both pivots and let $H_I(n)$
be the dimension of the image of polynomials of degree at most $n$
in the quotient by $I$. Compare $\Delta$ with a second simplicial
complex $\Gamma$ on the same coordinates, the **prefix complex**.
In the two squares $A$ and $B^{\mathsf T}$ take the height of a rectangle
to be the largest length of a strictly increasing chain in it. The two
full heights are at most $a,b$. In the first $k$ rows the sum of the
two heights is at most $k$, and the same holds in the first $k$ columns.
These are the [prefix tests](../../StanleyConj/HookRibbonInitialPrefixHeight.lean).

A support $S$ has $\binom{n}{|S|}$ monomials of degree at most $n$
with exactly that support. Each variable of $S$ must occur at least
once. The empty support contributes 1. Write

```math
P(n):=\sum_{S\in\Gamma}\binom{n}{|S|},
\qquad C(n):=\sum_{S\in\Delta}\binom{n}{|S|}.
```

### The bounds from the two orders

Under the prefix order, straightening gives $H_I(n)\le P(n)$.
The [signed chain argument](circular_complex.md#6-the-count-for-the-prefix-complex)
converts prefix data reversibly to pairs of interlacing
arrays. Products of flag minors indexed by these arrays have distinct
leading terms after the polynomial substitution on $Z_{a,b}$. This
supplies the reverse dimension bound even in the quotient by the
vanishing ideal. Since $I$ is contained in the vanishing ideal, the
two quotient dimensions agree at every cutoff. For a relation of any
given degree, apply this equality at its degree. This proves equality
of the ideals themselves and $H_I(n)=P(n)$
([filteredHilbert_fibreIdeal](../../StanleyConj/HookRibbonPrefixSignatureTransfer.lean)).

Under the chain order,
[excludeFacetPowers_holds](../../StanleyConj/HookRibbonInitialRectangleDiagonal.lean)
ensures that every power of a facet product is standard. Each monomial
on the facet divides one of these powers. Thus

$$ C(n)\le H_I(n)=P(n). $$

The remaining inequality $P(n)\le C(n)$ requires more than equality
of dimensions of the two complexes.

### Why the top face counts agree

When $p=1$ both complexes have just the empty face. The Lean proof
handles the [zero-dimensional containment](../../StanleyConj/HookRibbonInitialSharedPlane.lean)
directly. Suppose $p>1$.

A full standard plane is a set of $d$ coordinates on which **every**
monomial is standard. Each contributes $\binom nd$ on its exact
support. A forbidden power bounds at least one exponent and reduces
the growth by one degree. The line tests bound the support size by $d$.
Thus the [number of full standard planes](../../StanleyConj/HookRibbonPrefixSignatureFacets.lean)
equals the number of prefix facets. Every ordinary circular facet already
gives such a plane. Why can there be no others?

1. A full plane gives two largest line supports. Their labels determine
   a pair of matching orbits. The plane occurs for the distance limit
   and for this orbit pair. The
   [common plane argument](../../StanleyConj/HookRibbonTopIntersection.lean)
   forces containment of ideals. Otherwise multiplication by a relation
   outside the prime orbit ideal would count that plane twice in the
   leading degree. In particular the signed pair of matching matrices
   belongs to the closure of the distance family at parameter zero.
2. Suppose the two matchings have a closed traversal. Cut the rows and
   columns into this traversal and its complement. At the signed point
   the entries across the cut vanish. On either line the triangular
   equations lift modulo the square of the parameter. Their derivatives
   constrain the tangent vectors. Strict triangular shears span the
   restrictions of these vectors to entries across the cut. This argument
   requires no independent variation of all entries on both lines.
3. [Off-block specialization](../../StanleyConj/HookRibbonOffBlockShear.lean)
   uses derivations that fix the parameter and Krull intersection.
   The ideal of the crossing entries in the local ring contains no
   power of the parameter. One can therefore pass to a field where the
   parameter is nonzero, the crossing entries vanish, and the required
   matching minors remain nonzero.
4. In each block the rank of $A$ is at least the number of its marked
   arrows on either line. Each line contributes $a$ in total, and the
   rank of $A$ is at most $a$. Thus the two counts agree on the proposed
   traversal.
5. To see the [parity obstruction](../../StanleyConj/HookRibbonLoopParity.lean),
   suppose the traversal contains $k$ vertices of each type. The two
   bijections from its X vertices to its Y vertices differ by a single
   $k$-cycle, of sign $(-1)^{k-1}$. On either line print each pair in
   X, Y order and compare the list to physical order. Nested and disjoint
   pairs contribute even parity. Only pairs whose Y comes first affect
   the sign. If each line has $j$ arrows of type $A$, the counts of these
   reversed pairs are $k-j$ and $j$ because the second line is reversed.
   This gives relative sign $(-1)^k$, a contradiction. Even a doubled
   edge is excluded.

This proves [standardPlanesCompatible_holds and prefixFacets_card_eq_circularFacets](../../StanleyConj/HookRibbonFacetComparison.lean).
The argument is in *Exact prefix and circular counts*, §§4–5
(unpublished, `6ea539c`). It uses the shear calculation in *The components
of the circular degeneration for hooks*, §§2–3 (unpublished, `52e4bc7`).

### From the top counts to every degree

Let $f$ be the common number of facets. Denote the sizes of the prefix
lower endpoints by $r_i$ and the circular ones by $s_j$.
The key comparison takes place **in the same quotient**. For each finite
degree cutoff one can choose the same $d$ linear forms for both tests in
[scheme_parameterTests](../../StanleyConj/HookRibbonFiniteTransferCombined.lean).
Products of the forms with circular lower monomials are independent
through the required cutoff. The corresponding prefix products span
in the required degrees. The choice of forms may depend on the cutoff.

The [finite matching argument](../../StanleyConj/HookRibbonFiniteMatching.lean)
applies Hall’s theorem to these products. If several circular generators
could use too few prefix generators of allowed degrees, multiplying by
many monomials in the linear forms would give more independent vectors
than the prefix span permits. Thus each circular generator can be
matched to a different prefix generator with $r_i\le s_j$.
Equal counts make this a bijection.

The [prefix first moment](../../StanleyConj/HookRibbonPrefixMoment.lean)
comes from finite differences of the signed array counts. The
[circular first moment](../../StanleyConj/HookRibbonRidgeMoment.lean)
uses the number of ridges. A facet contributes $d-s_j$ ridges to its
own interval. The resulting bounds run in the reverse direction,

$$ 2\sum_j s_j\le (2ab+a+b)f=2\sum_i r_i. $$

Every matched pair must therefore have the same lower endpoint size.
An interval with lower size $r$ and upper size $d$ has exactly
$\binom{d-r}{k-r}$ faces of size $k$ for $r\le k\le d$.
This proves equality of all the counts. In particular no additional
standard monomial can occur at any degree. The chain initial ideal of
$I$ is exactly the squarefree nonface ideal of $\Delta$.

The Lean statements are [prefix_circular_count_eq and chainOrder_squarefreeInitial_holds](../../StanleyConj/HookRibbonNonnegativity.lean).
The sources are *Finite transfer for the circular initial ideal*, §§3 and 5
(unpublished, `b2dcc10`), and *Exact prefix and circular counts*, §§6–7
(unpublished, `6ea539c`).

## How an interval gives one positive summand

The squarefree initial ideal preserves the matrix character. Let $z_e$
denote the character of the matrix coordinate at site $e$.
A monomial of exact support $S$ uses each coordinate of $S$ at least
once. Summing these powers and clearing the common Hilbert denominator
gives the face term

$$ \prod_{e\in S} z_e\prod_{e\notin S}(1-z_e). $$

Sum over $D(F)\subseteq S\subseteq F$. At each optional site the two
terms add to $z_e+(1-z_e)=1$. The entire interval contributes

$$ \prod_{e\in D(F)} z_e\prod_{e\notin F}(1-z_e). $$

In particular, if $z^S$ denotes the product of the characters on a
set of sites $S$, the full matrix numerator is

$$ K_{a,b}(c')=\sum_F z^{D(F)}\prod_{e\notin F}(1-z_e). $$

The first factor of each summand is one Laurent monomial. The product has
$2p^2-(p^2-1)=p^2+1$ factors. On the inverse line use

$$ 1-v^{-1}=-v^{-1}(1-v). $$

The number of inverse sites outside the facet is independent of $F$.
It equals $p^2-\binom p2-b$ because the second support has
$\binom p2+b$ sites. Thus all intervals have a common sign. The
orientation of the normal equations changes that sign by the same
amount for every facet. The [interval character formula](../../StanleyConj/HookRibbonCharacterShelling.lean)
now gives exactly $2N$ factors of the form $1-v$ in each summand,
with nonconstant ordinary monomials $v$, unless a normal factor kills
the entire coefficient.

It remains to justify the normalization and the positivity of the
resulting polynomial.

* **The minima cannot cancel.** Remove the common sign and the smallest
  exponent of each variable among the Laurent prefactors. Set one
  variable to zero and all others to $1/2$. Every $1-v$ is strictly
  positive there. At least one prefactor attains the chosen minimum,
  so the sum is positive there too. This works one variable at a time,
  even when the minima occur on different facets. See
  [positiveNormalization_of_sum](../../StanleyConj/HookRibbonCharacterMinimum.lean).
* **Each factor gives one difference.** There are exactly $2N$ factors,
  so replacing every $1-v$ by $v-1$ preserves the product. For ordinary
  monomials use $v w-1=v(w-1)+(v-1)$ repeatedly. This expresses each
  $v-1$ as a sum of single differences $x_i-1$ with nonnegative
  polynomial coefficients. Multiplying gives total difference degree
  $2N$. [Mixed.polynomial](../../StanleyConj/HookRibbonMixedCharacters.lean)
  records this with a second set of variables for the differences.
  Grouping terms in those variables gives the stated $H_\alpha$.

The two uses of the intervals are distinct. Their lower endpoint
**sizes** suffice to prove that the correct monomials were counted.
Their actual **sites** determine the Laurent character of each summand.

## The physical coefficient for every hook

On Schur support the ordinary Macdonald coefficient has Laurent
monomial 1 and positive sign in the normalization above. For every hook input and all
other shapes, [HookRibbonPhysical](../../StanleyConj/HookRibbonPhysical.lean)
proves the expansion

```math
G_{T}(q,t)=\sum_{i=0}^{2N}(q-1)^i(t-1)^{2N-i}H_i(q,t),
\qquad H_i\inℕ[q,t].
```

The variables $q,t$ are independent. This form of the expansion is due to
GPT Astra 6.3, building on this collaboration. The theorem concerns the
full coefficient with one hook input. It leaves the corresponding assertion
for each Schubert contribution open.

### Ordering the endpoints

Suppose first that $c>0$. In each ribbon, name the rightmost skew
cell of the bottom row the source and the leftmost skew cell of the
top row the target. In the residual matrix these are exactly the
endpoints of [BlockData](../../StanleyConj/HookRibbonModel.lean).
For example, a source has no skew cell immediately to its right,
which forces it to end its row. Having no skew cell directly below it
then says this is a bottom row. The two conditions at a target
are the corresponding left and upper conditions.

Number the ribbons **from right to left** for the matrix. This reverses
the numbering in [HookRibbonNodes](../../StanleyConj/HookRibbonNodes.lean).
Write $s_i,d_i$ for the source and target of ribbon $i$, and write
$x,y$ for column and row, counted from zero in French notation.
The character of entry $A_{ij}$ is

```math
q^{1+x(s_j)-x(d_i)}t^{y(d_i)-y(s_j)}.
```

The source of a ribbon lies weakly to the right of and weakly below
its target. Thus the diagonal character is $q$ times an ordinary
monomial. For $i < j$ the source of ribbon $j$ lies strictly to the
left of and strictly above the target of ribbon $i$. The **inverse**
of that entry character is $t$ times an ordinary monomial. These are
the two chamber bounds for loop character $q/t$.
[physical_endpoint_orders](../../StanleyConj/HookRibbonPhysicalEndpoints.lean)
proves the inequalities by interlacing the top and bottom rows.

### Restricting the character

The proof uses the plane restriction directly for all ranks, including
zero. The map [macAxes](../../StanleyConj/HookRibbonNodalChamber.lean)
takes a weight $(a_1,a_2,k)$ to $(a_1,-a_2)$. This forgets the scalar
degree $k$ and accounts for the inverse second plane character.
By `oriented_macAxes` each normal equation has exponents of one weak
sign. Apply `torusCoefficient_positive_plane` with the ordered endpoints,
the initial ideal and the interval partition. This computes the
restricted character of the cone together with the factor of Claim K.
The [physical specialization of Claim K](../../StanleyConj/UnionMacEquivariant.lean)
identifies it with $G_{T}$. In particular we have a common sign and
Laurent shift, prior to proving either is trivial.

### Removing the Laurent monomial and sign

Write $G_{T}=\varepsilon q^u t^v P$ as above.
By [macPair_is_polynomial](../../StanleyConj/MacPairPolynomial.lean)
the left side is a polynomial. If $u < 0$, clear negative powers of
both variables and evaluate at $(0,1/2)$. The left side vanishes and
the right side is nonzero because $P(0,1/2)>0$. This contradiction
gives $u\ge 0$. Evaluation at $(1/2,0)$ gives $v\ge 0$.

The [value at the origin](../../StanleyConj/MacAtZero.lean) is
$G_{T}(0,0)=c>0$. Thus $u=v=0$. Each difference evaluates to $-1$.
Every summand has $2N$ differences and a coefficient in $ℕ[q,t]$,
so $P(0,0)\ge 0$.
It follows that $\varepsilon=1$. This argument evaluates regular
functions at the origin, with no specialization of denominators in
the ribbon formula. [PositiveNormalization.physical](../../StanleyConj/HookRibbonPhysicalNormalization.lean)
proves this implication for any polynomial with positive constant
term. `Mixed.physical` groups the differences by the number of
factors $q-1$.

Off Schur support [each Schubert contribution vanishes](../../StanleyConj/MacdonaldSchubertHook.lean).
[Summing over positions](../../StanleyConj/MacdonaldSchubertGrouping.lean)
gives zero, which has an expansion of every order. This includes
mismatched sizes. Finally, commutativity exchanges the inputs to give
the first-input convention of `HookMixedDifference`.

### Ben Dali and D'Adderio's Conjecture 3

In matching size the three normalizing powers of $1-t$ have total
exponent $2N$. By the normalization of Ben Dali and D'Adderio,
*Macdonald characters from a new formula for Macdonald polynomials*,
[arXiv:2404.03904v2, §5.1, p. 18, display before (36) and (36), and §5.2.2, Conjecture 3, p. 19](https://arxiv.org/pdf/2404.03904v2#page=18),
the normalized coefficient is

```math
\frac{G_{T}(1+\alpha\gamma,1+\gamma)}{\gamma^{2N}}
=\sum_{i=0}^{2N}\alpha^i H_i(1+\alpha\gamma,1+\gamma)
\inℕ[\alpha,\gamma].
```

This proves the conjecture for all hook inputs. The right side has
nonnegative integer coefficients term by term.

The expansion is a stronger statement than Conjecture 3. For a general
polynomial $f(q,t)$, an expansion of order $d$ in $q-1$ and $t-1$ with
coefficients in ℕ[q, t] implies that
$f(1+\alpha\gamma,1+\gamma)/\gamma^d$ belongs to ℕ[α, γ], but the converse fails.
Take $f=(q-1)^2$ and $d=1$. The quotient is $\alpha^2\gamma$. If
$f=(q-1)H_1+(t-1)H_0$, then $t=1$ gives $H_1(q,1)=q-1$, which has a negative
coefficient.

### Stanley's Conjecture 8.3 for every hook input

In matching size, taking the constant term in $\gamma$ gives the integral
Jack pairing by [jack_nonneg_of_bdd](../../StanleyConj/BddJackSpecialization.lean).
Thus for the same expansion,

```math
g_{\mu\nu;\lambda}=\sum_{i=0}^{2N}H_i(1,1)\,\alpha^i
\inℕ[\alpha].
```

In particular $H_i(1,1)$ is independent of the choice of expansion.
For unequal sizes the homogeneous factors have incompatible degrees,
so the pairing is zero. This proves the hook case of Stanley,
*Some Combinatorial Properties of Jack Symmetric Functions*,
Adv. Math. 77 (1989), [Conjecture 8.3, p. 110](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=35).
[HookRibbonPhysical](../../StanleyConj/HookRibbonPhysical.lean) places
the hook first. The two Jack factors commute.

## Lean statements and checks

Import `StanleyConj.HookRibbonPhysical` or the library umbrella
`StanleyConj`. The declarations below are relative to `SymFun.HookRibbon`.

| Declaration | What Lean proves |
| --- | --- |
| `Circular.circularIntervals_holds` | The ordinary interval partition for all ranks. |
| `Circular.residualIntervals_holds` | The residual interval partition for all ranks. |
| `Circular.pivotFibre_holds` | The scheme fibre ideal equals the vanishing ideal of the circular variety. |
| `Circular.chainOrder_squarefreeInitial_holds` | The specified chain order gives the squarefree initial ideal in all ranks. |
| `Characters.refinedHookNonnegativity_holds` | The three cases for the full coefficient, for every hook input. |
| `Characters.weightedHookNonnegativity` | The explicit independent variables at multiplicity greater than one. |
| `Nodal.physical_endpoint_orders` | The diagonal and gap inequalities in matrix order. |
| `Characters.PositiveNormalization.physical` | Given a positive normalization, polynomiality and a positive constant term force its sign and Laurent monomial to be 1. |
| `torusCoefficient_macAxes` | Claim K identifies the physical specialization for every triple. |
| `positiveNormalization_macPair_hook` | On Schur support the ordered chamber gives a positive normalization. |
| `mixedDifference_macPair_hook_second` | The physical expansion with the hook as second input. |
| `hook_mixedDifference_holds` | The integral expansion with the hook as first input. |
| `bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_hook_inputs_holds` | Conjecture 3 for all hook inputs. |
| `stanley1989_conj_8_3_nonnegativity_for_hook_inputs_holds` | The integral Jack pairing has nonnegative integer coefficients for every hook input. |

The four circular results, the ordering and the removal of the normalization
use no admissions. The weighted theorem uses only the nested-pair input.
The refined theorem uses all six inputs below, including the three for
Schur support and smoothness. **The physical expansion, Conjecture 3 and
Conjecture 8.3 for hook inputs each use three inputs.** The window
comparison uses nested pairs, and Claim K uses the two Haiman theorems. The direct argument at rank zero
and the Schubert vanishing proof avoid the three Horn inputs.

| Admitted input | Use in the proof |
| --- | --- |
| [Gangopadhyay, Rasul and Sebastian, arXiv 2209.09003v2, Theorem 3.8](../../StanleyConj/WGANested.lean) | Irreducibility of nested pairs, including our translation to charts. |
| [Fulton, 2000, Theorems 11–12](../../StanleyConj/SmoothHornSupport.lean) | Horn inequalities and Schur support. |
| [Belkale, arXiv math/0511664v1, §3.5](../../StanleyConj/SmoothHornSections.lean) | Sections on the flag varieties. |
| [Knutson, Tao and Woodward, arXiv math/0107011v2, §6.1](../../StanleyConj/SmoothHornDilation.lean) | Stretching a multiplicity-one triple. |
| [Haiman, 2001, Theorem 1 and §5.1](../../StanleyConj/UnionProcesiFreeOpen.lean) | Flatness on the ordered chart. |
| [Haiman, 2001, Theorem 2](../../StanleyConj/UnionFKHaimanCited.lean) | Character of a monomial fibre. |

The file [highlights.expected](../../scripts/highlights.expected) records the
axioms and the admitted inputs of the results for hook inputs. After
`lake build`, compare it with a new run.

```sh
lake env lean scripts/Highlights.lean | diff - scripts/highlights.expected
```

For the [earlier active factor argument](hook_inputs.md) the hook is
written as the first input. That argument uses a separate
`CircularFaceIdentity` to identify a rational function with a face sum.
The geometric proof here computes the K-polynomial directly. Its
initial ideal and interval partition do not require that identity.
