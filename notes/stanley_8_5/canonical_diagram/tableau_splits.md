# Hook counts by splitting the unique LR tableau

**12 December 2026.** This note gives a written proof and an
[exact algorithm in Python](../../../scripts/stanley_tableau_hooks.py). It uses
the smoothness theorem and the comparison of tangent weights with hooks.
The new splitting and interpolation arguments have not been formalized
in Lean. The [Lean theorem on canonical counts](../../../StanleyConj/SmoothArmLeg.lean#L268)
uses the [Gram formula](arm_leg_counts.md).

The [rigid honeycomb formula](canonical_diagram.md) gives the
diagram without polynomial interpolation. The [interval version](interval_rule.md)
gives all arms for each leg with endpoints linear in the root densities.

**Input.** The unique LR tableau of shape $\lambda/\mu$ and content $\nu$,
including the inner boundary. Write $T=(\mu,\nu;\lambda)$, with
$c^\lambda_{\mu\nu}=1$. The algorithm takes this hypothesis as given.
It never asks for another LR coefficient or for a Jack or Macdonald pairing.

**Output.** For each arm and leg, the counts of upper and lower hooks
in the common product $G_T=[D_T]$. To obtain $D_T$, pool boxes of equal
arm and leg from the three shapes. Give the prescribed number in each
class upper hooks, give the rest lower hooks, and reverse the output
labels when recording the diagram.

## The rule

Record a tableau by its triangle $X$. In row $j$, enter $\mu_j$ followed
by the numbers of letters $1,\ldots,j$ in that row. The first number in
each row counts the inner boxes. Use the
[nonnegativity, column and lattice-word inequalities](truncation_bound.md#1-changes-to-a-single-tableau)
of [Pak and Vallejo, 13 November 2003, §3, Lemma 3.1](https://www.math.ucla.edu/~pak/papers/liri91.pdf#page=5).
We include nonnegativity of all entries. Write the list of left sides,
with right sides zero, as $AX$.

A **horizontal split** is an entrywise sum $X=X_0+X_1$ of two nonzero
integral LR triangles, padding with zeros. Equivalently, choose an integral
array $Y$ with $0\le AY\le AX$ and $Y\ne0,X$. An **atom** is a nonzero
integral LR triangle admitting no such split.

**Theorem.** The decomposition into atoms is unique up to order. Write it as

$$ X=\sum_i m_i X_i $$

with distinct atoms $X_i$ and positive multiplicities $m_i$. Let
$X^\ast=\sum_j m^\ast_j X^\ast_j$ be the corresponding decomposition
of the LR tableau for the simultaneously transposed triple. Then

$$ \boxed{n_L(a,0)=\#\{i:m_i>a\},\qquad n_U(0,\ell)=\#\{j:m^\ast_j>\ell\}.} $$

In particular, for the corner count take the linear forms in $A$ that
vanish on $X$ and put them into a matrix $A_0$. Then

$$ n_L(0,0)=\dim\ker A_0,\qquad n_U(0,0)=b(\mu)+b(\nu)+b(\lambda)-\dim\ker A_0, $$

where $b$ counts removable corners. No split is needed for this calculation.

**For all pairs**, split horizontally whenever possible. Otherwise
transpose the tableau, split horizontally, and transpose the answer back.
Stop when the output has one box. At each join combine the two lists of
vectors by the interpolation below and take their first nonzero weight
blocks after elimination. **Count the pivot weights** in the final list.

| Pivot weight | Contribution to the product |
| --- | --- |
| $(a+1,-\ell)$ | One lower hook of type $(a,\ell)$ |
| $(-a,\ell+1)$ | One upper hook of type $(a,\ell)$ |

Every split reduces the output size of both children. The list at a node
has twice as many vectors as the output has boxes, including the empty
list for the empty triple. The counts are independent of all choices.
The proof is in §§2–4.

### How to find a split

There is no need to enumerate possible subtableaux. Start at $X$. Keep
each tight inequality tight. If their common kernel is a line, divide
the current array by its entry gcd to obtain the primitive vector there.
Otherwise take a kernel direction independent of the current array and
move until another inequality is tight. Choose the sign so that some
positive entry decreases. Repeat, clearing denominators whenever needed.
Each step reduces the dimension of the face. Section 2 shows that the
primitive vector reached this way is an atom occurring in $X$, so it can
be subtracted. The code uses rational elimination and integer scaling.

Transposition uses only the original filling. Standardize it, numbering
equal letters from the top row downwards and from left to right in
each row. Here the French diagram has its longest row at the bottom.
Transpose the standard filling, retain its recording tableau under RSK,
and replace the insertion tableau by the straight filling of shape $\nu^t$
whose row $i$ consists of $i$'s. Invert RSK in the same word order.
This is the characterization by Knuth and dual Knuth classes in
[Azenhas, Conflitti and Mamede, *A uniform action of the dihedral group ℤ₂ × D₃ on Littlewood–Richardson coefficients*, Corollary 4.4](https://www.mat.uc.pt/~oazenhas/azcoma24.pdf).
The code reads the transposed standardization in columns from left to
right and top to bottom. This is the reverse of the original row word.

## 1. The small matrices at a join

In this section row and column indices start at zero. For a shape with
widths $d_i$ extended by zeros, mark the outside corners $(d_i,i)$ for
$i=0$ or $d_i<d_{i-1}$. Include the first empty row. A vector has one
slot for each choice of shape, outside corner and inside box $(j,m)$.
Its slot weight is the difference

$$ (d_i-j,\ i-m). $$

Equivalently the entries with a fixed corner and target row form a
polynomial in $x$ of degree less than $d_m$, with the slot for column
$j$ as its coefficient of $x^j$. Omit zero polynomials.

**Leaf.** Exactly one input and the output are single boxes. Start with
two vectors. One has a 1 from $(1,0)$ to $(0,0)$ on both nonempty
shapes, the other a 1 from $(0,1)$ to $(0,0)$ on both. All other slots
are zero.

**Join.** Give the two children labels $c=0,1$. Apply the following
operation separately to each vector of each child and separately on each
of the three shapes. Let $d_i^c$ be the child widths, so that
$d_i=d_i^0+d_i^1$. For a parent corner in row $i$ and target row $m$,
use the child polynomial $f$ for the same rows. If $i$ lies in a run
of equal widths in the child, use its first row $i_0$ and target row
$m-(i-i_0)$, discarding columns outside row $m$. A missing or negative
target row contributes zero.

Replace $f$ by the unique polynomial $H$ of degree less than $d_m$
satisfying, with $e=1-c$,

$$ H(x)\equiv(x-e)^{d_i^e} f(x-c)\pmod{(x-c)^{d_m^c}},\qquad H(x)\equiv0\pmod{(x-e)^{d_m^e}}. $$

This is just binomial arithmetic. Multiply $f(z)$ by
$(z+c-e)^{d_i^e-d_m^e}$ and truncate before degree $d_m^c$.
Substitute $z=x-c$ and multiply by $(x-e)^{d_m^e}$. The power series
is defined even for negative exponents since $c-e=\pm1$.

**Pivots.** Stack the resulting vectors as rows. Within each fixed second
weight, put columns in increasing order of first weight. Perform ordinary
forward elimination. In each echelon row keep **all** entries of the
pivot weight and set the others to zero. Pass these rows to the next
join. Retaining just the pivot entries can change later answers. For a
transposed join, exchange the two coordinates of both source and target
in every slot before returning.

## 2. Why the atoms and axis counts are canonical

Use the reduced union correspondence $\mathfrak L$ on the monomial
chart of $T$. We use three results from the
[proof of smoothness](../smoothness_and_8_5.md).

1. The monomial point lies on the correspondence exactly for Schur-positive triples. The forward implication follows from the Horn inequalities in §1 there. The reverse uses $F_K$.
2. At multiplicity one the point is smooth, by Statement (S).
3. At disjoint supports the germ is the product of the germs of the local triples. This is the disjoint-support argument of Lemma 5 there, with the coordinates exchanged as necessary.

Let $Y$ be the locus fixed by scaling $y$. It is smooth at the monomial
point and its tangent there is the weight-zero part for this scaling.
Indeed, select eigenfunctions from the chart coordinates whose differentials
form a cotangent basis. The resulting local analytic coordinates linearize
the circle action by the inverse function theorem. The fixed locus is the
coordinate subspace of weight zero, and the circle and algebraic torus have
the same fixed points.

A fixed ideal in the chart is given by monic row polynomials $p_i(x)$ of
degree $d_i$, with $p_{i+1}\mid p_i$. The ideal in row $i$ is generated by
$p_i(x)y^i$. These descriptions follow from homogeneity in $y$ and the
standard monomial basis. Each support abscissa $u$ gives a partition with
row widths $\operatorname{ord}_u p_i$. Across the three shapes the resulting
triple at $u$ is Schur-positive by points 1 and 3. Conversely any such
splitting gives a fixed point by multiplying the row polynomials. Coincident
abscissas are allowed by taking limits. Scaling $x$ contracts this locus to
the monomial point, so each component contains it. Smoothness there implies
irreducibility and smoothness everywhere, since any singular locus would
also be invariant and closed.

Choose one tableau at each support and add their triangles. The sum must
be $X$ by uniqueness. Thus the summands are unique as well, since changing
one would change the sum. In particular every further integral splitting
gives multiplicity-one summands. Decompose them until all are atoms.
For each possible decomposition of $X$ the space of abscissas is

$$ \prod_i\operatorname{Sym}^{m_i}\mathbb A^1. $$

Its map to $Y$ multiplies the row polynomials. This map is finite. Each
ordered abscissa is integral over the image ring by the monic first row
polynomial of the output. Passing to symmetric coordinates within each
type preserves finiteness. These finitely many closed images cover $Y$.
One therefore equals $Y$. A configuration with distinct supports for
any other decomposition must then be obtained from that one. No two
atoms can have collided there, since that would split the atom at the
collision. The distinct support triples determine the triangles by
uniqueness. Thus the two decompositions agree.

The one finite map is generically one-to-one since distinct abscissas
recover their types. It is birational in characteristic zero and hence
an isomorphism onto smooth $Y$ by integral closedness. Under scaling $x$,
the elementary symmetric coordinates for type $i$ have weights
$1,\ldots,m_i$. Thus the tangent multiplicity at $(k,0)$ is precisely the
number of types with $m_i\ge k$. Transposition gives the analogous statement
at $(0,k)$. The hook interpretation follows from §4.

**Why primitive rays suffice.** The same uniqueness of atom decomposition
holds for every positive multiple $sX$ by [Knutson, Tao and Woodward, *The honeycomb model of GL(n) tensor products II*, v2, §6.1](https://arxiv.org/pdf/math/0107011v2#page=26).
Every integral point $Z$ of the minimal face of $X$ is a summand of some
$sX$, since $AZ$ vanishes on the tight rows and $sAX$ eventually dominates
all other entries of $AZ$. Consequently every atom in the face occurs in
$X$. The atoms span the face, since it is a rational polyhedral cone,
and they are linearly independent. Otherwise clearing denominators in
a rational dependence gives two different atom decompositions of a
summand of some $sX$. Adding the same complement contradicts uniqueness.
They are therefore precisely the primitive rays, and their number is the
dimension of the face, namely the nullity of $A_0$.

**Why the recursion terminates.** If both inputs are nonempty, the three
shapes have at least three corners in total. By §4 the two axis
multiplicities at $(1,0)$ and $(0,1)$ sum to this number. One orientation
therefore has at least two distinct atoms. If an input is empty, the
other equals the output. The columns themselves split this pair whenever
there is more than one column. Otherwise transpose and split the rows.
This leaves just the empty triple and the single-box leaves.

## 3. Why interpolation and elimination give the right vectors

At a monomial ideal, record a tangent vector by the first-order changes
of the normal forms of its outside corners. These coordinates are injective
on tangents. The corner monomials generate the ideal, so their images
determine the map from the ideal to its quotient. A slot has precisely
the weight given in §1 by scaling the two variables. At a single box the
two simultaneous translations give exactly the leaf vectors.

For a split, separate the two monomial triples at abscissas 0 and 1.
The parent row polynomial is $p_i=x^{d_i^0}(x-1)^{d_i^1}$. A tangent
at this separated point is a pair of child tangents by the product of
germs. Vary only child $c$. Its row relation is multiplied by the other
factor $(x-e)^{d_i^e}$, while its first-order correction must vanish in
the unchanged child. Reduction in target row $m$ gives precisely the two
congruences of §1. Copying up a constant-width run is multiplication
by a power of $y$. The coefficients of the lower terms of $p_i(x)y^i$
are on standard monomials, so computing its correction gives the same
derivative as for the leading corner monomial.

Now scale $x$ by a nonzero parameter $s$ and let $s$ tend to zero.
The separated point tends to the parent monomial point, since the factors
in each row now have roots 0 and $s$. The chart coordinates just used
are regular, and the action on their differentials multiplies the slot
of first weight $k$ by $s^k$. The image of the tangent space in these
slots has constant dimension near zero by smoothness and injectivity at
zero. Its limit is the parent tangent space.

Every interpolated vector has a single second weight, since the centers
lie on the horizontal axis. In each such block, an echelon row of first
pivot weight $k$ can be rescaled by $s^{-k}$. Its limit consists of all
its entries of weight $k$. The limiting rows are independent since their
pivots persist. Thus the pivot procedure computes a homogeneous basis
at the parent. This proves the recursion by induction, including
independence of the chosen split.

## 4. Why the pivot signs are reversed

At a smooth point the tangent is Lagrangian. For a box of arm $a$ and
leg $\ell$, the ambient weights are $(a+1,-\ell)$ and $(-a,\ell+1)$.
They pair perfectly, and the normal multiplicity of either weight equals
the tangent multiplicity of the other. The normal factors are the hooks
in the product. In particular a positive first pivot coordinate counts
a lower hook. This is the [one-hook argument](../../../StanleyConj/SmoothOneHook.lean#L913)
and [Macdonald comparison](../../../StanleyConj/StanleySmoothMac.lean#L550)
in the proof of 8.5. The [uniqueness theorem](../../../StanleyConj/SmoothArmLeg.lean#L268)
identifies the resulting counts with the canonical common diagram.

## Running the calculation

Run `python3 scripts/stanley_tableau_hooks.py < tableau.json`. The input is
a JSON array of rows from the bottom up, longest first. Fill the inner shape with
zeros and write the positive letters of the skew tableau after them.
The program prints `arm leg upper lower`. It assumes uniqueness and does
not enumerate alternative fillings.

The [independent Sage test](../../../scripts/check_stanley_tableau_hooks.py)
uses `sage -python -B scripts/check_stanley_tableau_hooks.py 10`. It
enumerated the inputs with a unique filling through output size ten and
checked all 5,241, including the empty triple. It tested the axis formulas,
transposition, changing the choice of free coordinate and exchanging
the two centers of every join. It also compared the product to the
power-sum Gram calculation at $q=2,t=3$ in exact rational arithmetic.
This specialization tests the implementation. The general identity is
proved above.
