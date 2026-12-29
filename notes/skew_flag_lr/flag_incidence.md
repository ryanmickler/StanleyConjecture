# Tangent directions and ballot flags for general triples

**Written results.** A single surjective morphism on an open subset,
as in the [Petersen projection](petersen_projection.md), is impossible
in general. This already fails for $`(211,211;3221)`$, although its
essential cone is the same Plücker cone. We give a piecewise projection
in this example, a normal-cone incidence for every triple, a recovery
map for separate corners with arbitrary content and a Grassmannian
construction for hooks. For vertical strips the powers of a deformed
operator recover the whole flag along an arc. For separate corners
the velocity suffices. The general incidence has a translation
section, so its Euler identity alone gives no new
proof of the multidegree formula.

Throughout use the conventions of [Reflection, §2](reflection.md#2-the-flag-formula)
at a688aa7, over ℂ and with compactly supported Euler characteristic.
Write $`T=(\mu,\nu;\lambda)`$, $`k=|\nu|=|\lambda|-|\mu|`$,
$`W=I_\mu/I_\lambda`$ and $`X,Y`$ for multiplication by $`x,y`$.
The projective flag space $`F_\nu`$ consists of decreasing flags

```math
W=D_0\supset D_1\supset\cdots\supset D_m=0,\quad
\dim(D_{i-1}/D_i)=\nu_i,\quad
XD_i\subseteq D_i,\quad YD_{i-1}\subseteq D_i.
```

The ballot locus $`B_\nu`$ is the union of pivot strata whose words
are ballot, with last nonzero pivots in French reading order.

## 1. A disconnected ballot locus on an irreducible cone

Take $`\mu=\nu=(2,1,1)`$ and $`\lambda=(3,2,2,1)`$. The four
skew cells in reading order are $`p,a,b,d`$ with monomials
$`x^2,xy,xy^2,y^3`$. Here $`X=0`$ and the only arrow is $`Ya=b`$.
Put $`D=D_1`$ and $`L=D_2`$. Then

```math
\dim D=2,\quad \dim L=1,\quad b\in D,\quad
YD\subseteq L\subseteq D\cap\ker Y.
```

The possible ballot words before testing the arrows are 1123,
1213 and 1231. Word 1213 misses the pivot of $`b`$ in $`D`$ and is
impossible. In 1123 the pivot of $`L`$ is four, so $`L`$ cannot
contain $`b`$ and $`D\subseteq\ker Y`$. In 1231 the pivots of $`D`$
are two and three, so $`YD=ℂ b=L`$. Echelon coordinates give exactly

```math
\begin{array}{c|c|c}
 &D&L\\ \hline
1123&\langle b,d+u p\rangle &\langle d+u p+v b\rangle\\
1231&\langle b,a+u p\rangle &\langle b\rangle .
\end{array}
```

Each row is closed within the ballot locus. The first is cut out by
$`D\subseteq\ker Y`$ and the second by $`D\subseteq\langle p,a,b\rangle`$.
Thus $`B_\nu`$ is the disjoint union of an affine plane and an affine
line, both open and closed in it.

For the cone use the written hook germ theorem at commit b498edc,
`notes/bdd_hook_germ.md`, §1, Theorem 1 and §§2–3, with inputs
exchanged. Positivity follows from the two words and the reflection
proof. There are no horizontal edges, one vertical edge, three
components and residual hook parameters $`(1,1)`$. The formal product
is the homogeneous Petersen cone times a smooth factor of dimension
$`16-9-1=6`$. Passing to associated graded rings therefore gives

```math
\mathrm{TC}_T\simeq C(\mathrm{Gr}(3,6))\times 𝔸^6.
```

Both this cone and its projectivization are irreducible. Every nonempty
open subset is irreducible, so its continuous image in $`B_\nu`$ lies
in just one piece. Even a rational map with dense image is impossible.

**A piecewise replacement.** Use the Plücker coordinates of the
[Petersen calculation, §1](petersen_projection.md#1-the-map) on the
essential projectivized cone. In the chart $`p_{014}\ne0`$ use the
first row of the table with

```math
(u,v)=(p_{012}/p_{014},p_{015}/p_{014}).
```

On $`p_{014}=0`$ with $`p_{015}\ne0`$ use the second row with
$`u=p_{012}/p_{015}`$. Each restriction is an affine seven-space bundle
by the same graph calculation. This uses a choice of Plücker basis and
makes no equivariance claim. It cannot glue to a morphism on that open.

## 2. A universal incidence using the normal cone

Let $`Z`$ be the reduced union correspondence and $`o`$ its monomial
point. Assume first $`o\in Z`$ and $`k>0`$. On $`Z`$ there is a vector
bundle $`𝒲`$ of rank $`k`$, the kernel of the map from the output
tautological quotient to the first input quotient. Indeed the output
ideal is contained in the first input ideal on the disjoint locus,
hence on its reduced closure. The two commuting bundle endomorphisms
specialize to $`X,Y`$.

Form the relative partial flag scheme $`H\to Z`$ by imposing the
two displayed operator conditions on $`𝒲`$. It is projective over $`Z`$.
Let $`H_o`$ be its scheme fibre and $`J`$ the extension of the maximal
ideal of $`o`$ to $`H`$. Take the normal cone of the **whole fibre**

```math
𝒟=\mathrm{Spec}_{H_o}\left(\bigoplus_{r\ge0}J^r/J^{r+1}\right)
\ \hookrightarrow\ H_o\times\mathrm{TC}_o Z .
```

The arrow is a closed immersion. In each degree the products of
functions pulled back from the maximal ideal generate $`J^r`$.
Their coefficients can be reduced modulo $`J`$ in the associated
graded, giving the required surjection of algebras. The support of
$`H_o`$ is $`F_\nu`$. Thus one may projectivize the cone coordinate
and restrict the flag coordinate to $`B_\nu`$. This is a constructible
correspondence, closed relative to each pivot stratum. Before that
restriction the projection to the projective tangent cone is proper.

It records limiting flags on actual deformations. For example, any
arc in $`H`$ specializing to $`D_\bullet`$ whose base has first nonzero
term $`v`$ gives $`(D_\bullet,v)`$ in $`𝒟`$ by taking leading coefficients
in the associated graded. The use of the whole fibre allows the
flag to move, even at a singular flag. We do not require the total
flag scheme to be smooth or dominant over $`Z`$.

**Surjectivity onto flags.** Simultaneously translating the three
schemes in the horizontal direction adds a scalar to $`X`$ and leaves
$`Y`$ unchanged in the transported frame. Every flag translates along
this arc. The base velocity $`\tau`$ is nonzero since the mean trace
of $`x`$ on the second quotient changes at unit speed. Thus the same
projective direction belongs to the fibre of every flag.

There is an exact Euler statement on an affine chart. Let $`l`$ be
the differential of that mean trace. Take the incidence $`𝒥`$ over
$`B_\nu`$ cut out by $`l(v)=1`$. Then

```math
\chi_c(𝒥)=\chi_c(B_\nu).
```

Indeed the mean trace function splits $`Z`$ as the product of a line
and its zero-level slice by translation back to centre zero. The
same split holds for $`H`$ compatibly. Taking associated graded along
the fibre gives the product of the tangent line and the centred
normal cone, by expanding powers of the sum of the two ideals.
At $`l=1`$ the fibre over each flag is the centred cone. Its vertex
contributes one and its punctured part has a free scalar action,
locally a product with $`ℂ^\times`$ on homogeneous coordinate charts.
The same stratification works over the ballot locus.

This explains the limitation precisely. The Euler equality would
hold for any constructible set of flags by this translation argument.
It does not compute the class of $`Z`$ by itself. Combining it with
[the ordered calculation](union_axis.md) gives the normalized
multidegree for the ballot choice.

For zero second size the flag is unique on the diagonal and the
correspondence can be taken to be the whole cone over that flag
(use the affine cone for the empty triple). Off the union both sides
are empty by the [support equivalence](../stanley_8_5/smoothness_and_8_5.md#conventions-and-inputs)
and the reflection theorem. Outside matching sizes or containment
use the empty correspondence.

## 3. When a direction determines the flag

Set $`d_i=\dim D_i`$. In a local frame near $`o`$ take the matrix
of the exterior power

```math
R_i=\bigwedge^{d_i}(Y^i:𝒲\to 𝒲),\qquad 1\le i < m .
```

Use the least order of its entries in the maximal ideal, allowing
order zero. If the matrix vanishes identically near the point it
gives no test. Otherwise write $`R_i^*`$ for the matrix of initial
forms in that common degree on the tangent cone. A change of frame
acts on it by the constant change at $`o`$.

**Recovery criterion.** For every pair in $`𝒟`$ the image of
$`R_i^*(v)`$ lies in $`\bigwedge^{d_i}D_i`$. Indeed on $`H`$ the image
of $`Y^i`$ lies in the tautological $`D_i`$ by successive lowering.
Compose the exterior map with the locally free quotient by its
Plücker line and take the indicated graded piece along $`H_o`$.
The quotient map contributes its degree-zero restriction. This
proves the assertion including at points where the order jumps.

Consequently on the part of the incidence image where every test
is nonzero, each image line gives the Plücker point of $`D_i`$.
The correspondence is a graph there on reduced varieties. The
inverse is regular locally by choosing a nonzero column in each
matrix. There is no assertion that this open condition is attained
on every component. Even at separate corners the horizontal translation
direction gives zero in every positive-degree test.

## 4. All separate corners, with arbitrary second input

Suppose no two skew boxes share a row or column. Then $`X=Y=0`$.
Every flag of the given dimensions belongs to $`F_\nu`$. Every content
admits a ballot filling here, for instance consecutive blocks of
letters in increasing order. Thus the monomial point is supported.

For each flag, identify $`W`$ with $`A=ℂ[x,y]/I_\nu`$ by an isomorphism
$`g:A\to W`$ taking $`y^i A`$ onto $`D_i`$. This is possible since
$`y^i A`$ has dimension $`d_i`$. Denote the transported regular
multiplications by $`M,N`$. Consider the family of representations

```math
(tM,tN,I_\nu).
```

For nonzero $`t`$ this is a cyclic representation with annihilator
$`I_\nu`$, by homogeneity. It extends to the desired closed point of
the framed representation closure. It preserves and lowers the
chosen flag throughout.

Here we use the written smooth lifting argument in
`notes/bdd_module.md` at commit 98eda0f, §§2–3, Lemmas 2 and 3,
with inputs exchanged. The framed nested pair maps smoothly to the
commuting scheme and the framed union is its pullback of the cyclic
closure with the other ideal recorded. Thus the displayed arc lifts
formally starting at the prescribed framed pair, by lifting successively
modulo powers of $`t`$. The constant flag in this frame lifts it to $`H`$.
For $`k>1`$ at least one of $`M,N`$ is nonzero. Changing frame adds
commutators with the zero operators, so the resulting unframed
velocity is nonzero. If desired, horizontal translation adds the
identity to $`M`$ to normalize $`l=1`$ without affecting $`N`$.

For these velocities the first derivative of $`Y`$ is $`N`$ and

```math
\mathrm{im}\,N^i=D_i,\qquad
R_i^*(v)=\bigwedge^{d_i}(N^i)\ne0.
```

In fact every entry of $`Y`$ has order at least one. Thus $`i d_i`$
is a lower bound for the minor order, and the arc attains it.
This proves surjectivity of the **unique-flag** part onto the entire
ballot locus in this family. For $`k=1`$ the flag is unique without
any tests.

One can choose the lifts algebraically on each pivot cell. Choose
the adapted echelon basis of the flag on that cell, in the order
of the monomials of $`A`$ within each row, giving $`g`$. Choose a
linear right inverse to the differential of the smooth framed
nested map at the fixed framed point. Any chosen first jet lifting
the represented velocity extends over the prescribed arc by formal
smoothness. Forgetting the frame gives the desired section with
regular coordinates on that cell. This construction gives a subset
of cone directions. It does not say that the entire cone is a
bundle over the flags.

### Vertical strips and higher orders

Suppose only $`X=0`$, so the skew is a vertical strip. Every ballot
flag can still be recovered along an arc. The following assertion
uses the full arc and may need higher orders than the direction test.

Fix a flag. In the vector space of operators lowering it by one
step choose an operator $`N`$ as above with successive images equal
to the flag. Set $`Y_t=Y+tN`$. The ranks of the powers are bounded
above by the dimensions of the flag terms. The coefficients of
highest possible degree in their maximal minors show that these
bounds are attained over $`ℂ(t)`$. Thus the images are the prescribed
flag after scalar extension. The ranks of the powers determine the
nilpotent Jordan type, so over that field there is a change of basis
taking multiplication by $`y`$ on $`A`$ to $`Y_t`$. Transport
multiplication by $`x`$ by the same change and multiply it by a
sufficiently high power of $`t`$ to obtain $`X_t`$ regular at zero
and vanishing there. The generic pair is cyclic with ideal $`I_\nu`$,
since scaling one variable preserves the monomial ideal. It preserves
and lowers the prescribed flag by the power-image description. These
closed conditions extend over zero. The same smooth lift as above
applies. Adding horizontal translation if needed gives a nonzero
base velocity. Thus the generic power-image flag specializes to the
given flag. When a minor vanishes to higher order along this arc than
its order in the local ring, the velocity alone need not recover it.

**Explicit velocities for §1.** Even the direction test works for
every flag of that example. For 1123 use the basis
$`a,b,z,p`$ where $`z=d+u p+v b`$. For 1231 use the basis
$`d,z,b,p`$ where $`z=a+u p`$. In those respective bases prescribe

```math
1123:\quad a\xrightarrow{1}b\xrightarrow{t}z,
\qquad
1231:\quad d\xrightarrow{t}z\xrightarrow{1}b
```

for $`Y_t`$, and let $`X_t`$ send the first vector of each
chain to $`t p`$. Unspecified actions are zero. The generic
algebra is cyclic with ideal $`(x^2,xy,y^3)`$ and the special
operators are the original pair. The two chain tails are exactly
$`D,L`$. Both the second exterior power of $`Y_t`$ and the
ordinary square $`Y_t^2`$ have order one, attaining the lower bound
from their vanishing at zero. Their leading images recover $`D,L`$.
Thus the incidence has a unique-flag subset projecting onto **both**
pieces, even though that subset cannot be a single open set of the
irreducible cone.

## 5. A Grassmannian inside the hook cone

There is also a construction allowing nonzero $`X,Y`$ for all supported
hook inputs $`\nu=(a+1,1^b)`$ with $`\mu`$ nonempty. It reaches the
**coordinate** ballot flags. Use the same hook germ theorem as in §1.
Write $`r,s`$ for the horizontal and vertical edge counts, and set
$`h=k-r-s`$, $`a'=a-r`$, $`b'=b-s`$. The skew has no square,
its $`h`$ components are ribbons and $`a'+b'=h-1`$.

Inside the residual germ set both scalar pivots and the second
matrix equal to zero. By Theorem 1, equation (3), this leaves
all matrices $`A`$ of rank at most $`a'`$. It is a cone already, so
taking associated graded gives a closed subcone of the tangent cone
after choosing the formal product and setting the smooth coordinates
to zero. This argument does not assume the residual germ itself
is homogeneous.

Index the target basis by the ribbon components in order of first
appearance. Fix the hyperplane $`H'`$ spanned by all but the first
basis vector. Among maps from $`ℂ^h`$ into $`H'`$ take matrices of
rank $`a'`$ supported on the first $`a'`$ source columns. Their image
map is the frame bundle over

```math
\mathrm{Gr}(a',H')\simeq \mathrm{Gr}(a',h-1).
```

Choosing the unique echelon frame on each Schubert cell gives a
constructible section **inside the tangent cone**. This normalization
matters since the full frame group has Euler characteristic zero
in positive rank. For $`a'=0`$ take the zero matrix.

To read the flag, the boxes with a neighbour to the right must be
ones, since the larger letters occur only once and in increasing
reading order. A box with a neighbour below cannot be one. These
requirements are disjoint because a square is absent. The remaining
boxes are the first boxes of the ribbons, one per component. The
first is forced to be one by ballotness. Choose the other $`a'`$
ones at the pivot components of the image subspace and fill the
remaining boxes by $`2,3,\ldots`$ in order. This gives all coordinate
ballot flags once per pivot set. Indeed the row and column conditions
hold by the forced choices and every prefix is ballot. Conversely
the forced choices leave exactly this freedom.

Thus over each fixed ballot flag the normalized section gives an
affine Schubert cell. Its Euler characteristic summed over the cells
is the binomial coefficient $`\binom{h-1}{a'}`$. This construction uses
a subcone and echelon choices. It is neither a calculation of the
whole cone class nor a map onto every noncoordinate flag.

## 6. Verification and scope

Run `python3 -B checks/lr_flag_incidence.py 10`.
The [check](../../checks/lr_flag_incidence.py) enumerates subspaces
for §1 over the fields of sizes two and three. The rows 1123 and
1231 have respectively 4 and 2 flags over the first field, 9 and 3
over the second. Enumerating the Grassmannian gives the predicted
seventh power of the field size per flag.

For nonempty second input, containment and output size through ten,
the script compares the hook pivot rule to direct ballot enumeration
on 11,624 triples with 3,952 ballot flags, including zero coefficients.
For 764 separate-corner triples it checks the successive image sets
of the transported vertical shift on all 806 coordinate ballot flags.
These tests check the combinatorics, not formal smoothness or the
normal-cone argument. The new results are written proofs without Lean
formalizations.

The [horizontal pushforward proof](flag_pushforward.md) computes
the normalized class by forgetting the second input before localization.
It separates the bad part of the expected-dimensional normal cycle
by saturation. Disconnectedness in §1 shows why a single open
projection cannot be the general solution.
