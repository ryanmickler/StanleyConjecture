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

Throughout use the conventions of [Reflection, §2](reflection.md#2-the-flag-formula),
over ℂ and with compactly supported Euler characteristic.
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
are two and three, so $`YD=ℂ b=L`$. Echelon coordinates give

```math
\begin{array}{c|c|c}
 &D&L\\ \hline
1123&\langle b,d+u p\rangle &\langle d+u p+v b\rangle\\ 1231&\langle b,a+u p\rangle &\langle b\rangle .
\end{array}
```

Each row is closed within the ballot locus. The first is cut out by
$`D\subseteq\ker Y`$ and the second by $`D\subseteq\langle p,a,b\rangle`$.
Thus $`B_\nu`$ is the disjoint union of an affine plane and an affine
line, both open and closed in it.

The skew shape has no horizontal edge, one vertical edge and three
components, so the residual hook parameters are $`(1,1)`$. By
[the second Plücker chart](#two-plücker-charts) the tangent cone is the
product of the ten-dimensional Petersen cone and an affine space of
dimension six,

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

It records limits of flags along deformations. For example, any
arc in $`H`$ specializing to $`D_\bullet`$ whose base has first nonzero
term $`v`$ gives $`(D_\bullet,v)`$ in $`𝒟`$ by taking leading coefficients
in the associated graded. The use of the whole fibre allows the
flag to move, even at a singular flag. We do not require the total
flag scheme to be smooth. It is not dominant over $`Z`$. Its image lies in
the closed subset where $`Y`$ is nilpotent on $`𝒲`$. This subset is
proper, since $`Y`$ is invertible on $`𝒲`$ when the second subscheme does
not meet the line $`y=0`$. The image of the incidence in the projectivized
tangent cone is therefore nowhere dense. The surjectivity below is onto
flags only.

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

This shows the limitation of the incidence. The Euler equality would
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

### The framed union

This subsection and the next replace the union near $`o`$ by a closure
of representations, up to free variables. Put $`S_j=\mathrm{Hilb}^j(ℂ^2)`$
and let $`\mathrm{Comm}_k`$ be the scheme of commuting pairs of
$`k\times k`$ matrices. Let $`\mathrm{Fr}`$ be the scheme of an ideal
$`I\in S_m`$, a pair $`(X,Y)\in\mathrm{Comm}_k`$ and a surjection
$`\varphi:I\to ℂ^k`$ that is linear over the polynomial ring acting on
$`ℂ^k`$ by $`X,Y`$.

**Lemma 1.** The map $`\mathrm{Fr}\to\mathrm{Comm}_k`$ is smooth of
relative dimension $`2m+k`$.

*Proof.* Take a Hilbert–Burch relation matrix $`(r_{ij})`$ of $`I`$ and
the images $`m_i`$ of the generators, so that $`\sum_i r_{ij}m_i=0`$.
Over a square-zero extension and a given lift of $`(X,Y)`$, lift all
$`r_{ij}`$ and $`m_i`$ arbitrarily. Every lift of the relation matrix
defines a deformation of $`I`$. The errors $`\sum_i r_{ij}m_i`$ have
coordinates in the kernel of the extension. Since the $`m_i`$ generate
$`ℂ^k`$, these errors are removed by changing the lift of
$`(r_{ij})`$. This proves smoothness. The tangent space of the fibre at
$`(I,\varphi)`$ has dimension

```math
2m+\dim\mathrm{Hom}(I,ℂ^k)-\dim\mathrm{Ext}^1(I,ℂ^k)=2m+k,
```

by the resolution of $`I`$ with one relation fewer than generators. ∎

Let $`𝒞_k\subset\mathrm{Comm}_k\times S_k`$ be the closure of the set
of cyclic pairs $`(X,Y)`$ with their annihilators. It is irreducible of
dimension $`k^2+k`$. A point of $`Z`$ is a triple $`(I,Q,K)`$ of ideals with
$`K\subseteq I`$. A frame of $`𝒲=I/K`$ gives $`(I,\varphi)`$ with
$`K=\ker\varphi`$.

**Lemma 2.** The frame bundle of $`𝒲`$ over $`Z`$ is the fibre product
$`\mathrm{Fr}\times_{\mathrm{Comm}_k}𝒞_k`$.

*Proof.* The product is smooth over $`𝒞_k`$, so it is reduced and is the
closure of its part over the cyclic pairs with $`k`$ distinct joint
eigenvalues $`p_1,\ldots,p_k`$. Fix such a pair. In the fibre of
$`\mathrm{Fr}`$ consider the locus where $`I`$ has colength $`a_i`$ at
$`p_i`$. The local ideals at $`p_i`$ vary in dimension at most
$`a_i-1`$ when $`a_i>0`$, by the bound in
[Pushforward, §3](flag_pushforward.md#3-the-proper-pushforward-identity).
An ideal of colength $`a`$ in the local ring of the plane needs at most
$`a+1`$ generators, so the component of $`\varphi`$ at $`p_i`$ varies in
dimension at most $`a_i+1`$. The rest of $`I`$ gives
$`2(m-\sum a_i)`$. The total is at most $`2m`$ plus the number of $`i`$
with $`a_i=0`$. This is less than $`2m+k`$ if some $`a_i`$ is positive.
Write $`Q`$ for the annihilator of $`(X,Y)`$. By Lemma 1 the points with
$`I`$ and $`Q`$ disjoint are therefore dense
in the product. For these points $`K=I\cap Q`$, so they are the frames
over the points of $`Z`$ with $`I`$ and $`Q`$ disjoint and $`Q`$ reduced.
Such points are dense in $`Z`$, and the frame bundle is smooth over
$`Z`$, so these frames are dense in it. Both sides are reduced and closed
in $`\mathrm{Fr}\times S_k`$, hence equal. ∎

A smooth map adds free variables to the completed local ring and to the
tangent cone. If $`((X,Y),I_\nu)\in 𝒞_k`$ for the operators of $`W`$, then
$`o\in Z`$, and the tangent cones of $`Z`$ at $`o`$ and of $`𝒞_k`$ at this
point become isomorphic after adding $`k^2`$ and $`2m+k`$ free variables,
respectively.

### Two Plücker charts

Let $`A,B`$ be $`3\times3`$ matrices and $`U,V`$ scalars. The affine cone
$`C(\mathrm{Gr}(3,6))`$ is the closure of the graph

```math
U\ne0,\qquad B=\mathrm{adj}(A)/U,\qquad V=\det(A)/U^2 .
```

Indeed $`(U,A,B,V)`$ are, up to order and sign, the Plücker coordinates
of the graph of $`A/U`$ scaled by $`U`$. The cone is irreducible of
dimension ten. On it

```math
AB=BA=UV,\qquad \mathrm{adj}(A)=UB,\qquad \mathrm{adj}(B)=VA.
\qquad\text{(1)}
```

**The triple (21,21;321).** Here $`k=3`$ and $`X=Y=0`$. The point
$`((0,0),I_\nu)`$ lies in $`𝒞_3`$ by the family of
[§4](#4-all-separate-corners-with-arbitrary-second-input). After a
translation of the plane making both traces zero, an ideal near
$`I_\nu`$ has quotient with basis $`1,x,y`$ and

```math
x^2=c_1+ax+by,\qquad xy=c_2+dx-ay,\qquad y^2=c_3+gx-dy,
```

where associativity gives $`c_1=2a^2+2bd`$, $`c_2=ad+bg`$ and
$`c_3=2d^2-2ag`$. In any frame put $`A=X+a`$ and $`B=Y-d`$ for the
trace-zero operators. A direct computation in this basis gives (1) with
$`U=b`$ and $`V=g`$, together with $`\mathrm{tr}\,A=3a`$ and
$`\mathrm{tr}\,B=-3d`$. These identities do not depend on the frame. Thus
$`U,A,B,V`$ and the two translations are coordinates on $`𝒞_3`$ near the
point. Since $`𝒞_3`$ is irreducible and $`U`$ is not identically zero on
it, their values lie in the product of the cone and a plane. Both have
dimension twelve and the product is irreducible, so they agree near the
point. In these coordinates the vertical operator of the plane is
$`B+q`$ with $`q`$ a free coordinate.

**The triple (211,211;3221).** Here $`k=4`$, $`X=0`$, and in the basis
$`p,a,b,d`$ of §1 the only nonzero entry of $`Y`$ is 1 in row $`b`$ and
column $`a`$. The point $`((X,Y),I_\nu)`$ lies in $`𝒞_4`$ by the
[explicit velocities](#vertical-strips-and-higher-orders) of §4. An ideal
near $`I_\nu`$ has quotient with basis $`1,y,y^2,x`$. A unique change of coordinates $`y'=y-q`$ and
$`x'=x-c_0-c_1y'`$ makes $`x'y'`$ constant. Associativity then gives

```math
\begin{aligned}
x'y'&=UV,\\ x'^2&=U(y'^2-v_2y'-v_1)+u_1x',\\ y'^3&=V(x'-u_1)+v_1y'+v_2y'^2 .
\end{aligned}
```

In any frame let $`A,B`$ be the operators of $`x',y'`$. Then
$`AB=BA=UV`$ and $`\det B=-UV^2`$, while $`u_1`$, $`v_2`$ and $`-v_1`$ are
the trace of $`A`$, the trace of $`B`$ and the second elementary symmetric
function of the eigenvalues of $`B`$. Near the point the entry
$`\theta=B_{ba}`$ is invertible. Put $`E=\{p,a,d\}`$ and
$`E'=\{p,b,d\}`$, and

```math
B'=B_{E,E'}-\theta^{-1}B_{E,a}B_{b,E'},\qquad A'=A_{E',E},\qquad
U'=\theta U,\qquad V'=\theta^{-1}V.
```

Where $`UV\ne0`$ we have $`A=UV\,B^{-1}`$ and
$`\det B=-\theta\det B'`$. The formula for the inverse of a block matrix
gives (1) for $`U',A',B',V'`$ and expresses the other entries of $`A`$ by
$`A'`$, $`UV`$ and the row and column of $`\theta`$. For instance
$`A_{E',b}=-\theta^{-1}A'B_{E,a}`$. By closure this holds on $`𝒞_4`$ near
the point. Hence the seven entries of $`B`$ in row $`b`$ or column
$`a`$, the three parameters $`q,c_0,c_1`$ and $`U',A',B',V'`$ are
coordinates on $`𝒞_4`$ near the point. As before their values lie in the
product of the cone and $`𝔸^{10}`$. Both have dimension twenty, so they
agree near the point. The vertical operator of the plane is $`B+q`$.

**The tangent cones.** Both charts are homogeneous in the cone
coordinates. The Plücker cone has no linear factor, so the free variables
in the last statement of the framed union cancel. The two tangent cones
$`\mathrm{TC}_T`$ are

```math
C(\mathrm{Gr}(3,6))\times𝔸^2,\qquad C(\mathrm{Gr}(3,6))\times𝔸^6 .
```

In Lean the comparison after adding free variables, for every supported
hook input, is
`SymFun.HookRibbon.Characters.stabilizedGerm_of_supported` in
[HookRibbonGermUnion.lean](../../StanleyConj/HookRibbonGermUnion.lean), and
`UnionCorr.S6.yPlucker` in
[S6Plucker.lean](../../StanleyConj/S6Plucker.lean) identifies the cone at
residual ranks $`(1,1)`$. The first theorem uses the admitted theorem of
Gangopadhyay, Rasul and Sebastian
([arXiv:2209.09003v2](https://arxiv.org/abs/2209.09003v2), Theorem 3.8) on
nested Hilbert schemes. The derivation above does not use it.

## 3. When a direction determines the flag

Set $`d_i=\dim D_i`$. In a local frame near $`o`$ take the matrix
of the exterior power

```math
R_i=\bigwedge^{d_i}(Y^i:𝒲\to 𝒲),\qquad 1\le i < m .
```

Use the least order of its entries in the maximal ideal, allowing
order zero. The matrix does not vanish identically, since $`Y`$ is
invertible at a generic point of $`Z`$. Write $`R_i^*`$ for the matrix of
initial forms in that common degree on the tangent cone. A change of frame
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
$`I_\nu`$, by homogeneity. It extends to the closed point
$`((0,0),I_\nu)`$ of $`𝒞_k`$. It preserves and lowers the
chosen flag throughout.

By Lemmas 1 and 2 of [the framed union](#the-framed-union) the framed
union is smooth over $`𝒞_k`$. Thus the displayed arc lifts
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
operators are the original pair. The two chain tails are
$`D,L`$. Both the second exterior power of $`Y_t`$ and the
ordinary square $`Y_t^2`$ have order one, attaining the lower bound
from their vanishing at zero. Their leading images recover $`D,L`$.
Thus the incidence has a unique-flag subset projecting onto **both**
pieces, even though that subset cannot be a single open set of the
irreducible cone.

## 5. A Grassmannian inside the hook cone

There is also a construction allowing nonzero $`X,Y`$ for all supported
hook inputs $`\nu=(a+1,1^b)`$ with $`\mu`$ nonempty. It reaches the
**coordinate** ballot flags. Its geometric input is the Lean theorem
`stabilizedGerm_of_supported` of [§2](#two-plücker-charts), with its
admitted input. After adding free variables it identifies
$`\mathrm{TC}_T`$ with the tangent cone at zero of a residual germ
$`Y_{a',b'}`$ in matrices $`A,B`$ and pivots $`U,V`$ (`Yideal` in
[HookRibbonGerm.lean](../../StanleyConj/HookRibbonGerm.lean)).
Write $`r,s`$ for the horizontal and vertical edge counts, and set
$`h=k-r-s`$, $`a'=a-r`$, $`b'=b-s`$. The skew has no square,
its $`h`$ components are ribbons and $`a'+b'=h-1`$.

Inside the residual germ set both scalar pivots and the second
matrix equal to zero. By `SymFun.HookRibbon.Circular.pivotFibre_holds`
in [HookRibbonPrefixSignatureTransfer.lean](../../StanleyConj/HookRibbonPrefixSignatureTransfer.lean),
which uses no admitted result, this leaves
all matrices $`A`$ of rank at most $`a'`$. It is a cone already, so
it is a closed subcone of the tangent cone of the residual germ. A cone
is the product of a cone without linear factor and a linear space, and
the first factor does not change when free variables are added. Hence
$`\mathrm{TC}_T`$ is the product of the tangent cone of the residual germ
and an affine space, and it contains this subcone. This argument does not
assume the residual germ itself is homogeneous.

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
remaining boxes by $`2,3,\ldots`$ in order. The assignment of flags to
cells is by pivot sets. We do not claim that these are limiting flags of
the corresponding directions. This gives all coordinate
ballot flags once per pivot set. Indeed the row and column conditions
hold by the forced choices and every prefix is ballot. Conversely
the forced choices leave only this freedom.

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
formalizations, except for the two cone theorems cited in §2 and the
pivot fibre theorem cited in §5.

The [horizontal pushforward proof](flag_pushforward.md) computes
the normalized class by forgetting the second input before localization.
It separates the bad part of the expected-dimensional normal cycle
by saturation. Disconnectedness in §1 shows why a single open
projection cannot be the general solution.
