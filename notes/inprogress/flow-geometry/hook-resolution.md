# A flow resolution for every hook with second column of height one

**13 December 2026. Written proof and exact checks.** Let
$\mu=(2,1^{k-2})$ have size $k\ge2$. Assume the ordinary
Littlewood–Richardson coefficient of $T=(\mu,\nu;\lambda)$ is positive. Put $N:=|\lambda|$ and let
n count the growing columns of $\lambda/\nu$. Work over $\mathbb C$.

**Theorem.** In the ambient space $\mathcal V_1$ of the
[ambient theorem](../../macdonald_flow_tangent_cone.md), (6), the
scheme-theoretic union tangent cone has a finite equivariant graded
free resolution indexed by decorated points of $\mathcal P_{n,1,1}$.
At each point its signed character times $q t^{k(k+1)/2}$ is the
prescribed physical edge weight, including the node monomial.
The construction gives the exterior translations of
[the resolution conjecture](../../macdonald_flow_resolution.md#9-the-flow-resolution-conjecture)
with the grading convention in §6 below. Cancelling unit pairs gives
a resolution of length $n^2+k$. This cancellation can remove labels.
We treat nonempty inputs first. Section 6 extends the statement to
the diagonal case of an empty second input. Exchanging the two inputs
transports the resolution by permuting the Hilbert factors.

The main case is a vertical strip in at least four columns.
Its cone is nonreduced. Two successive extensions give the
differentials using the rank-one conormal resolution and two
Koszul complexes. Section 4 gives all shifts, including ordinary
degrees. No stabilization is needed in this case or at three
columns. In the smooth cases §6 describes the extra identity
summands used to retain the specified ordinary grading on the
labels. The construction does not compute a minimal Betti table
in general. The [illustrated guide](guide.md) introduces the
polytope, the two K-polynomial calculations and the three corners.

## 1. Support and the residual matrix

By vertical Pieri, $s_\mu=e_{k-1} e_1-e_k$. In a vertical strip
the final cell can be the top new cell of any growing column.
Subtracting the single vertical term gives coefficient $n-1$.
Otherwise a contributing shape has exactly one horizontal adjacency,
and the final cell must be the right cell of that pair. It is at
the top of its column since a cell above it would give a second
adjacency. The coefficient is one. Hence $n\ge2$ in both cases.
See also the [one-flag lemma](../../macdonald_flow_jets.md#5-one-flag-for-each-skew-shape-with-a-specified-first-input).

Use French notation, with columns numbered from zero in the
original diagram. Set $u:=t^{-1}$, $\beta:=qu$, $V_i:=\nu'_{i+1}$
and $L_i:=\lambda'_{i+1}$. On the n growing columns put

~~~math
Z_i:=q^{1+i}u^{1+V_i},\quad X_j:=q^{-j}u^{-L_j},\quad
M_{ij}:=Z_i X_j,\quad D:=\prod_i M_{ii}=\beta^n t^k,
\quad v:=\frac{\beta^{n-1}}{D}=q^{-1}u^{k-1}.
~~~

Let $S:=\mathbb C[A,B]$ for two square matrices of size n and
$S':=S[a,b]$. Use the following coordinate weights and ordinary
degree one for every variable.

| Coordinate | $A_{ij}$ | $B_{ji}$ | a | b |
|---|---|---|---|---|
| Weight | $M_{ij}$ | $\beta/M_{ij}$ | $\beta/v$ | v |

In particular the weight of $\delta:=\det B$ is $\beta v$.
Use the signs of [the strip cone calculation](../../geometric_symmetries/hook_matrix_cone.md#1-the-support-and-a-nonzero-square-zero-class).
The matrix variety $Y_n$ is the reduced closure of

$$ b\ne0,\qquad bA=\mathrm{adj}(B),\qquad a=-\det(B)/b^2. $$

The point of interest has $a=b=0$, $B=0$ and $A=A_*$. For a
vertical strip $A_*=0$. For a single horizontal adjacency from
column $j-1$ to j, $A_*$ has its only nonzero entry 1 at $(j-1,j)$.

**Derivation.** Use the formal graph and transverse slice of
`98eda0f:notes/bdd_module.md`, Theorem 1 and Proposition 4, and
the nodal chart of `b14e0a0:notes/bdd_hook_germ.md`, §§2–5,
(6)–(10). Those arguments are written proofs. Eliminate the
rank $k-n$ block of the vertical multiplication matrix **first**.
In the block calculation of §4 of the hook germ note this means
using the invertible B block and no A block. Eliminate its two
off-diagonal blocks by row and column operations. The opposite
block is forced by the scalar product equation. Taking reduced
closures commutes with this isomorphism on the block open.
The determinant of the invertible block rescales the two pivots
by inverse units. The residual rank bounds in the hook formula are
1 and $n-2$. With the signs of the chart there take
$a=-(-1)^n U$ and $b=(-1)^n V$. Transpose both residual matrices
to put the source of the horizontal map in the row index.

Indeed let $W:=I_\nu/I_\lambda$ and let x and y act by moving
right and up. The residual horizontal matrix maps $W/yW$ to
$\ker y$ at the point. Its source basis consists of the bottom
new cells and its target basis of the top new cells. The coefficient
weight from i to j is q times the source weight divided by the
target weight, exactly $M_{ij}$. Multiplication by x gives the
matrix $A_*$ above. The determinant unit has weight one, and (8)
of the hook germ note gives the two indicated pivot weights.

## 2. The ambient coordinates and the linear equations

Write M for the sum of the $M_{ij}$, and
$\overline R:=\beta R^\vee$ for the twisted dual of a character R.
Write $\Pi$ for the character of the $k-1$ independent linear
equations with weights

$$ q,\quad u,u^2,\ldots,u^{k-2}. $$

An empty range contributes nothing. For a vertical strip the cone
in $\mathcal V_1$ is the product of the matrix tangent cone at
zero and a free affine space of dimension $2N-n^2-1$, with these
additional zero coordinates. Thus we extend a matrix resolution
by the free variables and tensor with the Koszul complex on $\Pi$.

Here is the character calculation, including the case $A_*\ne0$.
Let $D_0:=\mathrm{End}_{\mathbb C}(W)$,
$H:=\mathrm{End}_{\mathbb C[y]}(W)$ and
$E:=\mathrm{End}_{\mathbb C[x,y]}(W)$ in the coefficient convention.
Use $I=H-E$ for the orbit image in the ambient theorem and $L_0$
for its free nested factor. Let J denote the coordinate changes C,D
of the nodal chart. Their weights are $qu^{-i}$ for $0\le i < k-2$
and u. The other chart parameters are the two pivots and the
coefficients of the monic polynomials, of character $\Pi$. In
particular $T_\mu=J+\Pi+\beta/v+v$.

The eliminated vertical block has character $uD_0-\overline M$.
It contains all vertical entries except those from top to bottom.
The conjugation orbit has character $D_0-E$. From (6) of the
ambient theorem and $H-uH^\vee=(1-u)D_0$ we get

~~~math
\begin{aligned}
\mathcal V_1+(D_0-E)
 &=L_0+T_\mu+(M-I)+uH^\vee+(D_0-E)\\
 &=L_0+J+(uD_0-\overline M)
   +(M+\overline M+\beta/v+v)+\Pi .
\end{aligned}
\tag{1}
~~~

For a vertical strip the orbit directions lie in the smooth
block parameters by §5 of the hook germ note. They can be removed
there. The formal product gives a product of tangent cones since
the formal isomorphism preserves maximal-ideal powers. To identify
the embedding, split off the kernel on degree-one coordinates
and extend an equivariant identification on the cotangent spaces
to the polynomial rings. The associated graded rings are generated
in degree one. Thus the remaining ambient difference in (1) consists
of actual linear equations. For a single adjacency the orbit can
also use the rank-one matrix directions. The point is smooth,
as shown in §6, so subtracting the same orbit in (1) and the
tangent character determines the normal representation directly.
This argument uses neither Claim K nor equality of Euler products.

For the original ambient product of Hilbert tangent spaces,
[the ambient theorem](../../macdonald_flow_tangent_cone.md), (5)–(7),
removes the zero coordinates $C+P_1$ and adds $\overline I$ to
give $\mathcal V_1$. For vertical strips $I=0$. Tensor the result
with the Koszul complex on $C+P_1$ to return to the original space.
For a single adjacency use the linear normal space in §6, remove
$\overline I$ and restore $C+P_1$. The prescribed point weights
refer throughout to $\mathcal V_1$.

## 3. The free terms from the polytope

Use Theorem 1 and §§3–4 of the [one-vertex construction](../../macdonald_flow_resolution.md)
at `587d6b5`. Let $I_2(A)$ be the ideal of two-by-two minors and set

$$ K:=(I_2(A),AB,BA),\qquad L:=S/(K,\delta),\qquad m:=2n-1. $$

Write F for that finite S-free resolution of L. A point consists
of a binary direct mask P and two nonnegative through margins
$\rho,\sigma$ of equal total. Adding P's row and column sums gives
the total margins r,c. They must be row and column sums of some
binary matrix. Count the point once. Let h be the number of
positive entries of the two through margins together.

| Condition | Range | Copies | Homological degree |
|---|---|---|---|
| $h>0$ | $0\le p < h$ | $\binom{h-1}{p}$ | $\lvert P\rvert+m-p$ |
| $h=0$ | $0\le p < n$ | 1 | $\lvert P\rvert+m-2p$ |

The torus character and ordinary generator degree are

$$ \frac{\beta^{m-p}}{D} Z^r X^c,\qquad 2(m-p)-n+\sum_i r_i. $$

The differential starts with the graph equations $A_{ij}-y_i x_j$
on the resolution of the rank-one locus with image line y and
the critical equations of $x^{\mathsf t}By$. Take the Čech complex
of the standard projective charts. Eliminate boundary pairs first
in the Čech direction, then at infeasible margins in the reduction
modulo the variables, as in the cited proof. This gives polynomial
maps, with choices of splittings. For the second elimination the
ordinary shift is bounded below and substitutions with nonconstant
coefficients strictly lower it. Thus only finitely many lower shifts
are needed for any retained generator.

## 4. Vertical strips in four or more columns

In this range the [scheme ideal theorem](../../geometric_symmetries/hook_matrix_cone.md#4-the-quadrics-generate-the-scheme-ideal)
identifies the matrix tangent cone ring with

~~~math
G:=S'/(bA,\ AB+ab\,1_n,\ BA+ab\,1_n,\ I_2(A)).
~~~

The class of ab is nonzero and square-zero. In particular the two
pivots do not form a regular sequence on this cone. Put $Q:=G/(b)$.
Write $[w,d]$ on a module or complex for multiplication of generator
weights by w and addition of d to ordinary degree. A list of variables
such as A in an ideal means all its entries.

**The two extensions.** There are homogeneous short exact sequences

~~~math
\begin{aligned}
0&\longrightarrow [v,1]\,S'/(A,ab)
  \xrightarrow{\,b\,}G\longrightarrow Q\longrightarrow0,\\
0&\longrightarrow [\beta v,n]\,S'/(A,b)
  \xrightarrow{\,\delta\,}Q\longrightarrow L[a]\longrightarrow0 .
\end{aligned}
\tag{2}
~~~

In the last term b acts by zero. For the first injection, $bA=0$
and multiplying the product equation by b gives $ab^2=0$.
Modulo $(A,ab)$ a proposed multiplier of b has a unique expression
$f(a,B)+b g(b,B)$. Restriction to $a=A=0$ forces $f(0,B)=g=0$.
For invertible B substitute $b=\epsilon$,
$A=-a\epsilon B^{-1}$ over the dual numbers $\epsilon^2=0$.
The equations hold and the coefficient of $\epsilon$ forces
$f(a,B)=0$. This proves the claimed annihilator. In Q, multiplying
$AB=0$ by the adjugate gives $A\delta=0$. Setting $A=0$ shows
there are no further relations on $\delta$ over $\mathbb C[a,B]$.
Finally $Q/(\delta)=L[a]$. These are the filtration quotients of
[the strip cone proof](../../geometric_symmetries/hook_matrix_cone.md#5-the-four-filtration-quotients)
with its two b layers combined.

**Construction.** Use $\mathcal K$ for a Koszul complex. Extend F
to $S'$ and use the following free modules in each homological degree,
before adding the free variables and the equations $\Pi$ of §2.

~~~math
\boxed{
\mathcal G_i =
   (F\otimes\mathcal K(b))_i
   \oplus [\beta v,n]\,\mathcal K(A,b)_i
   \oplus [v,1]\,\mathcal K(A,ab)_i .
}
\tag{3}
~~~

All three diagonal differentials are known. The first resolves
$L[a]$ since b is a new variable. The other two resolve the
injections' source modules since A followed by b or by ab is
a regular sequence in the polynomial ring. The two new summands
both use **zero through flow**. Their exterior A labels specify
the mask P. The final binary choice in each is b or ab respectively.

Here is a recursion for the off-diagonal maps. Apply it first to
the second sequence of (2) to build a resolution of Q, then to
the first to build one of G. For an extension with submodule
resolution U and quotient resolution V, lift the augmentation
of $V_0$ to the middle module on its free basis. Together with
the given injection on $U_0$ this is the middle augmentation.
For $y\in V_1$ the lift of $d_V y$ lies in the submodule.
Choose $h_1 y$ in $U_0$ mapping to its negative. For $i\ge2$ solve

~~~math
d_U h_i y=-h_{i-1}d_V y,\qquad
d_i(x,y)=(d_U x+h_i y,\ d_V y).
\tag{4}
~~~

The right side is a cycle by the preceding equation, so exactness
of U gives the lift. Use a homogeneous basis and solve for the
coefficients of homogeneous polynomials of the required degrees
and torus weights. These are finite linear systems. The maps
on the basis extend polynomial-linearly. The resulting sequence
of augmented complexes is termwise split and its two outer
complexes are exact. This proves exactness of the middle one.

For example, lift 1 by 1. In the extension by $\delta$, a relation
$\det B$ lifts to the negative of the generator of the new
summand. In the extension by b, the relations $(AB)_{ii}$ and
$(BA)_{ii}$ require coefficient $+a$ on the new generator.
The first relation
is then $(AB)_{ii}+ab=0$. The relations $A_{ij} b=0$ and
$ab^2=0$ enter in the submodule differential. This explains where
the nonreduced structure enters the resolution.

**Ordinary grading.** Let x mark ordinary degree and use
$\Delta(x):=\prod_{ij}(1-xM_{ij})$. Let $K_L(x)$ denote the
numerator from F with ordinary degrees included. Formula (3) gives

~~~math
K_G(x)=(1-xv)K_L(x)
  +\big[x^n\beta v(1-xv)+xv(1-x^2\beta)\big]\Delta(x).
\tag{5}
~~~

The terms at $\beta v$ in degrees n and three have opposite signs.
They cancel on forgetting ordinary degree. Replacing the two
extensions by the old regular section misses this difference.
For example, setting the torus weights to one and dividing out
the codimension factors gives the identity of Hilbert numerators
over a denominator of power equal to the dimension,

$$ h_G(x)=h_L(x)+x+x^2+x^n. $$

Thus the cone multiplicity exceeds that of the rank-one conormal
by three. Free variables and additional independent linear
equations preserve this h-polynomial.

## 5. Three columns and the signed contribution at one point

At $n=3$ the residual variety is homogeneous. The proof for
[three corners](../../macdonald_flow_resolution.md#6-lifting-to-the-three-corner-tangent-cone)
applies for arbitrary heights and gaps, since §1 gives the same
matrix variety with the indicated weights. In the notation of that
note, cutting both pivots resolves the ring R of circular complexes
of ranks at most 1 and $n-2$. Its resolution has terms

~~~math
\mathcal R_i=F_i\oplus[v,n-2]\, F_{i-1}
       \oplus[v,n-2]\,\mathcal K(A,\delta)_i .
\tag{6}
~~~

Use the two mapping cones of §5 of that note. Lift modulo the
regular sequence a,b as in §6 there. In detail, start with lifts
of the free generators of degree zero mapping onto the cone ring.
The syzygy sequence remains exact modulo a,b since higher Tor of
the ring against the section vanishes. It also gives the corresponding
vanishing for the next syzygy. Lift the specified generators of that
syzygy, and continue. Graded Nakayama at each stage gives generation
and gives zero kernel at the last step. This constructs the maps
with the prescribed reduction. The labels and all degrees in (6)
are retained.

**Pointwise comparison for every n.** Let $z:=\beta^{-1}$ and
$S_h:=(1-z)^{h-1}$ for $h>0$. Set $S_0:=1+z+\cdots+z^{n-1}$.
Remove the common signed monomial $(-1)^{|P|}Z^r X^c$ for one
forward point. From §3 the remaining contribution of F is

$$ L_h:=-\frac{\beta^{2n-1}}{D}S_h. $$

The factor from the first block of (3) is $1-v$. The other
blocks contribute only when $h=0$, and their sum at each mask is

$$ \beta v(1-v)+v(1-\beta)=v(1-\beta v). $$

This is exactly the last block of (6) after taking Euler
characters. Write $e(\Pi):=(1-q)\prod_{i=1}^{k-2}(1-u^i)$.
Substituting D and v from §1 gives

~~~math
\begin{aligned}
&q t^{k(k+1)/2} e(\Pi)
  \big((1-v)L_h+\mathbf 1_{h=0} v(1-\beta v)\big)\\
&\qquad=(q-1)\prod_{i=1}^{k-2}(t^i-1)
 \big((qt^{k-1}-1)\beta^{n-1} S_h-\mathbf 1_{h=0}(t^k-1)\big).
\end{aligned}
\tag{7}
~~~

The right side is the one-vertex edge formula of
[the resolution note](../../macdonald_flow_resolution.md), §2,
before summing over points. Neither side divides by a direct
Euler factor. In particular this equality applies at a trivial
slot in §6. Each mask adds its cardinality to homological and
ordinary degree and the product of its slot weights to the
character. All other decorations depend only on the through
margins. This gives the exterior translations before cancellation.

## 6. Two smooth cases

### A vertical strip in two columns

For $n=2$ the graph equations give $B=b\mathrm{adj}(A)$ and
$a=-\det A$. Thus the matrix tangent cone at zero has ideal $(B,a)$.
In contrast, the circular section in (6) has ideal $(B,\det A)$.
Here $v=\beta/D$ and a has weight D, so the two last equations
have the same torus weight and different ordinary degrees.

Use (6) at $n=2$, where the ratio shift has ordinary degree zero.
Split it into unit pairs and the minimal resolution
$\mathcal K(B,\det A)$. This can be done by cancelling nonzero
constant entries and comparing with the Koszul resolution. Indeed
a comparison lifting the identity in both directions is inverse
up to homotopy, hence inverse modulo the variables for the two
minimal resolutions. It is then an isomorphism by graded Nakayama.
Work in each refined weight and homological degree when matching
the resulting bases to the original labels. Replace the determinant
in the minimal complex by a and keep every unit pair. This gives
a resolution of the actual cone. Of the minimal generators exactly
16, one for each subset of the four B entries, change ordinary
degree by one. The last paragraph of this section specifies how
to keep the old label degrees as well.

### A single horizontal adjacency in any number of columns

Let O denote the entries of M in the pivot row or column, counting
the pivot once. The tangent cone is a linear subspace in
$\mathcal V_1$ with normal character

$$ \Pi+v+(M-O)+\overline O. $$

To see this directly for $n\ge3$, differentiate $bA=\mathrm{adj}(B)$
at $A_*$ to get the equation on b. The two product equations kill
the corresponding column and row of the B variation. The two-rowed
minors of A equal signed complementary minors of B times a.
The right sides have order at least two. The derivatives of the
minors involving the pivot kill exactly the A variations outside
the pivot row and column. These independent equations number
$n^2+1$, the codimension of $Y_n$ by its dense chart. This proves
smoothness. For $n=2$ differentiate the graph of the preceding
paragraph. The weight of a is the single complementary A weight
and the weight of b is the complementary B weight, since the pivot
has weight one. This gives the same normal character. Apply (1)
to remove smooth orbit variables and include $\Pi$.

We can obtain the Koszul generators by evaluating the **flow
differential**. Use (3) as a resolution of the auxiliary quadratic
ring in §4 for any $n\ge2$. The proof of (2) works in all these
sizes for that ring, as does the rank-one incidence lemma of
[the strip proof](../../geometric_symmetries/hook_matrix_cone.md#4-the-quadrics-generate-the-scheme-ideal).
On the open set where the pivot of A is invertible, b vanishes,
$\delta=0$ follows from $AB=0$, and the auxiliary ring is the
smooth rank-one conormal times the free a coordinate. Its normal
weights are precisely $v+(M-O)+\overline O$. This use of (3)
does not identify the auxiliary ring at zero with the matrix
tangent cone for two or three columns.

Evaluate its matrices at $(A_*,0,0,0)$ and split the resulting
complex of vector spaces, within each homological degree and
torus weight, into pairs and homology. The latter is the exterior
algebra on those normal coordinates. Indeed on the pivot chart
the equations are independent parameters after row and column
elimination. Their local Koszul resolution computes the same
Tor against the point. Equivalently the first derivatives of the
flow differential induce the Koszul differential on that homology.
To check this, differentiate the chain map to the local Koszul
resolution. The terms involving the derivative of the comparison
map vanish on homology. The comparison induces an isomorphism
there since the two free resolutions are homotopy equivalent.

Choose the matching normal linear forms in the ambient cone and
use the Koszul differential on the homology summands. Restore the
split pairs with identity maps and tensor by the complex on $\Pi$.
This gives a torus-equivariant resolution with exactly the original
homological degrees and weights of the decorations. Homogeneous
basis labels can be assigned by any matching of the multiplicities
in each homological degree and torus weight. The point is fixed
for the physical torus, which makes this matching possible.

### The empty second input

If $\nu=\varnothing$, support forces $\lambda=\mu$ and n is two.
The union is the diagonal of the two nonempty Hilbert factors,
so its cone is linear with normal character $T_\mu$. Define the
extension of $\mathcal V_1$ by removing the normal slots $P_1$
and adding $\overline I$ as zero coordinates. Here $C=0$ and

~~~math
P_1=\sum_{i=0}^{k-3} q u^{-i},\qquad
I=1+qu^{2-k},\qquad M-O=\beta/v,\qquad O=I+q .
~~~

Indeed the long y-chain gives all the high levels. The horizontal
map sends its bottom to the single short cell. The two commutator
directions are given by rescaling one chain and sending the short
cell to the top of the long chain. These span since the y-centralizer
has dimension $k+2$ and the simultaneous centralizer has dimension
k by cyclicity. The other two identities follow by writing out M.
Since $J=P_1+u$ we obtain

$$ T_\mu-P_1+\overline I=\Pi+v+(M-O)+\overline O. $$

Thus the very same rank-one construction applies. In the original
ambient the normal equations are just the differences of the
corresponding coordinates.

### Retaining strict ordinary degrees

There is a distinction between two grading requirements. In the
smooth cases the preceding recipes already give graded complexes
by putting each linear Koszul generator in ordinary degree one
and the members of a unit pair in equal ordinary degree. A label
may thereby change its ordinary degree, since evaluation at a
nonzero pivot forgets this grading. To impose the additional
`MacdonaldFlow.Cone.ExteriorLabels` condition, make the following
finite correction **only at mismatches**, before tensoring by
$\mathcal K(\Pi)$.

* If the endpoints of a split pair have different prescribed
  ordinary degrees, pair each endpoint with a new copy at the
  opposite endpoint's homological degree and its own ordinary
  degree. Use the identity in both pairs.
* If a Koszul basis element of homological degree i needs a
  different ordinary degree, use a new copy in the Koszul
  complex at the correct degree. Keep the old labelled generator
  with its prescribed degree and pair it by the identity with
  a new copy in degree $i+1$ of the same ordinary degree.

In either case the two new copies have equal torus weights and
opposite signs. Give both the saturated through margins consisting
of n at each endpoint and empty direct mask. The all-ones table
is feasible and no other mask is possible at those through margins.
Thus (7) is unchanged at **every** point and the exterior rule
holds with the original ordinary shifts everywhere else. This
uses the [saturated label](../../macdonald_flow_stabilization.md#3-realizing-the-lists-by-a-single-exact-complex)
only to correct grading changes. At two vertical columns it adds
32 generators to 640. The identity summands are choices, and no
minimality or locality of these correction maps is claimed.

## 7. Shortening the complex

The large flow tables are useful for the character. One can
cancel unit entries in F **before** performing either extension.
We show the resulting resolution of L has length at most $n^2$.
The argument bounds the homology in every degree, without requiring
a degeneration of a spectral sequence.

Let $P=\mathbb P^{n-1}$ in this section, $d=n-1$ and
$E_0=\mathrm{Tot}(\mathcal O_P(-1)^{\oplus n})$ as in
[the construction of F](../../macdonald_flow_resolution.md#3-a-resolution-before-imposing-the-margin-bound).
Put $K_0:=\ker(\mathcal O_P^n\to\mathcal O_P(1))$ and
$R_0:=K_0^{\oplus n}$ of rank $l=n(n-1)$. Reduce the resolution
modulo all entries of A and B. By (6)–(7) of that construction,
the critical differential vanishes and the graph homology sheaves
are the exterior powers of the redundant equations $R_0$ on the
zero section. Consequently the only possible contributions to Tor
are subquotients of

~~~math
H^i\left(P,\ \bigwedge^j R_0\otimes\bigwedge^p T\right),
\qquad T:=\Omega^1_{E_0}|_P,\qquad
\text{homological degree }m-p+j-i .
\tag{8}
~~~

We have $T=\Omega_P^1\oplus\mathcal O_P(1)^{\oplus n}$ by the
zero section. In particular $\det T$ is trivial after forgetting
the torus, and $\det R_0=\mathcal O_P(-n)$. By complementary
exterior powers the bundle in (8) is the dual of

$$ \bigwedge^{l-j}R_0\otimes\bigwedge^{m-p}T $$

twisted by $\mathcal O_P(-n)$. Split the second exterior power
according to the number f of factors from $\Omega_P^1$.
Each summand before dualizing is a sum of copies of

$$ \bigwedge^{l-j}R_0\otimes\bigwedge^f K_0\otimes\mathcal O_P(m-p-2f). $$

Here we used the projective Euler sequence, or simply the kernel
of evaluation of linear forms on a line. Resolve each exterior
power of a kernel by exterior powers of the source and symmetric
powers of the quotient. This is exact by locally splitting the
surjection and applying the homogeneous strands of the Koszul
complex. The tensor product gives a coresolution of length
$l-j+f$, with line bundles of degree $m-p-2f+s$ in position s.
All degrees are at least $-f\ge-d$. Dualize and twist by
$\mathcal O_P(-n)$. Every resulting line bundle has strictly
negative degree, so its only possible cohomology is in degree d
by [Stacks Project, Lemma 30.8.1](https://stacks.math.columbia.edu/tag/01XT).
It follows that $i\ge d-(l-j+f)$ for every nonzero contribution.
Since $f\le m-p$, we obtain

$$ m-p+j-i\le m+l-d=n^2. $$

After unit cancellation a graded free resolution has zero
differential modulo the variables, so this bounds its length.
The two extra Koszul complexes in (3) have length $n^2+1$.
Tensoring F by the b complex adds one and extensions take the
maximum of the lengths. The same bound follows in (6) by its
single shift and the length of the last complex. For (6), cancel
the pairs in F before the two mapping cones and lift at three
columns. Both smooth cases use the linear Koszul resolution.
Adding $\Pi$ gives length at most $n^2+k$.

This is the codimension and hence the least possible length.
Indeed localize at a minimal prime of that height. The localized
quotient has finite length and a nonzero socle. A Koszul resolution
of the residue field on a regular system of parameters of the
localized polynomial ring detects this socle in top Tor. In the
original Hilbert ambient space the analogous length is $2N$.
The shortened complexes certify Cohen–Macaulayness of these cones.
They need not retain the separate point identities of (7).

## 8. Verification and scope

Run the [exact checker](../../../tools/check_flow_hook_resolution.py)
at the repository root with SageMath 10.9.

~~~sh
sage -python -B tools/check_flow_hook_resolution.py --columns 5 --size 13
~~~

The run on 13 December 2026 passed. It tested the support rule on
13,427 triples with contained second input, both inputs nonempty,
matched sizes and output size at most 13 by dual Jacobi–Trudi.
Of the 5,795 supported triples, 3,033 had one adjacency. Vertical
strips occupied two, three and four columns in 2,076, 651 and 35
cases respectively. For all supported triples the script compared
(1) with the explicit block weights and checked the smooth normal
calculation where applicable. A separate run within the same command
tested 371 empty-input candidates and verified the diagonal formulas
on all 12 supported ones. It also checked (7) as a Laurent
identity in two variables for every $2\le n\le k\le13$ and every
$h=0,2,\ldots,2n$, giving 884 comparisons.

| n | Forward points | Generators in F | Vertical matrix generators | Multiplicity |
|---|---:|---:|---:|---:|
| 2 | 88 | 304 | 672 | 1 |
| 3 | 26,732 | 293,736 | 588,496 | 42 |
| 4 | 68,186,336 | 2,647,195,456 | 5,294,653,056 | 287 |
| 5 | 1,207,107,609,912 | 170,660,831,139,920 | 341,321,796,497,568 | 2,208 |

The counts use sorted margin orbits with their labelled multiplicities.
The matrix counts precede the tensor product with the complex on
$\Pi$. Sage compared the graded numerators from these counts with
Gröbner calculations on the conormal and matrix ideals over the
rationals. At four and five columns it checked the two extension
identities separately in ordinary degree and the final formula
also at degrees $(2,1,2)$ and $(1,2,1)$ for A, B and b, with a of
the complementary degree. These tests check graded numerators and
annihilator relations. They do not build the large polynomial
matrices or test exactness of those matrices by computer.

The inputs to this written proof are the local hook graph,
the scheme ideal of the strip cone and the one-vertex conormal
resolution cited above. There is no new Lean proof of these inputs
or of the theorem. The open Lean predicate for all triples remains
`MacdonaldFlow.Cone.FlowResolutionConjecture`. The argument here
uses one intermediate vertex throughout. For more than one vertex
the construction of the analogues of (2) and the exactness of the
word complexes are separate questions.
