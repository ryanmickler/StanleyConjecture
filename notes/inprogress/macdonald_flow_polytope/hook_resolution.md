# A flow resolution for every hook with second column of height one

**13 December 2026, revised 14 December 2026. Written proof and exact checks. No Lean proof.**
Work over $ℂ$. Let $\mu=(2,1^{k-2})$ with $k\ge2$, and let
$T=(\mu,\nu;\lambda)$ have positive ordinary Littlewood–Richardson
coefficient. Put $N:=|\lambda|$. A growing column is a column of
$\lambda$ that contains a cell of $\lambda/\nu$, and $n$ is the number
of growing columns. For this first input there is $R=1$ cell outside
the first column and the second column has height $s=1$, so the flow
polytope is $𝒫_{n,1,1}$, with one intermediate vertex and one level of
direct slots (§3).

The [comparison with Mickler's lattice sum](hook_triangulation.md)
proves in Lean that the signed sum over the lattice points of
$𝒫_{n,1,1}$ equals a sum over the open faces of any triangulation of
Mickler's cone. Using Claim K, Lean also identifies this sum with
$qt^{k(k+1)/2}$ times the K-polynomial of $\mathrm{TC}_T$ in $𝒱_1$.
These are identities of total characters. That note counts the ones in
the first input, so its k is $k-2$ here. The pointwise identity (7), the
resolution and its maps below have no Lean proof.

For a triangulation of Mickler's cone with a maximizing cost, the
[chain cancellation note](hook_chain_cancellation.md) cancels the
matched pairs of generators in this resolution simultaneously. Each
pair consists of two generators of equal shift joined by a unit entry
of the differential. The generator counts and pointwise identities
below refer to the resolution before these cancellations.

**Theorem.** Assume $\nu$ is nonempty. In the ambient representation
$𝒱_1$ of the [ambient theorem, (6)](ambient_theorem.md#3-changing-the-ambient-space-of-the-actual-cone),
the coordinate ring of the scheme-theoretic union tangent cone
$`\mathrm{TC}_T`$ has a finite torus-equivariant graded free resolution
whose free generators are indexed by decorated points of $`𝒫_{n,1,1}`$.
A decorated point is a lattice point of the polytope together with the
index of a free generator over it, as listed in (3) and (6). At each
lattice point the alternating character of its generators times
$qt^{k(k+1)/2}$ equals the physical edge weight of the point, including
the node monomial $Z^{r}X^{c}$. The generators satisfy the exterior
condition of the
[flow resolution conjecture](one_vertex_resolution.md#9-the-flow-resolution-conjecture),
with the grading convention of §6. Section 6 also treats the case
$\nu=\varnothing$. Exchanging the two inputs transports the resolution
by permuting the Hilbert factors.

The status of the parts is as follows.

- **Written proof.** Sections 1–6 prove the theorem. For a vertical strip
  in at least four growing columns the cone is not reduced, and §4
  builds the differentials from the one-vertex resolution of the rank-one
  conormal variety by two extensions with Koszul complexes. Section 4
  gives all shifts, including ordinary degrees. This case and the case of
  three columns need no stabilization. In the smooth cases §6 adds
  identity pairs so that every label keeps its prescribed ordinary
  degree. An identity pair is a direct summand consisting of two free
  generators of equal shift in adjacent homological degrees, with the
  identity as differential. The construction does not compute a
  minimal Betti table in general.
- **Length after cancellation.** Section 7 proves that the cone is
  Cohen–Macaulay. The shortest free resolution has length $n^2+k$ in
  $𝒱_1$ and $2N$ in the original Hilbert ambient space. Cancelling
  pairs of generators joined by a nonzero constant entry can remove
  labels, so the length bound concerns resolutions without a prescribed
  labelling. This is a written proof. For $n=2,3$ the exact Tor
  computation of [the chain cancellation check](hook_chain_cancellation.md#6-generator-counts-and-exact-checks)
  confirms that the conormal ring of §3 has projective dimension
  $n^2$. No computation checks the length for the cone itself.
- **Inputs.** The proof uses written results in two notes on the
  unpushed local branch `codex/stanley-83`, the scheme ideal theorem of
  [the hook matrix cone](../../geometric_symmetries/hook_matrix_cone.md#4-the-quadrics-generate-the-scheme-ideal)
  and the [one-vertex resolution](one_vertex_resolution.md#1-the-complex-indexed-by-flows).
  Section 8 lists them.
- **Exact checks.** `checks/check_flow_hook_resolution.py`, run on
  13 and 14 December 2026, tests the support rule, the character identities,
  the pointwise identity (7) and the graded numerators for up to five
  columns (§8). It does not construct the large polynomial matrices.
- **Lean.** There are no Lean declarations for this construction. The
  Lean predicate `MacdonaldFlow.Cone.FlowResolutionConjecture` is not
  proved for this family.

The [illustrated guide](three_computations.md) introduces the polytope,
the two K-polynomial calculations and the three corners.

## 1. Support and the residual matrix

**Support.** By the Pieri rule for $e_1$, $s_\mu=e_{k-1}e_1-e_k$.
A vertical strip is a skew diagram with at most one cell in each row. A
horizontal adjacency of $\lambda/\nu$ is a pair of its cells adjacent in
one row. If $\lambda/\nu$ is a vertical strip, the last cell added in
the term $e_{k-1}e_1$ can be the top new cell of any growing column.
Subtracting the single term from $e_k$ gives coefficient $n-1$.
Otherwise a contributing skew diagram has exactly one horizontal
adjacency, and the last cell must be the right cell of that pair. It is
at the top of its column, since a cell above it would give a second
adjacency. The coefficient is then one. In both cases $n\ge2$. See also
the [one-flag lemma](lattice_flags.md#5-one-flag-for-each-skew-shape-with-a-specified-first-input).

**Nodes and weights.** Use French notation and number the columns of
the original diagram from zero. Set $u:=t^{-1}$ and $\beta:=qu$. For a
growing column $`i`$ put $`V_i:=\nu'_{i+1}`$ and $`L_i:=\lambda'_{i+1}`$. On
the $n$ growing columns put

```math
Z_i:=q^{1+i}u^{1+V_i},\quad X_j:=q^{-j}u^{-L_j},\quad
M_{ij}:=Z_i X_j,\quad D:=\prod_i M_{ii}=\beta^n t^k,
\quad v:=\frac{\beta^{n-1}}{D}=q^{-1}u^{k-1}.
```

These are the physical nodes of the
[ambient theorem, §2](ambient_theorem.md#2-the-direct-edges-and-the-chain-maps),
and $M_{ij}$ is the monomial $m_{ij0}$ of the direct slot from source
$j$ to sink $i$.

Let $S:=ℂ[A,B]$ be the polynomial ring in the entries of two square
matrices of size $n$, and $S':=S[a,b]$. Every variable has ordinary
degree one, and the torus weights are as follows.

| Coordinate | $A_{ij}$ | $B_{ji}$ | $a$ | $b$ |
|---|---|---|---|---|
| Weight | $M_{ij}$ | $\beta/M_{ij}$ | $\beta/v$ | $v$ |

In particular $\delta:=\det B$ has weight $\beta v$. Use the signs of
[the hook matrix cone, §1](../../geometric_symmetries/hook_matrix_cone.md#1-the-support-and-a-nonzero-square-zero-class).
The matrix variety $Y_n$ is the reduced closure of

$$ b\ne0,\qquad bA=\mathrm{adj}(B),\qquad a=-\det(B)/b^2. $$

The point of interest has $a=b=0$, $B=0$ and $A=A_0$. For a vertical
strip $A_0=0$. For a single horizontal adjacency between consecutive
growing columns $j-1$ and $j$, the only nonzero entry of $A_0$ is $1$,
in position $(j-1,j)$.

**Derivation.** Two notes on the unpushed local branch
`codex/stanley-83` give the local model. They are written proofs and
can be read with `git show <commit>:notes/<file>.md`. The note
`bdd_module.md`, *The union germ from the module of a skew diagram*
(commit `98eda0f`), Theorem 1 and Proposition 4, gives the formal graph
and a transverse slice. The note `bdd_hook_germ.md`, *The union germ
and both limit dimensions for an arbitrary hook* (commit `b14e0a0`),
§§2–5, (6)–(10), gives a chart at the hook with matrices $A,B$ and two
pivot scalars $U,V$.

In that chart, eliminate the block of rank $k-n$ of the matrix of
multiplication by $y$ first. In the block calculation of §4 of the hook
germ note this means using the invertible $B$ block and no $A$ block.
Eliminate its two off-diagonal blocks by row and column operations. The
scalar product equation then determines the opposite block. Taking
reduced closures commutes with this isomorphism on the open set where
the block is invertible. The determinant of the invertible block
rescales the two pivots by inverse units. The residual ranks in the
hook formula are at most 1 and $n-2$. With the signs of that chart put
$a=-(-1)^n U$ and $b=(-1)^n V$. Transpose both residual matrices so that
the row index is the source of the horizontal map.

For the weights, let $W:=I_\nu/I_\lambda$ be the skew module, with basis
the cells of $\lambda/\nu$. Multiplication by $x$ moves a cell one step
right and multiplication by $y$ one step up, and a step leaving
$\lambda/\nu$ gives zero. The residual horizontal matrix maps $W/yW$ to
the kernel of $y$. Its source basis consists of the bottom new cells of
the growing columns and its target basis of the top new cells. The
coefficient weight of an entry from $i$ to $j$ is $q$ times the weight
of the source cell divided by the weight of the target cell, which is
$M_{ij}$. Multiplication by $x$ gives the matrix $A_0$ above. The
determinant unit has weight one, and (8) of the hook germ note gives the
weights of the two pivots.

## 2. The ambient coordinates and the linear equations

Write $M:=\sum_{i,j}M_{ij}$ for the character of the $n^2$ direct slots.
For a character $\chi$ let $\chi^\vee$ invert every weight and write
$\overline{\chi}:=\beta\chi^\vee$ for the twisted dual. Write $\Pi$ for
the character of the $k-1$ independent linear equations with weights

$$ q,\quad u,u^2,\ldots,u^{k-2}. $$

An empty range contributes nothing. For a vertical strip the cone in
$𝒱_1$ is the product of the tangent cone of $Y_n$ at zero, a free affine
space of dimension $2N-n^2-1$, and the zero coordinates of $\Pi$. Thus a
resolution of the matrix tangent cone, extended by the free variables
and tensored with the Koszul complex on $\Pi$, resolves the cone.

The following character calculation includes the case $A_0\ne0$. Let
$`D_0:=\mathrm{End}_{ℂ}(W)`$, $`H:=\mathrm{End}_{ℂ[y]}(W)`$ and
$E:=\mathrm{End}_{ℂ[x,y]}(W)$, with weights in the coefficient
convention above. As in the
[ambient theorem, §3](ambient_theorem.md#3-changing-the-ambient-space-of-the-actual-cone),
$I$ is the image of the infinitesimal change of frame, of character
$H-E$, and $L_0$ is the free factor of the nested pair. Let $\Gamma$ be the
character of the $k-1$ chart coordinates named $C$ and $D$ in (9) of the
hook germ note. Their weights are $qu^{-i}$ for $0\le i < k-2$ and $u$.
The other chart parameters are the two pivots and the coefficients of
the monic polynomials, of character $\Pi$. In particular the tangent
space of the first Hilbert scheme at $\mu$ has character

$$ T_\mu=\Gamma+\Pi+\beta/v+v. $$

The eliminated vertical block has character $uD_0-\overline{M}$. It
contains all vertical entries except those from a top cell to a bottom
cell. The conjugation orbit has character $D_0-E$. Equation (6) of the
ambient theorem and the trace identity $H-uH^\vee=(1-u)D_0$ give

```math
\begin{aligned}
𝒱_1+(D_0-E)
 &=L_0+T_\mu+(M-I)+uH^\vee+(D_0-E)
 \\ &=L_0+\Gamma+(uD_0-\overline{M})
   +(M+\overline{M}+\beta/v+v)+\Pi .
\end{aligned}
\qquad\text{(1)}
```

For a vertical strip the orbit directions are among the smooth block
parameters, by §5 of the hook germ note, and can be removed there. The
formal product gives a product of tangent cones, since the formal
isomorphism preserves the powers of the maximal ideal. To identify the
embedding, split off the kernel on the coordinates of degree one and
extend an equivariant identification of the cotangent spaces to the
polynomial rings. The associated graded rings are generated in degree
one. Hence the remaining ambient difference in (1) consists of actual
linear equations. For a single adjacency the orbit can also use the
rank-one matrix directions. The point is then smooth (§6), so
subtracting the same orbit in (1) and the tangent character gives the
normal representation directly. This argument uses neither Claim K nor
an equality of Euler products.

In the original ambient space, the product of the three Hilbert tangent
spaces, let $C$ be the character of the normal coordinates of the nested
pair and $P_1:=q(H/H_1)$, as in the ambient theorem, §3. Equations
(5)–(7) there remove the zero coordinates $C+P_1$ and add
$\overline{I}$ to give $𝒱_1$. For vertical strips $I=0$, and tensoring
with the Koszul complex on $C+P_1$ returns to the original space. For a
single adjacency use the linear normal space of §6, remove
$\overline{I}$ and restore $C+P_1$. The prescribed point weights always
refer to $𝒱_1$.

## 3. The free terms from the polytope

Use Theorem 1 and §§3–4 of the
[one-vertex resolution](one_vertex_resolution.md#1-the-complex-indexed-by-flows).
Let $I_2(A)$ be the ideal of two-by-two minors of $A$ and set

$$ K:=(I_2(A),AB,BA),\qquad L:=S/(K,\delta),\qquad m:=2n-1. $$

By the incidence lemma of
[the hook matrix cone, §4](../../geometric_symmetries/hook_matrix_cone.md#4-the-quadrics-generate-the-scheme-ideal),
$(K,\delta)$ is the prime ideal of the closure of the locus where $A$ has
rank one and $AB=BA=0$, so $L$ is the coordinate ring of the rank-one conormal variety
of the one-vertex note. Write $F$ for the finite $S$-free resolution of
$L$ in Theorem 1 of that note.

A lattice point of $𝒫_{n,1,1}$ consists of a binary $n\times n$ matrix
$P$, the direct mask, and two nonnegative integer vectors $\rho,\sigma$
of equal total, the through margins. Here $\rho_i$ is the flow from the
intermediate vertex to sink $i$ and $\sigma_j$ the flow from source $j$
to the vertex. Adding the row and column sums of $P$ gives the total
margins $r,c$. These must be the row and column sums of some binary
matrix, which witnesses feasibility and is not counted. Each lattice
point is counted once. Let $h$ be the number of positive entries of
$\rho$ and $\sigma$ together. The generators of $F$ over a lattice point
are indexed by an integer $p$ as follows.

| Condition | Range | Copies | Homological degree |
|---|---|---|---|
| $h>0$ | $0\le p < h$ | $\binom{h-1}{p}$ | $\lvert P\rvert+m-p$ |
| $h=0$ | $0\le p < n$ | 1 | $\lvert P\rvert+m-2p$ |

The torus character and the ordinary degree of such a generator are

$$ \frac{\beta^{m-p}}{D} Z^r X^c,\qquad 2(m-p)-n+\sum_i r_i. $$

The differential of $F$ is built from the graph equations $A_{ij}-y_ix_j$
on the resolution of the rank-one locus by the line $y$ containing the
image, and from the critical equations of $x^{𝗍}By$. Take the Čech
complex of the standard charts of projective space. Eliminate boundary
pairs first in the Čech direction, then at infeasible margins in the
reduction modulo the variables, as in the cited proof. This gives
polynomial maps, which depend on choices of splittings. In the second
elimination the ordinary degree is bounded below, and substitutions with
nonconstant coefficients strictly lower it. Hence only finitely many
substitutions are needed for any retained generator.

## 4. Vertical strips in four or more columns

In this range the
[scheme ideal theorem](../../geometric_symmetries/hook_matrix_cone.md#4-the-quadrics-generate-the-scheme-ideal)
identifies the coordinate ring of the tangent cone of $Y_n$ at zero with

```math
G:=S'/(bA,\ AB+ab\,1_n,\ BA+ab\,1_n,\ I_2(A)).
```

The class of $ab$ in $G$ is nonzero and has square zero, by §1 of that
note. In particular the two pivots $a,b$ do not form a regular sequence
on this cone. Put $Q:=G/(b)$. For a module or complex, $[w,d]$ multiplies
every generator weight by $w$ and adds $d$ to every ordinary degree. A
matrix of variables such as $A$ in an ideal stands for all its entries,
and $𝒦(\cdot)$ is the Koszul complex on the listed elements.

**The two extensions.** There are homogeneous short exact sequences

```math
\begin{aligned}
0&\longrightarrow [v,1]\,S'/(A,ab)
  \xrightarrow{\,b\,}G\longrightarrow Q\longrightarrow0,
\\ 0&\longrightarrow [\beta v,n]\,S'/(A,b)
  \xrightarrow{\,\delta\,}Q\longrightarrow L[a]\longrightarrow0 .
\end{aligned}
\qquad\text{(2)}
```

In the last term $b$ acts by zero. For the first injection, $bA=0$ in
$G$, and multiplying the product equation by $b$ gives $ab^2=0$. Modulo
$(A,ab)$ a multiplier of $b$ has a unique expression $f(a,B)+bg(b,B)$.
Restricting to $a=A=0$ forces $f(0,B)=0$ and $g=0$. For invertible $B$
substitute $b=\epsilon$ and $A=-a\epsilon B^{-1}$ over the dual numbers
$\epsilon^2=0$. The equations hold, and the coefficient of $\epsilon$
forces $f(a,B)=0$. This proves that the annihilator of $b$ is $(A,ab)$.
In $Q$, multiplying $AB=0$ by the adjugate gives $A\delta=0$. Setting
$A=0$ shows that there are no further relations on $\delta$ over
$ℂ[a,B]$. Finally $Q/(\delta)=L[a]$. These are the filtration quotients
of [the hook matrix cone, §5](../../geometric_symmetries/hook_matrix_cone.md#5-the-four-filtration-quotients),
with its two layers $(b^2)$ and $(b)/(b^2)$ combined.

**Construction.** Extend $F$ to $S'$. In each homological degree $i$
use the free modules

```math
𝒢_i =
   (F\otimes𝒦(b))_i
   \oplus [\beta v,n]\,𝒦(A,b)_i
   \oplus [v,1]\,𝒦(A,ab)_i ,
\qquad\text{(3)}
```

before adding the free variables and the equations $\Pi$ of §2. All
three diagonal differentials are known. The first complex resolves
$L[a]$, since $b$ is a new variable. The other two resolve the source
modules of the injections in (2), since the entries of $A$ followed by
$b$, or by $ab$, form a regular sequence in the polynomial ring. Both new
summands have zero through flow. Their exterior letters in $A$ give the
direct mask $P$, and the last binary choice in each is $b$ or $ab$
respectively.

The off-diagonal maps are constructed by the following recursion.
Apply it first to the second sequence of (2) to build a resolution of
$Q$, then to the first sequence to build one of $G$. For an extension
with submodule resolution $U$ and quotient resolution $V$, lift the
augmentation of $V_0$ to the middle module on its free basis. Together
with the given injection on $U_0$ this is the middle augmentation. For
$y\in V_1$ the lift of $d_Vy$ lies in the submodule. Choose $h_1y$ in
$U_0$ mapping to its negative. For $i\ge2$ solve

```math
d_U h_i y=-h_{i-1}d_V y,\qquad
d_i(x,y)=(d_U x+h_i y,\ d_V y).
\qquad\text{(4)}
```

The right side of the first equation is a cycle by the preceding step,
so exactness of $U$ gives the lift. Use a homogeneous basis and solve
for the coefficients of homogeneous polynomials of the required degrees
and torus weights. These are finite linear systems. The maps on the
basis extend polynomial-linearly. The resulting sequence of augmented
complexes is split in each degree and its two outer complexes are exact,
so the middle one is exact.

For example, lift $1$ to $1$. In the extension by $\delta$, the relation
$\det B$ lifts to the negative of the generator of the new summand. In
the extension by $`b`$, the relations $`(AB)_{ii}`$ and $`(BA)_{ii}`$ require
coefficient $+a$ on the new generator, so the first relation becomes
$`(AB)_{ii}+ab=0`$. The relations $`A_{ij}b=0`$ and $`ab^2=0`$ enter in the
submodule differential. This is where the nonreduced structure enters
the resolution.

**Ordinary grading.** Let $x$ mark the ordinary degree and put
$\Delta(x):=\prod_{i,j}(1-xM_{ij})$. Let $K_L(x)$ be the numerator of $F$
with ordinary degrees included. Formula (3) gives

```math
K_G(x)=(1-xv)K_L(x)
  +\big[x^n\beta v(1-xv)+xv(1-x^2\beta)\big]\Delta(x).
\qquad\text{(5)}
```

The terms of weight $\beta v$ in ordinary degrees $n$ and three have
opposite signs. They cancel when the ordinary degree is forgotten.
Replacing the two extensions by a regular section, as in §5, would lose
this difference. For example, set the torus weights to one and divide by
the factor of the codimension. This gives the identity of Hilbert
numerators, over a denominator whose exponent is the dimension,

$$ h_G(x)=h_L(x)+x+x^2+x^n. $$

Thus the multiplicity of the cone exceeds that of the rank-one conormal
variety by three. Free variables and further independent linear
equations do not change this numerator.

## 5. Three columns and the signed contribution at one point

At $n=3$ the residual variety is homogeneous. The proof for
[three corners](one_vertex_resolution.md#6-lifting-to-the-three-corner-tangent-cone)
applies for arbitrary heights and gaps, since §1 gives the same matrix
variety with the weights above. Setting both pivots to zero gives the
ring of circular complexes of ranks at most 1 and $n-2$, called $R$ in
that note. Its resolution has terms

```math
ℛ_i=F_i\oplus[v,n-2]\, F_{i-1}
       \oplus[v,n-2]\,𝒦(A,\delta)_i .
\qquad\text{(6)}
```

Use the two mapping cones of §5 of that note, and lift modulo the regular
sequence $a,b$ as in §6 there. In detail, start with lifts of the free
generators of degree zero mapping onto the cone ring. The syzygy
sequence remains exact modulo $a,b$, since the higher Tor of the ring
against the section vanishes. The same holds for the next syzygy module.
Lift the prescribed generators of that syzygy module, and continue.
Graded Nakayama at each stage gives generation, and zero kernel at the
last step. This constructs the maps with the prescribed reduction. The
labels and all degrees in (6) are retained.

**Pointwise comparison for every $n$.** Let $z:=\beta^{-1}$, put
$\Sigma_h:=(1-z)^{h-1}$ for $h>0$ and
$\Sigma_0:=1+z+\cdots+z^{n-1}$. Fix one lattice point and remove the
common signed monomial $(-1)^{|P|}Z^r X^c$. By §3 the remaining
contribution of $F$ is

$$ \Lambda_h:=-\frac{\beta^{2n-1}}{D}\Sigma_h. $$

The first block of (3) contributes the factor $1-v$. The other two
blocks contribute only when $h=0$, and their sum at each mask is

$$ \beta v(1-v)+v(1-\beta) =v(1-\beta v). $$

This is the alternating character of the last block of (6). Let
$𝖾(\Pi):=(1-q)\prod_{i=1}^{k-2}(1-u^i)$ be the product of $1-w$ over the
weights $w$ of $\Pi$. Substituting the values of $D$ and $v$ from §1
gives

```math
\begin{aligned}
&q t^{k(k+1)/2}\, 𝖾(\Pi)
  \big((1-v)\Lambda_h+𝟏_{h=0}\, v(1-\beta v)\big)
\\ &\qquad=(q-1)\prod_{i=1}^{k-2}(t^i-1)
 \big((qt^{k-1}-1)\beta^{n-1} \Sigma_h-𝟏_{h=0}(t^k-1)\big).
\end{aligned}
\qquad\text{(7)}
```

The right side is the one-vertex edge formula of
[the one-vertex resolution, §2](one_vertex_resolution.md#2-how-this-computes-the-k-polynomial-of-the-tangent-cone),
before summing over points. Neither side divides by an Euler factor of a
direct slot, so the equality also applies at a slot of trivial weight in
§6. Each mask adds its cardinality to the homological and ordinary
degrees and the product of its slot weights to the character. All other
data of the generators depend only on the through margins. This gives
the exterior translations before cancellation.

## 6. Two smooth cases

### A vertical strip in two columns

For $n=2$ the graph equations give $`B=b\,\mathrm{adj}(A)`$ and
$a=-\det A$. Thus the tangent cone of $Y_2$ at zero has ideal $(B,a)$.
In contrast, the ring of circular complexes in (6) has ideal
$(B,\det A)$. Here $v=\beta/D$ and $a$ has weight $D$, so the last
equations of the two ideals have the same torus weight and different
ordinary degrees.

Use (6) at $n=2$, where the shift $[v,n-2]$ has ordinary degree zero.
Split it into unit pairs and the minimal resolution $𝒦(B,\det A)$. This
can be done by cancelling nonzero constant entries and comparing with
the Koszul resolution. A comparison map lifting the identity in each
direction is inverse up to homotopy, hence inverse modulo the variables
for the two minimal resolutions, and so an isomorphism by graded
Nakayama. Match the resulting bases with the original labels in each
refined weight and homological degree. Replace the determinant in the
minimal complex by $a$ and keep every unit pair. This gives a resolution
of the actual cone. Of the minimal generators exactly 16, one for each
subset of the four entries of $B$, change ordinary degree by one. The
last subsection of §6 keeps the original label degrees as well.

### A single horizontal adjacency in any number of columns

Let $O$ be the sum of the weights $M_{ij}$ in the pivot row or the pivot
column of $A_0$, counting the pivot once. The tangent cone is a linear
subspace of $𝒱_1$ with normal character

$$ \Pi+v+(M-O)+\overline{O}. $$

To see this directly for $n\ge3$, differentiate $bA=\mathrm{adj}(B)$ at
$A_0$ to get the equation on $b$. The two product equations kill the
corresponding column and row of the variation of $B$. The two-rowed
minors of $A$ equal signed complementary minors of $B$ times $a$, and
these right sides have order at least two. The derivatives of the minors
involving the pivot kill exactly the variations of $A$ outside the pivot
row and column. These independent equations number $n^2+1$, which is the
codimension of $Y_n$ by its dense chart. This proves smoothness. For
$n=2$ differentiate the graph of the preceding subsection. The weight of
$a$ is the single complementary weight of $A$ and the weight of $b$ is
the complementary weight of $B$, since the pivot has weight one. This
gives the same normal character. Apply (1) to remove the smooth orbit
variables and include $\Pi$.

The Koszul generators can also be obtained by evaluating the flow
differential. Use (3) as a resolution of the auxiliary quadratic ring
$G$ of §4 for any $n\ge2$. The proof of (2) for that ring works in all
these sizes, as does the rank-one incidence lemma of
[the hook matrix cone, §4](../../geometric_symmetries/hook_matrix_cone.md#4-the-quadrics-generate-the-scheme-ideal).
On the open set where the pivot entry of $A$ is invertible, $b$
vanishes, $\delta=0$ follows from $AB=0$, and the auxiliary ring is the
smooth rank-one conormal variety times the free coordinate $a$. Its
normal weights are $v+(M-O)+\overline{O}$. This use of (3) does not
identify the auxiliary ring at zero with the matrix tangent cone for two
or three columns.

Evaluate the matrices of (3) at $(A_0,0,0,0)$. Split the resulting
complex of vector spaces, within each homological degree and torus
weight, into pairs and homology. The homology is the exterior algebra on
the normal coordinates. On the pivot chart the equations become
independent parameters after row and column elimination, and their
local Koszul resolution computes the same Tor against the point.
Equivalently, the first derivatives of the flow differential induce the
Koszul differential on that homology. To check this, differentiate the
chain map to the local Koszul resolution. The terms involving the
derivative of the comparison map vanish on homology. The comparison
induces an isomorphism there, since the two free resolutions are
homotopy equivalent.

Choose the matching normal linear forms in the ambient cone and use the
Koszul differential on the homology summands. Restore the split pairs
with identity maps and tensor with the Koszul complex on $\Pi$. This
gives a torus-equivariant resolution with exactly the original
homological degrees and weights of the decorations. Homogeneous basis
labels can be assigned by any matching of the multiplicities in each
homological degree and torus weight. Such a matching exists because the
point is fixed by the physical torus.

### The empty second input

If $\nu=\varnothing$, support forces $\lambda=\mu$, and $n=2$. The union
correspondence near this point is the diagonal of the two nonempty
Hilbert factors, so its cone is linear with normal character $T_\mu$.
Define the extension of $𝒱_1$ by removing the normal slots $P_1$ and
adding $\overline{I}$ as zero coordinates. Here $C=0$ and

```math
P_1=\sum_{i=0}^{k-3} q u^{-i},\qquad
I=1+qu^{2-k},\qquad M-O=\beta/v,\qquad O=I+q .
```

The long chain of $y$ gives all the high levels. The horizontal map
sends its bottom cell to the single short cell. The two commutator
directions come from rescaling one chain and from sending the short cell
to the top of the long chain. These span, since the centralizer of $y$
has dimension $k+2$ and the simultaneous centralizer has dimension $k$
by cyclicity. The other two identities follow by writing out $M$. Since
$\Gamma=P_1+u$ we obtain

$$ T_\mu-P_1+\overline{I}=\Pi+v+(M-O)+\overline{O}. $$

Thus the same rank-one construction applies. In the original ambient
space the normal equations are the differences of the corresponding
coordinates.

### Retaining strict ordinary degrees

The smooth cases involve two grading requirements. The recipes above
already give graded complexes, with each linear Koszul generator in
ordinary degree one and the two members of a unit pair in equal ordinary
degree. A label may thereby change its ordinary degree, since evaluation
at a nonzero pivot does not preserve this grading. To impose
`MacdonaldFlow.Cone.ExteriorLabels` with the original ordinary degrees,
make the following finite correction at each mismatch, before tensoring
with $𝒦(\Pi)$.

- If the two members of a split pair have different prescribed ordinary
  degrees, pair each member with a new copy placed in the homological
  degree of the other member and in its own ordinary degree. Use the
  identity in both pairs.
- If a Koszul basis element of homological degree $i$ needs a different
  ordinary degree, use a new copy in the Koszul complex in the correct
  degree. Keep the old labelled generator with its prescribed degree and
  pair it by the identity with a new copy in homological degree $i+1$ of
  the same ordinary degree.

In either case the two new copies have equal torus weights and opposite
signs. Label both by the saturated lattice point, which has empty direct
mask and through margins $n$ at every endpoint. The all-ones table is a
feasible witness, and no other mask is possible at these through
margins. Thus (7) is unchanged at every lattice point, and the exterior
condition holds with the original ordinary degrees everywhere else.
This uses the [saturated fibre](stabilization.md#3-realizing-the-lists-by-a-single-exact-complex)
only to correct changes of grading. For a vertical strip in two columns
it adds 32 generators to the 640 generators of (6), giving the 672 of
the table in §8. The identity pairs are choices, and no minimality or
locality in the flows is claimed for the correction maps.

## 7. Shortening the complex

**Proposition.** Under the hypotheses of the theorem the coordinate
ring of the union tangent cone is Cohen–Macaulay. Its projective
dimension over the polynomial ring of $𝒱_1$ is $n^2+k$. In the original
Hilbert ambient space it is $2N$. These lengths concern the resolutions
after cancellation. The pointwise identities (7) refer to the labelled
generators before cancellation.

**The conormal ring.** First we show that the resolution $F$ of
$L=S/(K,\delta)$ from §3 can be shortened to length at most $n^2$.
It suffices to show that $\mathrm{Tor}^S(L,ℂ)$ vanishes in homological
degrees above $n^2$. Indeed, a nonzero constant entry of a graded
differential joins two generators with equal shifts. Homogeneous changes of basis split off
the identity between them. After all such pairs are cancelled, the
differential modulo the variables is zero, and the generators left in
each degree give a basis of Tor.

Put $d:=n-1$, $m:=2n-1=2d+1$, $l:=n(n-1)$ and $ℙ:=ℙ^d$.
Use the bundle $E_0:=\mathrm{Tot}(𝒪_ℙ(-1)^{\oplus n})$ in
[the construction of F](one_vertex_resolution.md#3-a-resolution-before-imposing-the-margin-bound).
Let $K_0$ be the kernel of evaluation from $𝒪_ℙ^n$ to $𝒪_ℙ(1)$ and
put $R_0:=K_0^{\oplus n}$, of rank $l$. Write $\Theta$ for the
restriction of $\Omega^1_{E_0}$ to the zero section.

Compute Tor using the free Čech and Koszul complex of
[the one-vertex construction, §3](one_vertex_resolution.md#3-a-resolution-before-imposing-the-margin-bound)
before cancelling any pairs. It has infinite rank and is bounded in
homological degree. Reduce modulo all entries of $A$ and $B$.
The critical differential is linear in $B$ and vanishes. On a chart
where $y_a$ is invertible, the graph equations $y_a x_b$ for
$1\le b\le n$ form a regular sequence cutting out the zero section.
For each $i\ne a$ subtract $y_i/y_a$ times the equation $y_a x_b$
from $y_i x_b$. The redundant generators have zero differential and,
for each $b$, identify with the kernel $K_0$ of evaluation. Thus the
homology sheaf in degree $j$ of the graph complex is $\bigwedge^j R_0$
on the zero section.
By (6) in
[§3 of the one-vertex note](one_vertex_resolution.md#3-a-resolution-before-imposing-the-margin-bound)
and (7) and (9) in
[§4 there](one_vertex_resolution.md#4-why-the-bounded-polytope-suffices),
the spectral sequence for the cohomology of the complex has possible
contributions to Tor from

```math
H^i\left(ℙ,\ \bigwedge^j R_0\otimes\bigwedge^p\Theta\right),
\qquad
\text{homological degree }m-p+j-i .
\qquad\text{(8)}
```

Here $0\le j\le l$, $0\le p\le m$ and $0\le i\le d$.
The shift $m-p$ comes from the critical Koszul degree. The torus
twist in (6) of the one-vertex note does not affect vanishing.
We bound the degree of every nonzero group in (8), so the argument
needs no degeneration of the spectral sequence.

**The degree estimate.** If $p\ge d$, then

$$ m-p+j-i\le m-d+l=n^2. $$

Suppose $p < d$. The zero section splits the cotangent sequence, so

$$ \Theta=\Omega^1_ℙ\oplus 𝒪_ℙ(1)^{\oplus n}. $$

By the Euler sequence
([Stacks Project, Lemma 50.11.1](https://stacks.math.columbia.edu/tag/0FMH)),
the canonical bundle of $ℙ$ is $𝒪_ℙ(-n)$. Thus $\det\Theta$ is trivial
and $\det R_0=𝒪_ℙ(-n)$ after forgetting the torus. Put $e:=l-j$.
Complementary exterior powers identify the bundle in (8) with

```math
\left(\bigwedge^e R_0\otimes\bigwedge^{m-p}\Theta\right)^\vee
\otimes 𝒪_ℙ(-n).
```

Split $\bigwedge^{m-p}\Theta$ according to the number $f$ of
factors from $\Omega^1_ℙ$. Before dualizing and twisting, the summands are
copies of

```math
\Psi_f:=\bigwedge^e R_0\otimes\Omega^f_ℙ(\gamma),
\qquad \gamma:=m-p-f,\qquad 0\le f\le d,\quad 0\le \gamma\le n .
```

The inequality $\gamma\ge d+1-p>0$ holds for every $f\le d$, also
when $f>p$. We keep $\Omega^f_ℙ(\gamma)$ intact and resolve only
$\bigwedge^e R_0$. Taking $n$ copies of the evaluation sequence gives

```math
0\longrightarrow R_0\longrightarrow 𝒪_ℙ^{n^2}
 \longrightarrow 𝒪_ℙ(1)^{\oplus n}\longrightarrow 0.
```

The coresolution of $\bigwedge^e R_0$ has in degree $r$ the term

```math
C^r:=\bigwedge^{e-r}𝒪_ℙ^{n^2}\otimes\mathrm{Sym}^r\big(𝒪_ℙ(1)^{\oplus n}\big),
\qquad 0\le r\le e.
```

The differential projects one exterior factor to $𝒪_ℙ(1)^{\oplus n}$
and multiplies it into the symmetric power, with alternating signs. To
check exactness, split the evaluation sequence locally. For each fixed
number of factors from $R_0$, the remaining complex is a homogeneous
strand of the Koszul complex on a basis of $𝒪_ℙ(1)^{\oplus n}$ over its
symmetric algebra.
Each positive strand is exact since the variables form a regular
sequence
([Stacks Project, Lemma 15.31.2](https://stacks.math.columbia.edu/tag/062F)).
The degree-zero strand gives $\bigwedge^e R_0$ in position
zero.

Tensor with $\Omega^f_ℙ(\gamma)$. Each term in position $r$ is now a
sum of copies of $\Omega^f_ℙ(\gamma+r)$, which have zero higher
cohomology by
[Stacks Project, Lemma 50.11.2(3)](https://stacks.math.columbia.edu/tag/0FUK),
since $\gamma+r>0$. Thus global sections of a complex in degrees 0
through $e$ compute the cohomology of $\Psi_f$. In particular
$H^\tau(ℙ,\Psi_f)=0$ for $\tau>e$.

Serre duality on the smooth projective space $ℙ$ over $ℂ$
([Stacks Project, Lemma 48.27.1(5), (7)](https://stacks.math.columbia.edu/tag/0FVV))
identifies the corresponding group in (8) with the dual of
$H^{d-i}(ℙ,\Psi_f)$. Nonvanishing requires $d-i\le e=l-j$. Consequently

$$ m-p+j-i\le m-p+j-d+(l-j)=n^2-p\le n^2. $$

This proves the Tor bound in both ranges of $p$. Resolving the
cotangent factors separately would add $f$ to the length of the
coresolution and give only $n^2-p+f$ in the last estimate.

**From the conormal ring to the union cone.** For a vertical strip
with $n\ge4$, use the shortened resolution of $L$ in (3). Tensoring
with the Koszul complex on $b$ adds one to its length. Each of the
other two complexes in (3) has length $n^2+1$. The two extensions
take direct sums in each homological degree by (4), so the length
is at most $n^2+1$.

For $n=3$ bound the projective dimension, written pd, from the exact
sequences (10) of
[the one-vertex note, §5](one_vertex_resolution.md#5-the-second-rank-condition-and-the-correction),
which are stated for every $n$. For a short exact sequence
$0\to M'\to M\to M''\to0$ of finitely generated graded $S$-modules,
the long exact sequence of $\mathrm{Tor}^S(\cdot,ℂ)$ gives

```math
\mathrm{pd}(M')\le\max\big(\mathrm{pd}(M),\mathrm{pd}(M'')-1\big),
\qquad
\mathrm{pd}(M'')\le\max\big(\mathrm{pd}(M),\mathrm{pd}(M')+1\big).
```

The $n^2$ entries of $A$ followed by $\det B$ form a regular sequence
in $S$, so $S/(A,\det B)$ has projective dimension $n^2+1$. The bound
above gives $\mathrm{pd}(L)\le n^2$. Let $J$ be the ideal of $L$
generated by the entries of $A$, as in that note. The first sequence
of (10) therefore gives $\mathrm{pd}(J)\le n^2$. The second gives
$\mathrm{pd}(R)\le n^2+1$ for the ring $R$ of circular complexes of
§5, since $vJ$ is a shift of $J$. The pivots $a,b$ form a regular
sequence on the cone ring of §5, with quotient $R$. Reducing a minimal
free resolution of the cone ring over $S'$ modulo $a,b$ therefore gives
a minimal free resolution of $R$ over $S$. So the cone ring also has
projective dimension at most $n^2+1$ over $S'$. This argument uses only
the two sequences (10). It does not require forming, from the shortened
resolution of $L$, the mapping cones that give (6) in §5.

In both cases adjoining free variables preserves the length and
tensoring with the Koszul complex on the $k-1$ independent equations
of $\Pi$ gives the bound $n^2+k$. In the smooth cases of §6 the cone is
linear and its Koszul resolution has length equal to its codimension.

The cone has dimension $2N$ in $𝒱_1$ of dimension $2N+k+n^2$
by the [dimension count in the ambient theorem, §3](ambient_theorem.md#3-changing-the-ambient-space-of-the-actual-cone),
so its codimension is $n^2+k$. Localize at any prime $\mathfrak p$ of
the ambient polynomial ring containing the cone ideal. This gives a
regular local ring of dimension $\mathrm{ht}(\mathfrak p)$ and a
nonzero finitely generated quotient of projective dimension at most
$n^2+k$. By the Auslander–Buchsbaum formula
([Stacks Project, Proposition 10.111.1](https://stacks.math.columbia.edu/tag/090V)),
the quotient has depth at least $\mathrm{ht}(\mathfrak p)-n^2-k$. Its
dimension is at most $\mathrm{ht}(\mathfrak p)-n^2-k$, since every
prime containing the ideal has height at least $n^2+k$. Depth is at
most dimension, so equality holds throughout. This proves
Cohen–Macaulayness and gives projective dimension $n^2+k$ at the
vertex.

The original Hilbert ambient space has dimension $4N$. The graded
coordinate ring of the cone is unchanged by the embedding of §2,
so the same formula there gives projective dimension $4N-2N=2N$.
In either embedding a minimal graded resolution stays minimal at
the homogeneous maximal ideal, since its differential has entries
in that ideal. Thus the projective dimensions at the vertex give the
asserted lengths.

## 8. Verification and scope

Run the [exact checker](../../../checks/check_flow_hook_resolution.py)
from the repository root with SageMath 10.9.

```sh
sage -python -B checks/check_flow_hook_resolution.py --columns 5 --size 13
```

The runs on 13 and 14 December 2026 passed. The script tested the
support rule by dual Jacobi–Trudi on 13,427 triples with both inputs
nonempty, second input contained in the output, matching sizes and
output size at most 13. Of the 5,795 supported triples, 3,033 had one
horizontal adjacency.
Vertical strips occupied two, three and four columns in 2,076, 651 and
35 cases respectively. For all supported triples the script compared
(1) with the explicit block weights and checked the smooth normal
characters where they apply. A separate part of the same command tested
371 candidates with empty second input and verified the formulas for the
diagonal on all 12 supported ones. It also checked (7) as an identity of
Laurent polynomials in $q$ and $u$ for every $2\le n\le k\le13$, with
$h=0$ and every integer $h$ with $2\le h\le 2n$. This gives 884
comparisons.

| n | Lattice points | Generators in F | Matrix generators | Multiplicity |
|---|---:|---:|---:|---:|
| 2 | 88 | 304 | 672 | 1 |
| 3 | 26,732 | 293,736 | 588,496 | 42 |
| 4 | 68,186,336 | 2,647,195,456 | 5,294,653,056 | 287 |
| 5 | 1,207,107,609,912 | 170,660,831,139,920 | 341,321,796,497,568 | 2,208 |

The column "Matrix generators" counts the generators of the resolution
of the matrix tangent cone for a vertical strip: (3) for $n\ge4$, (6) for
$n=3$, and (6) with the correction of §6 for $n=2$. These counts precede
the tensor product with the Koszul complex on $\Pi$. The script counts
lattice points by sorted orbits of margins with their multiplicities.
Sage compared the graded numerators from these counts with Gröbner basis
calculations over the rationals on the conormal ideal and the matrix
cone ideals. At four and five columns it checked the two extension
identities separately in the ordinary grading, and checked the final
formula also with degrees $(2,1,2)$ and $(1,2,1)$ on $A$, $B$ and $b$,
giving $a$ the complementary degree. These tests check graded numerators
and annihilator relations. They do not construct the large polynomial
matrices or test their exactness by computer.

The inputs to this written proof are the local hook model of §1 (the two
notes on `codex/stanley-83`), the scheme ideal theorem and incidence
lemma of [the hook matrix cone, §4](../../geometric_symmetries/hook_matrix_cone.md#4-the-quadrics-generate-the-scheme-ideal),
and the one-vertex resolution of the conormal variety. There is no Lean
proof of these inputs or of the theorem. The Lean predicate for all
triples is `MacdonaldFlow.Cone.FlowResolutionConjecture`, stated in
[MacdonaldFlowCone](../../../StanleyConj/MacdonaldFlowCone.lean). The
argument here uses one intermediate vertex throughout. For more than one
vertex, the analogues of (2) and the exactness of the complexes for
longer words are open.
