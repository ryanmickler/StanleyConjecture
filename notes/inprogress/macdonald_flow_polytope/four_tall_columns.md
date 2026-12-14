# Four tall columns at capacity two

**13 December 2026.** This note computes the ideal of the tangent
cone of the union correspondence through ordinary degree three in
one case: the first input is $\mu=(2,2,1^k)$, whose second column
has height $s=\mu'_2=2$ (the capacity), and the skew diagram λ/ν is a
vertical strip in four columns, each gaining at least two cells.
After smooth factors and linear equations are removed, the remaining
ideal J has **184 minimal quadrics and 52 minimal cubics**, and the
quadrics have **1,448 linear syzygies**. The cubics relate the minors
of the matrix of velocities to complementary minors of the matrix of
averages (§2). They show that the quadratic presentation found for
[three tall columns](chessboard_resolution.md) does not extend
unchanged to four columns.

The status of each claim is as follows.

- The reduction of the tangent cone to the ideal J in §1 is a written
  argument. It relies on written proofs in notes on an unpushed branch,
  cited in §1, and on the fact that the monomial triple lies on the
  union correspondence (Lean proof using Claim K).
- The dimensions in §4, and the membership in J of the equations listed
  in §2, are exact computations over ℚ by
  [`checks/check_flow_four_columns.py`](../../../checks/check_flow_four_columns.py).
  The run on 13 December 2026 passed. A run on 14 December 2026 printed
  the same table.
- The argument that this computation finds every initial relation in
  degrees at most three is written in §3.
- Open: the generators of J in degrees four and higher, the depth of the
  quotient ring and its full minimal free resolution.
- There are no Lean declarations or admissions for this note.

## 1. The cone being computed

Work over ℂ. Let $T=(\mu,\nu;\lambda)$ be a triple with positive
ordinary Littlewood–Richardson coefficient and $\mu=(2,2,1^k)$ for
some $k\ge0$. Thus $|\mu|=k+4$. Put $N:=|\lambda|=|\nu|+k+4$.
Suppose that λ/ν is a vertical strip, meaning that it has at most one
cell in each row, and that exactly four columns grow from ν to λ, each
by at least two cells.

The union correspondence $𝔏\subset H_{|\mu|}\times H_{|\nu|}\times H_N$
is the closure of the set of triples $(Z_1,Z_2,Z_1\cup Z_2)$ of
subschemes of ℂ² with disjoint supports, where $H_m$ is the Hilbert
scheme of m points (see the
[guide](../../../HIGHLIGHTS.md#the-geometry-the-union-correspondence)).
The monomial ideals of μ, ν and λ give a torus-fixed point $I_{T}$ of
the product. It lies on 𝔏 because the coefficient is positive; in
Lean this is
[`MacdonaldFlow.Cone.Generators.on_union`](../../../StanleyConj/MacdonaldFlowGeneratorFramedBound.lean),
which uses Claim K and therefore Haiman's two theorems.
Write $`V_T`$ for the tangent space of the product at $`I_{T}`$. The cone
$`\mathrm{TC}_T\subset V_T`$ is the tangent cone of the reduced scheme 𝔏
at $I_{T}$ for the filtration by powers of the maximal ideal, in which
every coordinate has degree one. Its ideal is spanned by the
lowest-degree parts of the functions vanishing on 𝔏. The cone has the
scheme structure of the associated graded ring, including any nilpotents.

**The germ.** [The three-column construction, §1](chessboard_resolution.md#1-three-tall-columns-and-two-roots)
describes the germ of 𝔏 at $I_{T}$ for any number n of growing
columns of heights at least two. Put $m:=n^2+1$. The germ is the
product of a smooth germ of dimension $2N-2m-2$ and the germ at the
origin of a variety Γ. Here Γ is the closure of the graph of the
differential of the function that takes the coefficient of y in the
remainder of $\det M(y)/V(y)$ modulo a monic quadratic polynomial
$P(y)$. The matrix $M(y)$ is square of size n, $V(y)$ is a scalar, and
both are linear in y. The written proofs are Theorems 1 and 4 of the
note `bdd_two_column_germ.md` on the unpushed branch `codex/stanley-83`
(commit `62e77ad`). The coordinates used below for the collision of the
two roots of P are §2, (3)–(4), of the note `bdd_diagonal.md` on the
same branch (commit `614540e`). Both notes can be read with
`git show <commit>:notes/<file>.md`.

From now on $n=4$ and $m=17$. Complete the square as
$P(y)=(y-e)^2-\sigma$. The function does not depend on the center e,
and the cotangent coordinate dual to e vanishes on Γ. Remove both.
The remaining graph G has dimension $2m+1=35$ in $4m+2=70$ variables.
The computation below concerns the ideal J of the tangent cone
$\mathrm{TC}_0G$ of G at the origin.

**Recovering the cone of the triple.** The product $V_T$ has dimension
$2|\mu|+2|\nu|+2N=4N$. The cone $\mathrm{TC}_T$ is obtained from
$\mathrm{TC}_0G$ by adding $2N-35$ free coordinates (the smooth factor
and the center e) and $2N-35$ independent linear equations (among them
the dual of e), since $4N=(2N-35)+70+(2N-35)$. The ideal J contains no
linear form (§4). A minimal resolution for $\mathrm{TC}_T$ is therefore
the tensor product of one for J with the Koszul complex on those
$2N-35$ linear equations.

In the representation $𝒱_s$ of the
[ambient theorem, §3, (6)](ambient_theorem.md#3-changing-the-ambient-space-of-the-actual-cone),
the cone has codimension $|\mu|+n^2s=(k+4)+32$ instead. As G has
codimension 35 in its 70 variables, the number of linear equations
in that representation is $k+1$.

### Averages, velocities and the scalar

This note indexes cofactors directly. For a 4 × 4 matrix B write
$\mathrm{cof}(B)$ for its matrix of cofactors, the transpose of the
adjugate. The matrix A below is therefore the transpose of the
adjugate coordinate in the three-column construction, §1.

The hook graph H is the closure of the graph of the differential of
$f(B,V):=\det(B)/V$, where B is a 4 × 4 matrix and V a scalar. On the
open chart $V\ne0$ a point of H has coordinates

```math
 p=(B,A,U,V),\qquad A=\mathrm{cof}(B)/V,\qquad
 U=\det(B)/V^2,\qquad f(p)=UV,
```

with covector $(A, -U)$. Take two such points $p_+$ and $p_-$ and a
scalar $r\ne0$ with $r^2=\sigma$. Set

```math
 X=(B,A,U,V):=(p_++p_-)/2,\qquad
 Y=(D,E,h,\kappa):=(p_+-p_-)/(2r).
```

From here on the letters in X denote the averages of the two points,
and the letters in Y their divided differences, called velocities.
Write $A:D:=\sum_{ij}A_{ij}D_{ij}$ and $\delta f:=f(p_+)-f(p_-)$. The
scalar c is defined by

```math
 c:=-\frac{\delta f-2r\,A:D+2r\,U\kappa}{r^3},
 \qquad \sigma c=2A:D-4U\kappa-2hV.                       \tag{1}
```

This is the normalization of (1) in the three-column construction. It
is −2 times the scalar c of (6) in `bdd_diagonal.md` (commit `614540e`).

The graph G is the closure of the set of points $(X,Y,c,\sigma)$
obtained in this way. Work in the polynomial ring
$S:=ℂ[X,Y,c,\sigma]$ in $34+34+2=70$ variables. Every variable,
including σ and c, has ordinary degree one.

## 2. The minimal generators through degree three

Index the rows and columns by 0, 1, 2, 3. For row and column subsets
I and L of the same size write $[I,L]B$ for the minor of B on those
rows and columns, taken in increasing order. Write $I^c$ and $L^c$ for
the complements, and define the signed complementary minor

```math
 [I,L]^* B:=(-1)^{\sum I+\sum L}[I^c,L^c]B .
```

### The quadrics

The tangent cone $\mathrm{TC}_0H$ of the hook graph at the origin is
cut out by the following list Q of 83 quadrics.

```math
 VA,\qquad BA^{𝖳}-UV I_4,\qquad
 B^{𝖳}A-UV I_4,\qquad [I,L]A\quad(|I|=|L|=2).
```

The [hook matrix cone, §1](../../geometric_symmetries/hook_matrix_cone.md#1-the-support-and-a-nonzero-square-zero-class)
lists these quadrics, and its
[§4](../../geometric_symmetries/hook_matrix_cone.md#4-the-quadrics-generate-the-scheme-ideal)
proves in writing that they generate the ideal of the tangent cone for
matrices of size at least four. To pass to the conventions here, put
the pivots $a=-U$ and $b=V$ and transpose A. Keep the 16 entries of
VA, 31 entries of the two products, whose traces agree, and all 36
minors. The independent quadrics in J are the following.

| Source | Equations | Count |
|---|---|---:|
| Averages | $Q(X)$ | 83 |
| Divided differences | $dQ(X)[Y]$ | 83 |
| Scalar identity | $\sigma c-2A:D+4U\kappa+2hV$ | 1 |
| Other collision products | $cA_{ij}$ and $cV$ | 17 |
| **Total** | | **184** |

For the first two rows, evaluate each equation of H at the two points,
then take the average and the divided difference. Their lowest-degree
parts are $Q(X)$ and the derivative $dQ(X)[Y]$ of Q at X in the
direction Y, as in the proof of
[the two-copy theorem](chessboard_resolution.md#7-two-copies-of-the-hook-syzygies).
Equation (1) gives the scalar identity. The membership of the other 17
products in J, and the completeness of the list in degree two, are
verified by the computation of §3.

### The cubics

The following 52 cubics form a basis of $J_3$ modulo $S_1J_2$, by the
computation of §4. For each pair I, L of two-element subsets take

```math
 4\kappa[I,L]E+c[I,L]^*B=0,                               \tag{2}
```

and for each pair I, L of three-element subsets take

```math
 4[I,L]E+cU[I,L]^*B=0.                                    \tag{3}
```

For example, the first two rows and columns in (2) give

```math
 4\kappa(E_{00}E_{11}-E_{01}E_{10})
             +c(B_{22}B_{33}-B_{23}B_{32})=0.
```

The diagram marks the complementary positions in the two matrices.
These are matrix positions, not cells of a Stanley diagram.

~~~text
         E                         B
     0  1  2  3                0  1  2  3
  0  ●  ●  ·  ·             0  ·  ·  ·  ·
  1  ●  ●  ·  ·             1  ·  ·  ·  ·
  2  ·  ·  ·  ·             2  ·  ·  ●  ●
  3  ·  ·  ·  ·             3  ·  ·  ●  ●
~~~

There are $6^2=36$ equations (2) and $4^2=16$ equations (3).
Consequently a resolution built only from the two copies of the hook
equations and the collision quadrics would miss minimal generators of J
in degree three.

## 3. Exact verification of the equation spaces

A polynomial of degree d may be the lowest part of a relation on G
whose other terms have higher ordinary degree. The computation
includes **all** such terms in each weight that matters. It does not
truncate the graph at degree three before taking lowest parts.

### Finite blocks

Each variable has a weight in $ℤ^8\times ℤ\times ℤ$. The first eight
entries are the exponents of the rescalings of the four rows and four
columns of the original matrix B. The ninth entry v is the exponent of
the rescaling of V. The tenth entry j is the power of $r^{-1}$ at fixed
$p_+$ and $p_-$. Write $e_{il}\in ℤ^8$ for the vector with entry one at
row i and at column l and zero elsewhere, and 𝟏 for the vector of ones.

| Variables | First eight entries | v | j |
|---|---|---:|---:|
| $B_{il},D_{il}$ | $e_{il}$ | 0 | 0, 1 |
| $A_{il},E_{il}$ | $𝟏-e_{il}$ | −1 | 0, 1 |
| $U,h$ | 𝟏 | −2 | 0, 1 |
| $V,\kappa$ | 0 | 1 | 0, 1 |
| c | 𝟏 | −1 | 3 |
| σ | 0 | 0 | −2 |

Fix a weight and let w be the sum of its four row entries. Suppose that
a monomial of this weight has a letters from A and E, b letters from B
and D, p letters from U and h, q letters from V and κ, and g copies of
c. Then

$$ w=3a+b+4p+4g,\qquad q=v+a+2p+g. $$

These equations bound all five counts. If ℓ of the letters are
velocities, the exponent of σ must be the nonnegative integer
$\tfrac{1}{2}(ℓ+3g-j)$. Each weight therefore has finitely many monomials,
although v and j can be negative.

For degree d, take every weight that occurs in $S_d$, and in that weight
every monomial of length **at least d**, where the length of a monomial
is its ordinary degree. Permuting rows and columns independently reduces
the computation to weights with sorted row entries and sorted column
entries. Under these permutations the cofactor and determinant signs
rescale variables, which preserves ranks. The orbit sizes of the two
permutation groups restore the multiplicities.

### Evaluation on the two copies

Within a block put $r=1$. No relation is lost, because the power of r
is common to the block. Evaluate at $X=(p_++p_-)/2$ and
$Y=(p_+-p_-)/2$, with c given by (1). The two points of H are
independent, so work in the tensor product of two copies of the
coordinate ring of H. On each copy keep the inhomogeneous equations of
H: the two product equations of §2 and

```math
 VA=\mathrm{cof}(B),\qquad
 [I,L]A=U[I,L]^*B\quad(|I|=|L|=2).
```

These equations suffice on one copy, for the following reason. Their
lowest-degree parts generate the whole ideal of $\mathrm{TC}_0H$, by
§4 of the hook matrix cone note. All the equations are homogeneous for
the first nine weights. In a fixed weight, subtract multiples of the
equations by monomials to remove the lowest part of a relation, and
repeat. The length increases strictly at each step and is bounded by the
count equations above with $g=0$, so the process terminates. Hence
ordinary rational row reduction of all monomial multiples of the
equations computes a basis of each block of the coordinate ring of one
copy.

For two copies, process the monomials of S in decreasing order of length
and record the linear dependences among their evaluations. For a
dependence whose last monomial has length d, keep its terms of length d.
These terms span exactly $J_d$. Indeed the dependences span the
projection to length d of the space of relations supported in lengths at
least d. Every initial relation of degree d arises in this way,
including the monomial multiples of earlier relations. Conversely every
nonzero projected dependence is the lowest part of a relation on G.
Taking components of a fixed weight commutes with taking lowest parts.

The checker uses integer elimination with exact division. It doubles
every coordinate except σ to avoid halves, and it restores the power of
two of each monomial before taking initial forms. In each block it
compares the rank and checks that the equations of §2 lie in the
computed space.

## 4. Ranks and consequences for the resolution

Run [the exact checker](../../../checks/check_flow_four_columns.py)
from the repository root with assertions enabled.

~~~sh
python3 -B checks/check_flow_four_columns.py
~~~

The run on 13 December 2026 passed and printed the following table.
A run on 14 December 2026 printed the same table in under ten
seconds. The blocks and terms are counted after the permutation
reduction. The ranks and dimensions include the orbit multiplicities.

| Degree d | Blocks | Terms including corrections | $\dim S_{d-2}J_2$ | $\dim J_d$ | $\dim(S/J)_d$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 10 | 10 | 0 | 0 | 70 |
| 2 | 72 | 549 | 184 | 184 | 2,301 |
| 3 | 386 | 20,353 | 11,432 | 11,484 | 48,156 |

Thus $J_3/S_1J_2$ has dimension 11,484 − 11,432 = 52. The kernel of
multiplication from $S_1\otimes J_2$ to $J_3$ has dimension
70 · 184 − 11,432 = 1,448. In the minimal resolution of $S/J$ the
terms of low degree are therefore

```math
 \cdots\longrightarrow
 S(-3)^{1448}\oplus F_{2,\ge4}
 \longrightarrow
 S(-2)^{184}\oplus S(-3)^{52}\oplus F_{1,\ge4}
 \longrightarrow S\longrightarrow S/J\longrightarrow0.
```

Here $F_{i,\ge4}$ denotes the unknown summands generated in degrees at
least four. The calculation determines these dimensions and the
equations of §2. It does not construct all the differential matrices.

**Stopping point.** The
[relative chessboard construction](chessboard_resolution.md#6-resolving-by-relative-chessboards)
uses the 2 × 2 minors of A for its first filtration. The cubics (2) and
(3) are further relations that must enter the lift. Whether the 236
equations of §2 generate J in all degrees is open. The calculation does
not show that $S/J$ is Cohen–Macaulay or that it has a resolution of
length 35.
