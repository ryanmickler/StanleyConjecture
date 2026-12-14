# Four tall columns at capacity two

**13 December 2026.** For a vertical strip in four columns, each
gaining at least two cells, we computed the ordinary tangent-cone
ideal through degree three. After removing smooth factors and linear
equations, the ideal has **184 minimal quadrics, 52 minimal cubics
and 1,448 linear syzygies on the quadrics**. The new cubics relate
minors of the velocity matrix to complementary minors of the
average matrix. They are the first obstruction to using the
quadratic presentation of [three tall columns](chessboard-resolution.md)
unchanged in higher rank.

This is a written reduction and an exact calculation over the
rationals. The generating degrees above three, the depth and the
full minimal resolution remain undetermined here.

## 1. The cone being computed

Let $T=(\mu,\nu;\lambda)$ have positive ordinary Littlewood–Richardson
coefficient with $\mu=(2,2,1^k)$, $k\ge0$, and set
$N:=|\lambda|=|\nu|+k+4$. Suppose $\lambda/\nu$ has at most
one new cell in each row and exactly four growing columns of
heights at least two. Work over the complex numbers. The cone
$\mathrm{TC}_T$ uses the ordinary maximal-ideal filtration of
the reduced union germ at the monomial triple. Keep the scheme
structure of the associated graded ring.

The determinant graph in `62e77ad:notes/bdd_two_column_germ.md`,
Theorems 1 and 4, and the collision coordinates in
`614540e:notes/bdd_diagonal.md`, §2, (3)–(4), give the setup of
[the preceding calculation, §1](chessboard-resolution.md#1-three-tall-columns-and-two-roots).
These local citations refer to written proofs in this clone.
They can be read with `git show`.

Complete the square in the quadratic polynomial as
$P(y)=(y-e)^2-\sigma$. Remove the free center e and its zero
dual. The remaining differential graph G has dimension 35
in 70 variables. The computation below is for the ideal J
of $\mathrm{TC}_0G$. To recover $\mathrm{TC}_T$ in the original
product of Hilbert tangent spaces, extend by $2N-35$ smooth
variables and tensor a resolution with the Koszul complex on
$2N-35$ independent linear equations. Indeed the product ambient
dimension is $4N$ and the residual cone has no linear equations.
In the [flow ambient](../../macdonald_flow_tangent_cone.md), §3,
(6), the number of zero coordinates is instead $k+1$, since
the total codimension there is $k+4+32$.

### Averages, velocities and the scalar

Use **cofactor indexing** in this note. Thus A here is the
transpose of the adjugate coordinate in the preceding note.
For a four by four matrix B write $\mathrm{cof}(B)$ for its
cofactor matrix. One point of the hook graph H on the open
chart $V\ne0$ has coordinates

~~~math
 p=(B,A,U,V),\qquad A=\mathrm{cof}(B)/V,\qquad
 U=\det(B)/V^2,\qquad f(p)=UV.
~~~

Take two such points. With $r^2=\sigma$ and $r\ne0$ set

~~~math
 X=(B,A,U,V):=(p_++p_-)/2,\qquad
 Y=(D,E,h,\kappa):=(p_+-p_-)/(2r).
~~~

Here unadorned letters in X denote averages, and those in Y
are divided differences. Write $A:D:=\sum_{ij}A_{ij}D_{ij}$
and $\delta f:=f(p_+)-f(p_-)$. The scalar c has the normalization
of [the three-column proof](chessboard-resolution.md), (1),
which is minus twice the c in `614540e:notes/bdd_diagonal.md`, (6).
Explicitly,

~~~math
 c:=-\frac{\delta f-2r\,A:D+2r\,U\kappa}{r^3},
 \qquad \sigma c=2A:D-4U\kappa-2hV.                       \tag{1}
~~~

The graph is the closure of these coordinates. We work in the
polynomial ring $S:=\mathbb C[X,Y,c,\sigma]$. Every coordinate
has ordinary degree one, including $\sigma$ and c.

## 2. The minimal generators through degree three

Use indices 0 through 3. For row and column subsets I and L
of the same cardinality write $[I,L]B$ for the minor taken in
increasing order, and define

~~~math
 [I,L]^* B:=(-1)^{\sum I+\sum L}[I^c,L^c]B .
~~~

### The quadrics

The one-root tangent cone has the following list Q of 83 quadrics.
See [the strip ideal, §§1 and 4](../../geometric_symmetries/hook_matrix_cone.md) at `28375a8`
with pivots $a=-U$ and $b=V$ and the transpose convention above.

~~~math
 VA,\qquad BA^{\mathsf T}-UV I_4,\qquad
 B^{\mathsf T}A-UV I_4,\qquad [I,L]A\quad(|I|=|L|=2).
~~~

Keep 16 entries of the first array, 31 of the two products
because the traces agree, and all 36 minors. The complete list
of independent quadrics in J is

| Source | Equations | Count |
|---|---|---:|
| Averages | $Q(X)$ | 83 |
| Divided differences | $dQ(X)[Y]$ | 83 |
| Scalar identity | $\sigma c-2A:D+4U\kappa+2hV$ | 1 |
| Other collision products | $cA_{ij}$ and $cV$ | 17 |
| **Total** | | **184** |

For the first two lists, average the equations of H on the two
copies and take their divided differences. The lowest terms
are the quadrics indicated, as in [the two-copy theorem](chessboard-resolution.md#7-two-copies-of-the-hook-syzygies).
Equation (1) gives the scalar identity. The calculation in §3
verifies the other products and completeness of the list.

### The cubics

The following 52 equations form a basis modulo multiples of
the quadrics. For each pair of two-element subsets take

~~~math
 \boxed{4\kappa[I,L]E+c[I,L]^*B=0.}                       \tag{2}
~~~

For each pair of three-element subsets take

~~~math
 \boxed{4[I,L]E+cU[I,L]^*B=0.}                            \tag{3}
~~~

For example, using the first two rows and columns in (2) gives

~~~math
 4\kappa(E_{00}E_{11}-E_{01}E_{10})
             +c(B_{22}B_{33}-B_{23}B_{32})=0.
~~~

The complementary positions are visible on the two lattice
arrays. These are matrix sites, distinct from physical cells
of a Stanley diagram.

~~~text
         E                         B
     0  1  2  3                0  1  2  3
  0  ●  ●  ·  ·             0  ·  ·  ·  ·
  1  ●  ●  ·  ·             1  ·  ·  ·  ·
  2  ·  ·  ·  ·             2  ·  ·  ●  ●
  3  ·  ·  ·  ·             3  ·  ·  ●  ●
~~~

There are $6^2=36$ equations in (2) and $4^2=16$ in (3).
In particular a resolution computed from just the two copies of
the hook equations and the collision quadrics would miss minimal
generators already in degree three.

## 3. Exact verification of the equation spaces

The main issue is that a polynomial of degree d may be the
lowest part of a relation with terms of larger ordinary degree.
The check includes **all** such corrections in each relevant
weight. It does not impose a degree-three cutoff on the graph
before degeneration.

### Finite blocks

Give a variable eight row and column counts and two additional
integers $(v,j)$. Let $e_{il}$ denote the eight-vector marking
row i and column l, and write 1 for the all-ones vector. The
first nine entries are the exponents from rescaling rows and
columns of the original B matrix and rescaling V. The last
integer records the power of $r^{-1}$ at fixed $p_+,p_-$.

| Variables | Endpoints | v | j |
|---|---|---:|---:|
| $B_{il},D_{il}$ | $e_{il}$ | 0 | 0, 1 |
| $A_{il},E_{il}$ | $1-e_{il}$ | −1 | 0, 1 |
| $U,h$ | 1 | −2 | 0, 1 |
| $V,\kappa$ | 0 | 1 | 0, 1 |
| c | 1 | −1 | 3 |
| $\sigma$ | 0 | 0 | −2 |

Fix a weight and let n be the sum of its four row counts in
this paragraph. If a monomial uses a cofactor letters, b original
matrix letters, p letters from $U,h$, q from $V,\kappa$ and g
copies of c, then

$$ n=3a+b+4p+4g,\qquad q=v+a+2p+g. $$

This bounds all five counts. Mark some letters as velocities.
If there are l marks, the exponent of $\sigma$ must be
$(l+3g-j)/2$, a nonnegative integer. This gives a finite
enumeration even though the last two weights can be negative.

For degree d take every weight occurring in $S_d$ and every
monomial in that weight of length **at least d**. Permuting
rows and columns independently reduces to sorted endpoint counts.
The cofactor and determinant signs rescale variables under
these permutations, preserving ranks. Restore multiplicities
by the two permutation orbit sizes.

### Evaluation on the two copies

Set $r=1$ within a block. This loses no relation because the
power of r is common. Evaluate at $X=(p_++p_-)/2$ and
$Y=(p_+-p_-)/2$ using (1) for c. The two hook points are
independent. Work in the tensor product of their coordinate
rings, retaining the **inhomogeneous** hook equations on each
side. These are the two product equations from §2 and

~~~math
 VA=\mathrm{cof}(B),\qquad
 [I,L]A=U[I,L]^*B\quad(|I|=|L|=2).
~~~

For completeness, these equations suffice on one copy.
Their lowest terms generate the entire one-root tangent ideal
by the strip theorem. All equations are homogeneous in the
first nine weights. In a fixed weight, subtract monomial
multiples to remove the lowest part of a relation and repeat.
Ordinary length strictly increases and is bounded by the
count equations above with $g=0$. Hence the process terminates.
This justifies computing a basis of each one-root block by
ordinary rational row reduction of all equation multiples.

Process the two-root monomials in decreasing order of length.
Track dependencies of their evaluations. For a dependence whose
last column has length d, retain its terms of length d. The span
is exactly $J_d$. In fact these dependencies span the projection
onto length d of the kernel on all lengths at least d. Every
initial relation of degree d occurs this way, including monomial
multiples of earlier relations. Conversely every nonzero projected
dependence is the lowest part of a graph relation. The weight
decomposition commutes with taking the lowest part.

The checker uses integer elimination with exact divisions. It
evaluates twice each coordinate except $\sigma$ to avoid halves
and restores the power of two of each monomial before taking
the initial form. It compares both the rank and the containment
of the proposed equations in the computed space in each block.

## 4. Ranks and consequences for the resolution

Run [the exact checker](../../../tools/check_flow_four_columns.py)
from the repository root with assertions enabled.

~~~sh
python3 -B tools/check_flow_four_columns.py
~~~

The run on 13 December 2026 passed. Blocks and terms are counts
after permutation reduction. The ranks and quotient dimensions
restore the orbit multiplicities.

| Degree | Blocks | Terms including corrections | Span from quadrics | Dimension of J in degree | Quotient dimension |
|---:|---:|---:|---:|---:|---:|
| 1 | 10 | 10 | 0 | 0 | 70 |
| 2 | 72 | 549 | 184 | 184 | 2,301 |
| 3 | 386 | 20,353 | 11,432 | 11,484 | 48,156 |

Thus $J_3/S_1J_2$ has dimension $11{,}484-11{,}432=52$.
The kernel of multiplication from $S_1\otimes J_2$ to $J_3$
has dimension $70\cdot184-11{,}432=1{,}448$. In the minimal
resolution of $S/J$, the known low-degree terms are

~~~math
 \cdots\longrightarrow
 S(-3)^{1448}\oplus F_{2,\ge4}
 \longrightarrow
 S(-2)^{184}\oplus S(-3)^{52}\oplus F_{1,\ge4}
 \longrightarrow S\longrightarrow S/J\longrightarrow0.
~~~

Here $F_{i,\ge4}$ denotes the unknown summands generated in
degrees at least four. The calculation determines dimensions
and the indicated equations. It does not construct all
differential matrices.

**Stopping point.** The [relative chessboard construction](chessboard-resolution.md#6-resolving-by-relative-chessboards)
uses the rank-one minors of A for its first filtration.
Equations (2) and (3) specify additional relations that must
enter the lift. Whether the 236 equations above generate J in
all degrees remains open here. No assertion of Cohen–Macaulayness
or of a length-35 resolution follows from this calculation.
There are no new Lean declarations or admissions.
