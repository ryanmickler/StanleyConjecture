# BDD for the input $(2,1^k)$ in all sizes

**Lean proof, 12 December 2026.** [The family theorem](../../StanleyConj/Hook21BddTarget.lean#L77)
proves Ben Dali and D’Adderio’s Conjecture 3 for either input
$(2,1^k)$ and every output, including the zero coefficient for a size
mismatch. The Lean conclusion is the normalized polynomial in
$\alpha,\gamma$. The separate shifted statement in $X,Y$ has a
written proof below.

For the normalization, a worked example and the point where the
proofs diverge, see [Macdonald and Jack for the hook family](examples.md).
Here $k$ counts parts equal to one, as in Lean.

The [Pieri calculation](double_pieri.md) reduces Schur multiplicities above
one to a window. The proof for this range, including its balanced
expansion, uses no admissions. The multiplicity-zero and one cases
use [three cited inputs](../progress/bdd_hook21.md#proof-dependencies-and-checks).
A [later proof](hook_inputs.md) treats every multiplicity by one
factorization and uses no admissions. The conjecture also holds for
[every hook input](refined_equivariant.md#the-physical-coefficient-for-every-hook),
by a geometric proof. The proof here follows an earlier strategy, closer to
Mickler's work on windows.

### Lean proof map

| Step | Status and location |
| --- | --- |
| Physical Macdonald coefficient to the window, §2 | Proved by [`macPair_hook21_eq_window`](../../StanleyConj/Hook21BddResidue.lean) |
| Window to the rational function $H$, (2)–(3) | Proved by [`PMacF_eq_pathSeries`](../../StanleyConj/Hook21BddLabels.lean) |
| Independent maxima and exact covers, (5) | Proved for integer demands by [`Path.identities` and `Path.cover_iff`](../../StanleyConj/Hook21BddPath.lean) |
| Full-path coefficients after clearing the denominator, (6) | Proved by [`Path.fullPath_series`](../../StanleyConj/Hook21BddSeries.lean). The family theorem does not depend on it |
| Uniqueness of the supported solution, (6) | Proved by [`Path.fullPath_unique`](../../StanleyConj/Hook21BddSupport.lean). The family theorem does not depend on it, and `Hook21BddTarget` does not import this module |
| Independent vertex factors after multiplying by $W$ | Proved by [`Path.weightedCoefficient_eq`](../../StanleyConj/Hook21BddEdges.lean) |
| Rational decomposition of the integrand, (7) | Proved by [`weightedIntegrand_split` and `pathSeries_split`](../../StanleyConj/Hook21BddConstantTerm.lean). The family theorem does not depend on either |
| Endpoint choices for the constant term, (8) | Proved by [`Path.constant_term_iff` and `Path.endpointProduct_eq`](../../StanleyConj/Hook21BddSeries.lean) |
| [Equal-degree summation](hook_family_nonnegativity.md#a-coefficientwise-comparison) and comparison of the expansions, (6)–(9) | Proved for every rational sum by [`physicalGraph_total`](../../StanleyConj/Hook21BddPhysical.lean) |
| Endpoint and pivot cancellation starting from (8) | Proved by [`Path.single_coefficient`](../../StanleyConj/Hook21BddEndpoint.lean) |
| Integer lower bounds and simultaneous attainment, §4 | Proved by [`Feasible.bounds`](../../StanleyConj/Hook21BddFeasible.lean) and [`attain`](../../StanleyConj/Hook21BddAttain.lean) |
| Rational minimization and independent supports, §§4–5 | Proved by [`minimizing_costs`](../../StanleyConj/Hook21BddChoice.lean) and [`Optimal.independent` and `Optimal.restrict`](../../StanleyConj/Hook21BddOptimal.lean) |
| Exchange exclusions and balance, §5 | [Square exchanges](../../StanleyConj/Hook21BddExchange.lean), [edge exclusions](../../StanleyConj/Hook21BddExclusions.lean) and [pivot replacements](../../StanleyConj/Hook21BddPivotExchange.lean) give [`signCounts_holds`](../../StanleyConj/Hook21BddBalance.lean) |
| Assignment to one full cone, §6 | [`exists_assigned` and `Assigned.unique`](../../StanleyConj/Hook21BddCells.lean), [`unique_piece`](../../StanleyConj/Hook21BddPieces.lean) and [`Piece.full`](../../StanleyConj/Hook21BddPartition.lean) |
| Integral numerator and geometric denominator, §6 | [`lift_exponents`](../../StanleyConj/Hook21BddMonomial.lean) and [`portion_total`](../../StanleyConj/Hook21BddConeTotal.lean) |
| Sum over all full supports, §6 | [`pathSeries_expansion`](../../StanleyConj/Hook21BddPartition.lean) and [`WindowExpansion_holds`](../../StanleyConj/Hook21BddTarget.lean#L40) |
| Finite sum to normalized nonnegativity, (10) | Proved by [`ConeSum.nonneg`](../../StanleyConj/Hook21BddFan.lean) |
| Normalized Macdonald coefficient, all hook triples | [Higher multiplicities](../../StanleyConj/Hook21BddTarget.lean#L60), [multiplicity zero and one](../../StanleyConj/BddSmallMultiplicity.lean) and [both input orders](../../StanleyConj/Hook21BddTarget.lean#L77) |

The three entries marked above record Lean proofs of identities (6) and (7) of this note. The
elaborated proof of the [family theorem](../../StanleyConj/Hook21BddTarget.lean#L77) does not mention
them: it reaches the endpoint cancellation through `Path.weightedCoefficient_eq`,
`Path.constant_term_iff` and `Path.single_coefficient`. This was checked on 17 December 2026
at `faf321b` by collecting the constants reachable from the type and proof term of the theorem.
Every other declaration of the table is reachable, with one exception. The row "Higher multiplicities"
links [`bddNonneg_hook21_of_lShaped`](../../StanleyConj/Hook21BddTarget.lean#L60), which is
`bddNonneg_hook21_of_lShaped_of_window` (`Hook21Bdd.lean`) with the window hypothesis supplied by
`BddHook21Window_holds`. The family theorem reaches `bddNonneg_hook21_of_lShaped_of_window` and does
not reach this wrapper, which `Hook21Combined` uses. A second walk on 18 December 2026 found the
exception.

The [equal-degree comparison](hook_family_nonnegativity.md#a-coefficientwise-comparison) identifies
any rational sum of the lattice graph with the path series $H$.
The [partition](../../StanleyConj/Hook21BddPartition.lean) constructs such
a sum. Its identity is independent of the sign count. The count is
needed to clear the geometric denominators with the correct sign.

## 1. The result and the geometric question

**Theorem.** Let $\nu=(2,1^k)$ for any $k\ge0$, let $\mu$ be any
partition, and take $N=|\lambda|=|\mu|+|\nu|$. For integral
Macdonald polynomials put

$$ G_{\mu\nu;\lambda}:=\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}. $$

Then

$$ G_{\mu\nu;\lambda}(1+X,1+Y)\in ℕ[X,Y],\qquad \gamma^{-2N}G_{\mu\nu;\lambda}(1+\alpha\gamma,1+\gamma)\in ℕ[\alpha,\gamma]. $$

Thus [Ben Dali and D'Adderio, *Macdonald characters from a new
formula for Macdonald polynomials*, arXiv:2404.03904v2,
(35)–(36) and Conjecture 3, pp. 18–19](https://arxiv.org/pdf/2404.03904v2#page=19)
holds for this input. Input exchange is immediate. Simultaneous
transposition exchanges $q,t$ by [Macdonald VI (8.6), p. 353](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=364)
and preserves the shifted sign. The coefficient of $\gamma^0$ gives Stanley 8.3
for this family by [the Jack specialization](../../StanleyConj/BddPairPolynomial.lean).

The [Lean proof for Jack](../../StanleyConj/Hook21Target.lean)
uses [Geo.classP_nonneg](../../StanleyConj/GeoTheorem1.lean) for the
active factor. The dimensions of the two coordinate sections
force fixed hook counts on the top-dimensional components, and
[Geo.degeneration_nonneg](../../StanleyConj/GeoDegeneration.lean)
uses additivity of multidegrees with positive multiplicities.
Extending that step directly to the full $K$-polynomial would
lose the intersection corrections. For instance for coordinate
subspaces $L,M$ in one ambient space the exact sequence of their
union gives

$$ 𝒦(L\cup M)=𝒦(L)+𝒦(M)-𝒦(L\cap M). $$

Our method partitions the lattice into disjoint pieces *before*
multiplying by the ambient denominator. We prove the resulting
identity directly from the Macdonald double Pieri formula.

The argument has three parts. Section 3 calculates the coefficient
at every lattice point from a path with two free endpoints. The
pivot accounts for the range of ways to cover the interior by
edges. Sections 4–5 subdivide the lattice into cones on which
the exponents are linear. A choice among minimizing representations
forces the same number of positive and negative labels in every
maximal cone. Section 6 assigns shared faces to just one cone
and sums geometric series. This gives the positive formula (10).

**Source of the construction.** In the companion project
`stanley/hidden_structure_2/positivity_notes.md` at `e23bafa`,
§§18–19, Proposition 19.1 describes a bidiagonal slice of the
matrix model. Conjecture 19.2 proposes a complete unimodular fan
with a monomial basis of the slice, and Proposition 19.3 uses a
generic displacement to sum over that fan. The notes report
computations for two through five columns. We use the projected
weights and the displacement from that argument. The path
identity below proves the requisite series without identifying
a basis of the coordinate ring. The proof allows cones of arbitrary
lattice index. We do not assume the conjecture, the regular
sequence, or the identification of the model's $K$-polynomial.

## 2. The rational function to expand

Use [the hook calculation, Sections 2–4](double_pieri.md#2-the-two-pieri-steps)
adapted from `95456f6`, which derives the factorization using Macdonald,
*Symmetric Functions and Hall Polynomials*, 2nd ed. (1995),
[VI (6.23)–(6.24)(iv), pp. 340–341](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=351)
and [VI (8.1)–(8.7), pp. 352–353](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=363).
Its $\xi$ is our $\nu$ and its $k$ is our $k+2$.
The cases outside vertical strips already follow from that
calculation. A vertical strip in one column gives zero. Let
$n=m+1\ge2$ be the number of active columns of the vertical
strip $\lambda/\mu$. Its Schur multiplicity is $m$.

We restate the independent variables of [the lattice calculation](double_pieri.md#3-the-lattice-and-the-physical-hooks).
The nodes $x_i,y_i$ for $0\le i\le m$ satisfy

$$ x_i/y_i=q l_i,\qquad y_{i-1}/x_i=t w_i\quad(1\le i\le m\text{ for the latter}). $$

For heights $h_i$ and numbers $a_i',b_i'$ of unused columns
and rows in gap $i$, the physical values are $l_i=t^{h_i-1}$
and $w_i=q^{a_i'}t^{b_i'}$. Put $A_{ij}:=x_j/y_i$, $\beta:=q/t$, and define the
following Laurent monomials, also called labels.

$$ d_i:=\beta/A_{ii},\qquad s_i:=\beta/A_{i-1,i}\ (1\le i\le m),\qquad D:=\prod_{i=0}^m d_i,\qquad \pi:=D/\beta. $$

Use $\tau:=A_{m0}$ and let $ℒ$ consist of all $A_{ij}$
except $\tau$, all $d_i,s_i$, and the pivot $\pi$. These are the
coordinate characters of the proposed slice. We use the sign and
positive hook monomial $h_z$ of each label $z$ as follows.

| Sign | Labels | $h_z$ |
| --- | --- | --- |
| Positive | $A_{ij}$ with $i\ge j$, and $s_i$ | $z$ |
| Negative | $A_{ij}$ with $i < j$, and $d_i,\pi$ | $z^{-1}$ |

Every $h_z$ has nonnegative exponents in $q,t,l_i,w_i$. This
follows from the adjacent ratios, including $d_i^{-1}=t l_i$,
$s_i=q w_i$ and $\pi^{-1}=qt^{n-1}\prod_i l_i$.

Let $U^+$ be the product of the $n^2$ binomials with monomials
$A_{ij}$ for $i\ge j$ and $1/A_{ij}$ otherwise, each minus 1,
including the missing corner. Write $B:=1/\beta$. The signed
window factor in [equations (5)–(6)](double_pieri.md#4-the-residue-sum-and-the-residual-unit)
is

$$ P_n^+=U^+\big((\pi^{-1}-1)\chi-(D^{-1}-1)\big),\qquad \chi:=B^{-m}\sum_{j=0}^m\prod_{i=0}^m\frac{1-BA_{ij}}{1-A_{ij}}\prod_{l\ne j}\frac{1-Bx_l/x_j}{1-x_l/x_j}. \qquad\text{(1)} $$

The residual unit of the lattice formula is already included in
$P_n^+$. The physical Macdonald coefficient is the product of $P_n^+$ with the
exterior and observer factors $F^+𝒪^+$ of [equation (4)](double_pieri.md#3-the-lattice-and-the-physical-hooks),
together consisting of $2N-n^2-1$ reversed physical hooks.

Put $W:=\prod_i(1-d_i)\prod_i(1-s_i)$, using each index in its
own range, and define

$$ H:=\frac{1-\tau}{W}\left(-D\chi+\frac{\pi(1-D)}{1-\pi}\right). \qquad\text{(2)} $$

Then with $c_+:=\binom{n+1}{2}-1$,

$$ P_n^+=(-1)^{c_+}\prod_{z\text{ negative}}h_z\ H\prod_{z\in ℒ}(1-z). \qquad\text{(3)} $$

Indeed multiplying (2) by the last product gives
$\prod_{i,j}(1-A_{ij})$ times $-D\pi$ times the bracket in
(1). The product over all $A$ equals $U^+$ times
$(-1)^{c_++1}\prod_{i < j} A_{ij}$. This proves (3).

## 3. An identity on a path

Set $u_i:=y_i/y_m$, $v_j:=x_0/x_j$ and $b:=\beta/\tau$.
Thus $u_m=v_0=1$ and $A_{ij}=\tau/(u_i v_j)$. Treat
$b,\tau,u_0,\ldots,u_{m-1},v_1,\ldots,v_m$ as independent
variables. These $2n$ variables recover all $A_{ij}$ and $\beta$.

Consider the path with $2m$ interior vertices and two endpoints
in the order

$$ v_0,\ u_0,\ v_1,\ u_1,\ \ldots,\ v_m,\ u_m. $$

Number the vertices from 0 to $2m+1$. Edge $i$ joins vertices
$i,i+1$. Its label is $b$ times the product of those two variables,
so the consecutive edge labels are $d_0,s_1,d_1,\ldots,s_m,d_m$.
Write $𝐱$ for the ordered list of the interior variables.
Then $\pi=b^m𝐱^{𝟏}/\tau$.

For an integer vector $r$ of demands at interior vertices, let
$T(r)$ be the maximum of the sums of demands on sets of pairwise
nonadjacent vertices, allowing the empty set. Write $T=T(r)$
and $T_{L},T_{R},T_{LR}$ for the corresponding maxima with the first
interior vertex, the last, or both deleted. Put

$$ U:=\sum_{i\text{ odd}} r_i,\qquad V:=\sum_{i\text{ even}} r_i,\qquad a:=T_{L}-V,\qquad c:=T_{R}-U,\qquad e:=\max(a,c). $$

The even and odd sets show $a,c\ge0$. Use alternating sums
$\sigma_i:=\sum_{j=1}^i(-1)^{j+1}r_j$, including $\sigma_0=0$,
and set

$$ l:=\max_{i\text{ even}}\sigma_i,\qquad h:=\min_{i\text{ odd}}\sigma_i,\qquad g:=\max(h-l,0),\qquad E(r):=e-g. $$

**Path identity.** As a generating function in these variables,

$$ H=\sum_{r\in ℤ^{2m}} 𝐱^r b^{T(r)}\tau^{E(r)}. \qquad\text{(4)} $$

Thus this series has a single monomial above each projected
lattice point. This assertion concerns the rational function (2).

For example, with two active columns write $r=(r_1,r_2)$.
Then $T=\max(0,r_1,r_2)$ and $E=-\min(r_1,r_2)$. At $r=(1,1)$,
the monomial in (4) is $b u_0 v_1/\tau=\pi$. Using the single
interior edge $s_1$ instead would give $b u_0 v_1$. Both have
the same projection. The factor $1/\tau$ is essential to the
full character.

### Edge covers

For a path with arbitrary demands $p_i$, the maximum independent
sum is the minimum sum of nonnegative edge multiplicities whose
incident sums dominate the demands. Indeed every cover bounds
every independent sum. Process the vertices from left to right
with incoming value initially zero. At vertex $i$ choose outgoing
value $f_i=\max(0,p_i-f_{i-1})$. At the last vertex add this
value to its incoming edge instead. The sum of the $f_i$ is the
independent maximum, since each $f_i$ is the increase in the
maximum on adjoining vertex $i$ to the preceding prefix. This
follows by considering the two choices for the new vertex. This works for paths with at least two
vertices, with real demands as well. For the interior path we
can also allow edges to the two endpoints.

An **exact** cover of the interior means that the incident sums
equal $r_i$. If the multiplicity of edge 0 is $z$, the other
multiplicities are $z-\sigma_i$ for even $i$ and $\sigma_i-z$
for odd $i$. Thus exact covers exist precisely for $l\le h$,
with $l\le z\le h$. Their sizes are $V+z$.

We need the identities

$$ l\le h\ \Longleftrightarrow\ a=c=0,\qquad T=V+l\ \text{ if }l\le h,\qquad T_{L}+T_{R}-T-T_{LR}=g. \qquad\text{(5)} $$

An exact cover bounds $T_{L}$ by $V$, since edge 0 cannot be used
and every other edge meets an even interior vertex. Likewise
$T_{R}\le U$. Conversely if some even $\sigma_{2j}$ exceeds some
odd $\sigma_{2k-1}$, then for $j\ge k$ replace vertices
$2k,2k+2,\ldots,2j$ of the even set by
$2k+1,2k+3,\ldots,2j-1$. This increases its sum by the difference
and still avoids vertex 1. For $j < k$ replace the odd vertices
$2j+1,\ldots,2k-1$ of the odd set by the even vertices strictly
between them. The increase is the same and the set avoids
vertex $2m$. This proves the equivalence. Taking all odd vertices
up to $2j$ and all even ones thereafter gives $V+\sigma_{2j}$.
The cover at $z=l$ proves the stated value of $T$.

For the last identity start the prefix recursion at incoming
value $z\ge0$. Its final value is $T-T_{R}$ at zero and $T_{L}-T_{LR}$
for sufficiently large $z$. The function is continuous and
piecewise linear. On each open linearity interval its slope
is zero if any step has truncated to zero, and is 1 where every step was strictly positive, since
there are $2m$ steps. This last condition is $l < z < h$ away from
breakpoints. The increase is $g$, as claimed.

The Lean proof of (5) uses the discrete update that appends two
vertices. The endpoint difference is the positive part of $h-l$,
and after the interval becomes empty the two pairs of endpoint
maxima differ by a common additive constant. This proves the same
integer identity without differentiating.

### Recovering the residue

Introduce a variable $z$ and weights $w$ on the **full** path.
At $u_i$ use $u_i z$ and at $v_j$ use $v_j/(\tau z)$, including
the two endpoints. The product of adjacent weights times
$\beta=b\tau$ is the corresponding edge label. Denote the endpoint
weights by $w_0,w_{2m+1}$ and write $T_{\rm full}$ for the
independent maximum on the full path. The prefix recursion gives

$$ F:=\sum_{p\in ℤ^{2m+2}} w^p\beta^{T_{\rm full}(p)}=\frac{(1-\beta)\prod_{i=1}^{2m}(1-\beta w_i)}{W\prod_{i=0}^{2m+1}(1-1/w_i)}. \qquad\text{(6)} $$

In fact, given incoming $f_{i-1}$, a zero outgoing value allows
$p_i=f_{i-1}-j$ for $j\ge0$. A positive outgoing value forces
$p_i=f_{i-1}+f_i$. The incoming powers supplied by the next
vertex give the factor

$$ \frac1{1-1/w_i}+\frac{\beta w_i w_{i+1}}{1-\beta w_i w_{i+1}}=\frac{1-\beta w_{i+1}}{(1-1/w_i)(1-\beta w_i w_{i+1})}, $$

with $w_{2m+2}=1$ at the end. Multiplication proves (6).
For convergence one can take $0<|\tau|<1$, the interior variables
of modulus near 1, $|z|=|\tau|^{-1/2}$ and $|b|$ sufficiently
small. All the geometric series converge absolutely there,
including that for $\pi$. Use generic distinct poles. We obtain
rational identities by summing on this open range.

Take the constant term in $z$ on that circle,

$$ J:=[z^0]\frac{(1-\beta w_0)(1-\beta w_{2m+1})}{(1-\beta)^2} F=\frac{1}{W}\left(\frac{D}{1-\beta}-D\chi\right). \qquad\text{(7)} $$

To verify the second equality, multiply the integrand before
taking the constant term by $W$. The function is

$$ \frac1{1-\beta}\prod_{i=0}^{2m+1}\frac{1-\beta w_i}{1-1/w_i}. $$

Its limit at infinity is $D/(1-\beta)$. The other contributions to the constant term
are minus the residues of the function times $dz/z$ at the
outside poles $z=v_j/\tau$. At each such pole this gives

$$ \prod_i\frac{1-\beta/A_{ij}}{1-A_{ij}}\prod_{l\ne j}\frac{1-\beta v_l/v_j}{1-v_j/v_l}. $$

Using $v_j/v_l=x_l/x_j$, the ratio of this product to the
corresponding product in the sum of (1) before the factor
$B^{-m}$ is

$$ \prod_i\frac{-\beta}{A_{ij}}\prod_{l\ne j}\frac{-\beta x_j}{x_l}=-D\beta^m. $$

Thus the sum is $-D\chi$, proving (7).

### The two Lean identities

These two identities are proved in Lean, but the [family theorem](../../StanleyConj/Hook21BddTarget.lean#L77)
does not depend on them (see the [proof map](#lean-proof-map)).
[`Path.fullPath_series`](../../StanleyConj/Hook21BddSeries.lean)
proves (6) after clearing the denominator. If the first demand
is $x$ and the next one is $y$, the two factors for the first
vertex and its incident edge act on arrays by

$$ f(x,y,r)-f(x+1,y,r)-\beta\bigl(f(x-1,y-1,r)-f(x,y-1,r)\bigr). $$

Here $r$ is the remaining list. For the full-path array this
vanishes unless $x=0$. At zero it equals the shorter path array
multiplied by $1-\beta w_1$. Iterating gives the numerator
coefficient for every list of at least two demands. The calculation
does not assume convergence.

[`weightedIntegrand_split`](../../StanleyConj/Hook21BddConstantTerm.lean)
proves the rational decomposition in (7) over a field. Put
$\xi_i:=1/y_i$ and $C_j:=x_j$ in the notation of Section 2, and rescale
the auxiliary variable to give weights $z/\xi_i$ and $1/(C_j z)$.
Assume $\beta\ne0,1$. Each list of nodes has distinct nonzero
entries and $\xi_i C_j\ne1$ for all pairs. The proof uses the
[Lagrange summands](../../StanleyConj/KernelSymmetry.lean) with
parameters $\beta,\xi,C/\beta$. Moving the extra node from zero
to $z$ gives the exact decomposition

$$ \frac{1}{1-\beta}\prod_i\frac{1-\beta z/\xi_i}{1-\xi_i/z}\frac{1-\beta/(C_i z)}{1-C_i z}=\frac{D}{1-\beta}-D\chi+\sum_i a_i\frac{\xi_i}{\xi_i-z}+\sum_j b_j\frac{C_j z}{1-C_j z}. $$

The coefficients $a_i,b_j$ are independent of $z$. In the annulus
$|\xi_i|<|z|<|C_j|^{-1}$ for all $i,j$, the last two sums have
only strictly negative and strictly positive powers, respectively.
The formal statement gives this rational split away from the poles.
[`pathSeries_split`](../../StanleyConj/Hook21BddConstantTerm.lean)
also verifies the node hypotheses after physical substitution and
identifies the corrected constant with $H$.

### A coefficientwise comparison

This argument of 12 December 2026 gives an alternative to the
annulus calculation. Lean now proves this comparison for any rational
sum of the graph of (4). The cone construction in §§4–6 must supply
existence.

**Support.** Keep $\beta$ formal. At degree $a$ in $\beta$, every
demand in the full path is at most $a$, and $a$ is nonnegative.
The empty set and singleton independent sets give these bounds.
On unrestricted bilateral arrays one cannot in general cancel a
binomial. For example, $1-z$ annihilates the array with every
coefficient equal to one. On the indicated support one can invert
an edge factor by descending in $a$, then invert a vertex factor
by increasing its demand past $a$.
[`Path.fullPath_unique`](../../StanleyConj/Hook21BddSupport.lean)
proves uniqueness of the array satisfying the cleared equation
over the field of Laurent series in $\beta$ with rational coefficients.
No later step of the Lean proof uses this uniqueness.

**Clear just the edges.** Multiplying by $W$ and then taking the
two endpoint differences divided by $(1-\beta)^2$ gives the
following coefficient at full demands $p$.

$$ \frac{1}{1-\beta}\prod_i c(p_i). $$

Each factor is $c(a):=1-\beta$ for $a\le0$, $c(1):=-\beta$ and
$c(a):=0$ for $a>1$.

[`Path.weightedCoefficient_eq`](../../StanleyConj/Hook21BddEdges.lean)
proves this over every field for $\beta\ne0,1$. Indeed clearing
one edge gives the tail supported on nonpositive demands times
the shorter array with the next vertex weighted by $1-\beta w$.
After the last edge, the two endpoint differences give all vertices
the same weight.

**Match the two sides.** For each nonzero contribution put
$k_i:=1-p_i$. All $k_i$ are nonnegative. The exponent of $z$
vanishes exactly when the two sides have equal sums of the $k_i$,
say $d$, since each side has $n$ vertices. For nodes $X$ define

$$ R_X(u):=\prod_{i=0}^{n-1}\frac{\beta-X_i u}{1-X_i u}=\sum_{d\ge0}r_d(X)u^d. $$

The generating function of $c(1-k)$ for $k\ge0$ is
$(u-\beta)/(1-u)$. Each vertex thus introduces a minus sign
relative to the factor in $R_X$. All $2n$ signs cancel. The weights
$z/\xi_i$ and $1/(C_j z)$ supply the common monomial
$1/\prod_i(\xi_i C_i)$ and one node for each unit of $k_i$.
Marking the common degree by $s$, the constant term after
multiplication by $W$ becomes

$$ \frac{1}{(1-\beta)\prod_i(\xi_i C_i)}\sum_{d\ge0}r_d(\xi)r_d(C)s^d. $$

For each $d$ only finitely many demands occur. This is a power
series in $s$ with coefficients in the field of the independent
nodes and $\beta$. To evaluate it, put

$$ A_j(C):=\prod_{\ell\ne j}\frac{\beta C_j-C_\ell}{C_j-C_\ell}. $$

The partial fractions are

$$ R_C(u)=1+(\beta-1)\sum_j\frac{A_j(C)}{1-C_j u}. $$

Both sides have value 1 at infinity. Multiplying by $1-C_j u$
and evaluating at $u=1/C_j$ gives $(\beta-1)A_j(C)$ on both
sides. The poles are simple and distinct, proving the identity.
Consequently

$$ \sum_{d\ge0}r_d(\xi)r_d(C)s^d=\beta^n+(\beta-1)\sum_j A_j(C)R_\xi(C_j s). $$

On the right $R_\xi(C_j s)$ has denominator
$\prod_i(1-\xi_i C_j s)$. Thus **the rational expression** may
be evaluated at $s=1$ when the nodes do not collide. No evaluation
of an arbitrary formal series at 1 is required. For the unmarked
rational expression one has

$$ \sum_j A_j(C)R_\xi(C_j)=\beta^n\chi. $$

Indeed the other $m$ columns in $A_j(C)$ give the factor $\beta^m$
in (1), and the $n$ rows give $\beta^n$. Since
$D=\beta^n/\prod_i(\xi_i C_i)$ the corrected total for the
weighted integrand is $D/(1-\beta)-D\chi$, as in (7) after
multiplication by $W$.

This computation compares the expansions before physical
substitution. More precisely, multiplying all row nodes by $s$
multiplies the constant-term series by $s^{d-n}$ at total $d$.
Multiplication by $s^n$ restores the displayed marking. On the
annulus used above the original series are absolutely convergent,
so this computation agrees with the constant term there. The
partial fractions give the same rational expression independently
of the convergence range. The Lean proof makes the last comparison using finite differences.

**Rational sums in Lean.** For an array of weights on a lattice,
[`HasTotal`](../../StanleyConj/Hook21BddTotal.lean) specifies its rational
sum by applying differences until only finitely many terms remain.
The difference sending $f(p)$ to $f(p)-c f(p-v)$ multiplies the
sum by $1-c$. Only nonzero factors can be used for division. These
operators commute, so the total is independent of the differences.
[Affine projection](../../StanleyConj/Hook21BddProject.lean) preserves the
total when the support meets each fiber in a finite set.

The formal proof starts with a rational sum of the array in (4).
It undoes the final difference and uses the
[exact covers](../../StanleyConj/Hook21BddExact.lean) and
[pivot correction](../../StanleyConj/Hook21BddPivot.lean) to obtain a
rational sum for the endpoint array. Multiplying by $W$ now gives
the independent vertex coefficients above. The
[finite degree fibers](../../StanleyConj/Hook21BddFiber.lean) give
the matched series. [Partial fractions](../../StanleyConj/Hook21BddEqualDegree.lean)
and the [sum of each geometric sequence](../../StanleyConj/Hook21BddDegreeTotal.lean)
determine its rational value. This proves
[`endpoint_total`](../../StanleyConj/Hook21BddEndpointTotal.lean).
Solving the resulting identity gives
[`graph_total`](../../StanleyConj/Hook21BddGraph.lean), which specializes
to [`physicalGraph_total`](../../StanleyConj/Hook21BddPhysical.lean).
This avoids using convergence of an infinite sum after specialization.

### The endpoint differences and the pivot

Fix interior demands $r$. For the constant term the total demands
on each side of the bipartition must agree after the endpoint
factors are included. Call the common total $\delta$. Before
taking the two differences, the endpoint demands are
$\delta-V,\delta-U$ respectively. For $i,j\in\lbrace 0,1\rbrace$ put

$$ M_{ij}:=T_{\rm full}(\delta-V-i,r,\delta-U-j)=\max(T,\delta+a-i,\delta+c-j,2\delta+f-i-j),\qquad f:=T_{LR}-U-V. $$

These four alternatives correspond to including neither endpoint,
just the left, just the right, or both. The coefficient of
$𝐱^r$ in $J$ is the sum over integer $\delta$ of

$$ \frac{\tau^{-\delta}}{(1-\beta)^2}\left(\beta^{M_{00}}-\beta^{1+M_{10}}-\beta^{1+M_{01}}+\beta^{2+M_{11}}\right). \qquad\text{(8)} $$

By (5), $f=a+c-T-g$. There are three possibilities.

- For $\delta\le T-e$ all four maxima are $T$. The sum of these
  terms is $b^T\tau^e/(1-\tau)$.
- For $\delta>T-e$ and $a>c$, the left-only choice strictly
  exceeds the choices without the left endpoint at $i=0$,
  for either $j$. Thus lowering the left demand by 1 lowers
  the maximum by 1 and the differences cancel. The case $c>a$
  is symmetric.
- If $a=c=e$ and $\delta>T-e$, then both endpoints together
  strictly dominate the two singleton choices for
  $\delta>T-e+g$. Lowering either demand by 1 still leaves a
  maximizing choice using both, so the differences cancel.
  On the remaining interval the three values $M_{00},M_{10},M_{01}$
  equal $\delta+e$ and $M_{11}=\delta+e-1$. This interval is
  nonempty only if $g>0$, in which case $e=0$ by (5). Its sum
  is $\sum_{j=1}^g b^{T+j}/(1-\beta)$.

The last sum is exactly the coefficient of $𝐱^r$ in
$D/((1-\beta)W)$. Indeed $1/W$ counts exact interior covers,
and multiplication by $D$ requires every even edge to occur.
Their parameter therefore satisfies $l+1\le z\le h$, and their
sizes are $T+1,\ldots,T+g$. Subtract this term from (7). We get

$$ [𝐱^r]\frac{-D\chi}{W}=\frac{b^T\tau^e}{1-\tau}. \qquad\text{(9)} $$

Finally $(1-D)/W$ counts exact covers with at least one even
edge absent. Their parameter must be $l$. Multiplication by
$\pi^j$ adds $j$ to every interior demand, at cost $b^{mj}\tau^{-j}$.
For $r-j𝟏$ the even alternating sums are unchanged and
the odd ones decrease by $j$. Thus a cover of that vector at
parameter $l$ exists for positive $j$ precisely for $1\le j\le g$.
Its size is $T-mj$. Consequently

$$ [𝐱^r]\frac{\pi(1-D)}{(1-\pi)W}=b^T\sum_{j=1}^g\tau^{-j}. $$

If $g>0$ then $e=0$, so adding (9) and multiplying by $1-\tau$
gives $b^T\tau^{-g}$. If $g=0$ the result is $b^T\tau^e$.
This proves (4). ∎

[`Path.fullPath_single_coefficient`](../../StanleyConj/Hook21BddSeries.lean)
computes the corrected difference directly from the full-path array.
For the Lean calculation, regard $\beta$ as fixed and index
coefficients by $\tau^{-\delta}$. The corrected term before the
last difference equals $\beta^T$ for $\delta\le T-e+g$ and zero
otherwise. Subtracting the coefficient at $\delta+1$ leaves just
$\delta=T-e+g$, with monomial $\beta^T\tau^{-T+e-g}$ as required.

## 4. A common subdivision for the two exponents

Write each label $z\in ℒ$ uniquely as
$𝐱^{v(z)} b^{t_z}\tau^{e_z}$. In the table a symbol
for an interior vertex stands for its unit vector, and the
endpoint symbols stand for zero.

| Label | Projected vector $v(z)$ | $t_z$ | $e_z$ |
| --- | --- | ---: | ---: |
| $A_{ij}$ | $-u_i-v_j$ | 0 | 1 |
| Edge | Sum of the two incident vectors | 1 | 0 |
| $\pi$ | $𝟏$ | $m$ | $-1$ |

Use real demands $r$ for now. Among the representations
$r=\sum_z\lambda_z v(z)$ with $\lambda_z\ge0$, the two costs
$\sum_z\lambda_z t_z$ and $\sum_z\lambda_z e_z$ have simultaneous
minima $T(r)$ and $E(r)$.

**Lower bounds.** Any independent set evaluates on a projected
column to at most $t_z$. This gives the first bound. For the
second take the following two collections of linear functions.

- For an independent set avoiding the first vertex, other than
  the full even set, take its demand sum minus $V$.
- For an independent set avoiding the last vertex, other than
  the full odd set, take its demand sum minus $U$.

Each function has value at most $e_z$ on every column. On an
edge this follows from the excluded endpoint and on $A_{ij}$
from removing at most one demand from each side. On $\pi$ it
follows since the unique independent set of size $m$ on a path
of $2m-1$ vertices consists of its alternating vertices
starting with the first.

If $e>0$, one of these functions attains $e=E(r)$. Otherwise
$l\le h$ and one attains $l-h=-g$. Indeed take indices
$2j,2k-1$ realizing $l,h$ and perform the same replacement in
the even or odd set as in (5), now with change $l-h$. The
resulting set omits at least one vertex of the original set.
This proves the lower bound even when $g=0$.

**Attainment.** If $l\le h$, take the exact cover at $l$.
Every odd edge has multiplicity at least $g$. Replace $g$ copies
of the set of all odd edges by $g$ copies of $\pi$. The costs
are $T,-g$ as required.

Otherwise put $\delta:=T-e$ and take an optimal edge cover of
the full path with endpoint demands $\delta-V,\delta-U$.
Its size is $T$ by the formula for $M_{00}$ with $i=j=0$,
which also holds for real demands. The excess of the incident
sums over the demands is nonnegative at every vertex. It totals
$T-\delta=e$ on each side of the bipartition. Both endpoints
cannot have strictly positive excess. If they did, increasing
$\delta$ a little would still admit the same cover although
the independent maximum would exceed $T$. Match the two lists
of excesses in arbitrary portions of equal mass. For each portion
between $u_i,v_j$ use its mass of $A_{ij}$ to subtract those
excesses. The forbidden pair $u_m,v_0$ is never needed.
The two costs are exactly $T,e$.

In particular both minima are maxima of finite lists of integral
linear functions. They are linear on any cone generated by labels
simultaneously minimizing the costs at a positive combination
of those labels, by equality in the two linear lower bounds.

**Lean proof for rational combinations.** The [integer argument](../../StanleyConj/Hook21BddCosts.lean)
uses the convexity of the excess as a function of the number of pivots
removed. Its zero interval and integer slopes give the second bound.
[Clearing denominators](../../StanleyConj/Hook21BddRational.lean) then
proves both bounds for rational combinations with integral projection.
The two minima are attained together, so minimizing $2T+E$ gives both.
Every individual label has strictly positive combined price when
$m\ge1$. A dependence on positive coordinates permits a motion in the
direction of decreasing score up to the first zero coefficient.
Repeating reduces the minimization to finitely many independent supports.

## 5. Balanced cones

Choose a representation of each $r$ by minimizing in succession

1. the first cost,
2. the second cost,
3. the negative of $\sum_z\lambda_z\max(0,-w_z)$,
4. the individual $\lambda_z$ in any fixed order.

Here $w_z$ is the additive weight obtained by assigning every
adjacent ratio of the nodes in Section 2 weight 1 and $\beta$
weight 0. Thus

$$ w_{A_{ij}}=2(i-j)+1,\qquad w_{d_i}=-1,\qquad w_{s_i}=1,\qquad w_\pi=-n. $$

The first two costs attain the simultaneous minima proved above.
After fixing them, the feasible set is compact since the first
cost bounds all edge and pivot coefficients and the second then
bounds all remaining coefficients. The subsequent choices give
a unique representation.

**The cones.** Its support consists of linearly independent
projected columns. Otherwise a small motion in either direction
along a dependence stays feasible, and one direction improves
the first objective that changes. At least one changes by the
final tie breaking. Every nonnegative combination on this same
support is optimal for its own demand. Indeed a strictly better
representation of any such combination could replace a small
positive multiple in the original one. Uniqueness thus implies
that cones on two optimal supports meet in precisely the face
on their common columns. They cover the whole space and there
are only finitely many. The full-dimensional cones cover it as
well, by taking limits off the lower-dimensional spans.

**Balance lemma.** Each full-dimensional cone uses $m$ positive
and $m$ negative labels.

To prove this, any portion supported on a cone may be replaced
by an alternative with the same projected vector and first two
costs for comparison. Such alternatives have the same total
additive weight $w$. A portion entirely of one sign cannot be
replaced by one using both signs, since this would strictly
improve the third objective. In the identities below a missing
corner $A_{m0}=\tau$ on the replacement side can simply be
omitted. It has zero projected vector and first cost, so the
omission strictly improves the second cost.

Consider first just the positive labels of one cone. If there
are positive $A$ labels, let $I,J$ be their sets of row and
column indices. Then $\min I\ge\max J$. Otherwise exchanging
the two column indices of two such entries would give a strictly
upper and a lower entry, by

$$ A_{ij}A_{kl}=A_{il}A_{kj}. $$

The two endpoints $m\in I,0\in J$ cannot occur together either,
since the same exchange would produce the missing corner. The
projected vectors on these rows and columns have rank at most
$|I|+|J|-1$. With one endpoint present this follows by dropping
that zero coordinate, and with neither present their two side
sums agree.

Each $i\in I$ with $i < m$ forbids $s_{i+1}$ and each $j\in J$
with $j>0$ forbids $s_j$, by the replacements

$$ A_{ij}s_{i+1}=A_{i+1,j}d_{i+1},\qquad A_{ij}s_j=A_{i,j-1}d_{j-1}. $$

These exclusions are disjoint by the order of $I,J$. They
exclude at least $|I|+|J|-1$ of the $m$ positive edge labels.
Thus there are at most $m$ positive labels, also clear if no
positive $A$ occurs.

For the negative labels suppose first that a strictly upper
$A_{ij}$ occurs. No pivot can occur with it. In fact the vector
of $\pi A_{ij}$ is all ones except for zeros at $u_i,v_j$.
Every independent set of size $m$ is an initial block of odd
vertices followed by a final block of even vertices, with
$u_0,\ldots,u_{k-1}$ and $v_{k+1},\ldots,v_m$ for some $k$.
To avoid both zeros would require $j\le k\le i$, impossible.
So the first cost $m$ would exceed the independent maximum.

For these strictly upper entries we have $\max I<\min J$ by
the same exchange of column indices. Each $i\in I$ and $j\in J$
forbids $d_i$ and $d_j$ respectively, since

$$ A_{ij} d_i=A_{i-1,j}s_i\quad(i>0),\qquad A_{ij}d_j=A_{i,j+1}s_{j+1}\quad(j < m). $$

At $i=0$ the projected vector of $A_{0j}d_0$ is just $-v_j$
and $A_{mj}$ gives it at smaller first cost. At $j=m$ use
$A_{i0}$ instead. The rank bound on the $A$ labels now gives
at most $|I|+|J|-1+n-|I|-|J|=m$ negative labels.

If no negative $A$ occurs, using all $n$ even edges would give
the all-ones vector at cost $n$ instead of $m$. Even $m$ such
edges cannot occur together with the pivot. For the omitted
index $i$,

$$ \prod_{j\ne i} d_j=\pi A_{ii} $$

is a replacement by both signs. This proves the bound of $m$
in the last case. Since a full-dimensional cone has $2m$
independent columns the two bounds are equalities. ∎

**The rank count in Lean.** For a fixed sign, add the coordinates in
each pair of the corresponding matching. If its edge occurs, both
coordinates agree because the incident squares are excluded. If the
edge is absent, at most one coordinate can occur, by the order of the
row and column sets. Thus the sums determine both coordinates. The
[odd matching](../../StanleyConj/Hook21BddMatching.lean) gives $m$ sums
for positive labels. When an upper square occurs in row $i$, its
column coordinate at index $i$ is zero on every negative label. For
the even matching one can therefore [omit that pair](../../StanleyConj/Hook21BddBalance.lean)
and recover its row by equality of the two side totals. This gives
$m$ sums for the negative labels as well.

The [pivot exclusion](../../StanleyConj/Hook21BddPivotExchange.lean)
also has a direct proof. In the projection of $\pi A_{ij}$ with
$i < j$, replace $s_{i+1},\ldots,s_j$ in the odd matching by
$d_{i+1},\ldots,d_{j-1}$. This leaves the two missing demands at
$u_i,v_j$ and costs one fewer edge.

## 6. The positive expansion

Fix a vector off all the hyperplanes spanned by facets of the
full-dimensional cones. Assign each lattice point to the cone
whose interior contains it after a sufficiently small displacement
in this direction. In a cone with basis labels $F$, write the
displacement vector in that basis. For each positive displacement
coefficient use the interval $[0,1)$, and for each negative one
use $(0,1]$. Let $\Pi_{F}$ consist of the integer points in the
parallelepiped with these intervals in that basis.

Each lattice point assigned to the cone has a unique expression

$$ r=r_0+\sum_{z\in F} k_z v(z),\qquad r_0\in\Pi_{F},\qquad k_z\in ℕ. $$

Indeed the original coordinates must be nonnegative, and must
be strictly positive at every negative displacement coefficient.
Subtracting integer parts with the stated endpoint convention
gives the formula. This works at any lattice index.

For $r_0=\sum_{z\in F}\lambda_z v(z)$ in this parallelepiped,
its lift $𝐱^{r_0} b^{T(r_0)}\tau^{E(r_0)}$ has integral
exponents and equals $\prod_{z\in F}z^{\lambda_z}$ at the level
of exponent vectors, by optimality. The two costs are linear
on the cone. Thus (4) sums on this piece by multiplication by
$\prod_{z\in F}(1-z)^{-1}$. In the convergence range of Section
3 all labels have modulus less than 1 if $|b|$ is sufficiently
small. This also proves equality as rational functions.

The number of positive labels in $ℒ$ is $c_++m$.
Consequently exactly $c_+$ positive labels are outside $F$ by
the balance lemma. In (3) their factors contribute the common
sign $(-1)^{c_+}$. Each negative label outside $F$ uses its
prefactor $h_z$ to give $h_z-1$. Let $F_+$ and $F_-$ be the
positive and negative labels of $F$, respectively. We obtain

$$ P_n^+=\sum_{F}\sum_{r_0\in\Pi_{F}} M(F,r_0)\prod_{z\notin F}(h_z-1),\qquad M(F,r_0):=\prod_{z\in F_+}h_z^{\lambda_z}\prod_{z\in F_-}h_z^{1-\lambda_z}. \qquad\text{(10)} $$

Every exponent in the indicated sum of hook exponent vectors
is nonnegative. It is integral in $q,t,l_i,w_i$ because the same
monomial is the integral lift of $r_0$ times the negative-label
hook monomials in $F$, and the change of variables to the nodes
uses only Laurent monomials with integral exponents. In particular
the formula uses ordinary monomials even without a lattice basis
assumption.

Each term has $|ℒ|-2m=n^2+1$ reversed lattice hooks.
After the physical substitution and multiplication by the exterior
and observer factors of Section 2, it has $2N$ binomials of the
form $q^a t^b-1$ with $a,b\ge0$, and a monomial with nonnegative
exponents. This gives shifted positivity. For the normalized
statement each such binomial at $q=1+\alpha\gamma,t=1+\gamma$
is divisible by $\gamma$ with nonnegative quotient. This proves
the theorem. ∎

In [`PMacF_eq_pathSeries`](../../StanleyConj/Hook21BddLabels.lean),
all hooks use the ordinary signs. Replacing the missing corner
by the pivot in the index set gives

$$ P^{\mathrm{Mac}}=(-1)^m\left(\prod_{z\in ℒ}(1-h_z)\right)H. $$

The sign cancels the $m$ negative labels in each basis upon
clearing its geometric denominators. This is the convention
in [`cone_term`](../../StanleyConj/Hook21BddFan.lean).

**Half-open summation in Lean.** Fix a rational displacement $b$
outside all proper spans. Some support occurs for arbitrarily large
rational $s$ in the minimizer of $s\cdot r+b$. Two such values determine
the coefficients of $r$ and $b$ on it. For each coordinate the
coefficient of $r$ is nonnegative, and when it is zero the coefficient
of $b$ is positive. Conversely these conditions give that support for
all sufficiently large $s$, proving uniqueness. The [ray differences](../../StanleyConj/Hook21BddCut.lean)
then impose the upper endpoints of the intervals. After all differences
[only finitely many integral points remain](../../StanleyConj/Hook21BddPieces.lean),
because every coordinate is bounded by the sum of its absolute values
on the generators.

The construction proves the sign for the explicit Macdonald
window factor. It does not show that these cones give an initial
ideal of the geometric slice. It also does not assume a sign
for an arbitrary tangent cone. For the Jack limit the monomial
multipliers in (10) all become 1, and each binomial divided by
$\gamma$ gives a linear hook in the limit. This explains the
extra information needed to pass from the Jack sign to BDD.
