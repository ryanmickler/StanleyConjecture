# Flow polytopes and positivity for the Macdonald pairing

**13 December 2026.** Two classical objects occur inside
[the signed lattice sum](guide.md). At fixed total margins, a
direct edge can be replaced by a path through one chosen vertex.
This gives the **generalized chessboard complexes** that compute
syzygies of Segre modules. [Section 7](#7-fixing-total-margins-gives-segre-syzygies)
gives the exact signed
formula with the Macdonald boundary weights for any number of
vertices. At fixed through margins, flipping a direct edge
changes the totals. The feasible flips form a cubical complex.
[Section 5](#5-a-cubical-resolution-for-the-direct-masks) resolves
its monomial ideal and counts all its Betti
numbers by subgraphs.

~~~text
                       Integral forward flows
                     /            |            \
             forget routes    fix totals     fix through flow
                   /              |                \
          margin zonotope    chessboards        direct masks
             forests           and flows         orientations
                |                 |                 |
         real-rooted h*     Segre syzygies     cubical resolution
                                                of a mask ideal
~~~

There is also a regular unimodular triangulation of the **whole**
projected polytope (§3). The proofs here are written arguments and
exact tests. The cited results apply to the objects specified in each
section. We make no claim of priority for the deductions. The
resolution in §5 is over a ring with two variables per slot. The
[resolution for the hook family](hook-resolution.md) is over the
ambient ring of the tangent cone. Relating the two constructions is
an open problem.

For a quick test of a proposed positivity argument, see the
[Hessian obstruction](#a-four-by-four-obstruction), the
[sign change](#6-why-a-positive-count-at-fixed-through-margins-is-insufficient)
and the [next steps for capacity two](#9-what-to-try-next).

**Further result.** The [capacity-two construction](chessboard-resolution.md)
uses relative chessboard complexes to resolve the tangent-cone ring.
In the three-column case with a vertical strip and all heights at
least two, the scheme equations eliminate 223 candidate pairs in
degree three. This is a calculation of the lifted differential.

## 1. Which positivity would prove the conjecture?

Let $T=(\mu,\nu;\lambda)$ with $k:=|\mu| > 0$,
$N:=|\lambda|=k+|\nu|$ and $\nu\subseteq\lambda$. Use the integral
Macdonald forms. The [guide, §1](guide.md#1-what-each-side-computes)
defines the reversed-hook factor B, column interaction A and endpoint
correction $C_{h,s}$ by reference to the ambient calculation. We use

~~~math
\begin{aligned}
 G_T(q,t)&:=\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}
            =(B/A)\,C_{h,s}\,\mathcal N_s(T),\\
 \mathcal N_s(T)&=\sum_{F\in\mathcal P_{n,R,s}\cap\mathbb Z^{\mathcal E}}
             W_\mu(F)\,Z^{r(F)}X^{c(F)}.
\end{aligned}
~~~

Ben Dali and D'Adderio,
[*Macdonald characters from a new formula for Macdonald polynomials*,
v2, (35)–(36) and Conjecture 3, pp. 18–19](https://arxiv.org/pdf/2404.03904v2#page=19),
ask for nonnegative integral coefficients in the two-parameter
pairing. In the notation of `e49cc7d:notes/bdd_split_cm.md`, §1,
this asks for

~~~math
 \gamma^{-2N}G_T(1+\alpha\gamma,1+\gamma)
                  \in\mathbb N[\alpha,\gamma].
~~~

The coefficient of $a^i b^j$ in $G_T(1+a,1+b)$ goes to that of
$\alpha^i\gamma^{i+j-2N}$. The orders below $2N$ vanish. The term
of order zero in $\gamma$ gives the Jack pairing. This is the
degeneration relevant to Stanley 8.3. Dilation of a polytope uses
a separate variable.

For nonempty inputs and **positive ordinary Littlewood–Richardson
coefficient**, the [ambient theorem](../../macdonald_flow_tangent_cone.md)
also gives the geometric interpretation

~~~math
 \mathcal N_s(T)=q^{a(\mu)}t^{k(k+1)/2}
                      K_{\mathcal V_s}(\mathrm{TC}_T).
~~~

Here $a(\mu)$ is the total arm length, $\mathrm{TC}_T$ is the
scheme-theoretic union tangent cone and $\mathcal V_s$ is the
adjusted ambient representation. This uses Claim K. The two cited
Haiman inputs to `UnionCorr.unionMacAll` are recorded in the
[progress note](progress.md). The counting arguments below are
independent of that comparison.

### The three sets of data

Let n count the growing columns, $R:=k-\mu'_1$, $s:=\mu'_2$ and
$m:=n^2s$. We use the forward edge set $\mathcal E$ in
[the guide, §2](guide.md#2-where-the-polytope-comes-from). Take
$R,s > 0$ unless stated otherwise. For a single-column first input
both vanish and the polytope is one point.

* A **through flow** runs from sources $X_j$ through one or more of
  the R ordered vertices to sinks $Z_i$. It conserves flow there.
  The universal graph has two parallel arrows between each earlier
  and later vertex. Each elementary word specifies which arrows
  are allowed. Write $(\rho,\sigma)$ for sink and source totals.
* A **mask** P is a subset of the m direct slots $e=(i,j,p)$ with
  $0\le p < s$. At an integer point these slots have values zero
  or one. Write $(r,c)$ for the totals after adding P. Put
  $u:=t^{-1}$, $z:=t/q$ and $w_e:=u^p Z_i X_j$. The mask contributes
  the product of $-w_e$ over its occupied slots.
* A **return table** has entries in $[0,s]$ with row sums r and
  column sums c. It closes the circulation from the sinks to the
  sources. We require existence and count each forward point once.
  For integral margins the incidence matrix gives an integral
  witness whenever a real one exists.

For the real polytope let each direct slot range over $[0,1]$.
This is the projection in [the construction](../../../StanleyConj/MacdonaldFlowPolytope.lean).
See also [the cut criterion](../../../StanleyConj/MacdonaldFlowCuts.lean)
and `99aefe1:notes/bdd_flow_examples.md`, §1, for the inequalities
and the earlier integer decomposition argument.

## 2. Forgetting the routes gives a graphical zonotope

**Deduction.** Give the source coordinates negative signs. The
image of the whole polytope under $F\mapsto(r,-c)$ is

~~~math
 M_{n,s}:=\sum_{i,j}[0,s]\,(e_i-e_{n+j})=s\,Z(K_{n,n}).
~~~

The return table proves one inclusion. Conversely put each table
entry into the s direct slots of that pair and set the through flow
to zero. Integral entries split integrally. Thus the same description
holds on lattice points.

Delete one redundant row of the signed incidence matrix. An edge
set is independent precisely when it is a forest. Each forest has
lattice multiplicity one by elimination at leaves. D'Adderio and
Moci, [*Ehrhart polynomial and multiplicity Tutte polynomial*, v2,
Theorem 3.2, proof II, (2), p. 4](https://arxiv.org/pdf/1102.0135v2#page=4),
therefore give the exact count at integer dilation d,

~~~math
 \#(d M_{n,s}\cap\mathbb Z^{2n})
 =\sum_{H\text{ a forest of }K_{n,n}}(sd)^{|H|}.
~~~

| n | Numbers of forests in increasing edge count | Margins for s = 1 |
|---|---|---:|
| 2 | 1, 4, 6, 4 | 15 |
| 3 | 1, 9, 36, 84, 117, 81 | 328 |
| 4 | 1, 16, 120, 560, 1784, 3936, 5632, 4096 | 16,145 |

At three corners, 26,732 forward points project to 328 margins.
Using the 512 binary tables as a summation index for margins would
overcount them.

Two results apply immediately to this image.

* Beck, Jochemko and McCullough,
  [*h⁎-polynomials of zonotopes*, v3, Theorem 1.2, p. 2](https://arxiv.org/pdf/1609.08596v3#page=2),
  give a real-rooted Ehrhart numerator for any lattice zonotope,
  using ordinary lattice count as the valuation here. This gives
  log-concavity and unimodality of the margin numerator.
* Crowley and Partida,
  [*Graded Ehrhart Theory of Unimodular Zonotopes*, v1,
  Proposition 1.1 and Theorems 1.4–1.5, pp. 2–3](https://arxiv.org/pdf/2603.07873v1#page=2),
  give a Tutte evaluation of the orbit-harmonic count and a
  Cohen–Macaulay algebra for this graded theory. Use s parallel
  copies of each edge. One can compare this grading with a
  filtration on margin functions. Identifying it with either
  Macdonald parameter would require another theorem.

## 3. A regular unimodular triangulation after projection

There are two triangulation problems. With fixed through margins,
the graph is acyclic with prescribed netflows. For fixed **total**
margins one can replace each capacity-one arc by a unit source as
in §4 and prescribe the new balances. Berggren,
[*Framing Triangulations for Arbitrary Integer Flow Polytopes*,
v2, Theorem A, p. 3 and Theorem 4.8, p. 22](https://arxiv.org/pdf/2605.24328v2#page=22),
gives a unimodular triangulation from a framed augmentation in
this setting. The correspondence with the original fixed-margin
slice is an affine lattice isomorphism.

For variable margins the return edges create directed cycles and
the projection identifies distinct witnesses. Gijswijt and Regts,
[*Polyhedra with the Integer Carathéodory Property*, v1, Theorems
5–6, pp. 5–6](https://arxiv.org/pdf/1004.4552v1#page=5),
already imply the integer Carathéodory property for this
projection of a totally unimodular system with integral right side.
The next construction makes one compatible choice of simplices.

**Proposition.** The entire projected forward polytope
$\mathcal P_{n,R,s}$ admits a regular unimodular triangulation in
the lattice of its affine span. This also works after deleting
forbidden arrows of a word.

**Proof.** Write Q for the polytope with the returns included and
$\pi(F,H):=F$ for the projection. The through graph is acyclic,
so total return capacity bounds all coordinates of Q. Its incidence
equations and integral bounds give integral vertices.

1. **Select one return per point.** Give the return entries costs
   whose alternating sum is nonzero on every simple bipartite cycle.
   Minimize their total cost at fixed F. In any optimum the entries
   strictly between zero and s form a forest. Otherwise one can
   perturb alternately around a cycle and reduce cost. Two optima
   would have an optimal midpoint. Their difference would be a
   nonzero circulation supported on its forest, which is impossible.
2. **Check the lattice.** The minimum value $g(F)$ is convex and
   piecewise affine. The lower faces of the image of Q under
   $(F,H)\mapsto(F,\mathrm{cost}(H))$ give its regular subdivision.
   The optimal lift is affine on each cell by uniqueness and
   convexity. At a relative interior point of a lifted face, every
   return at a bound stays there throughout that face. Solve for
   the remaining entries on the forest by successive leaf balances.
   This expresses them as integral affine functions of F. Projection
   is thus a lattice isomorphism on each lifted cell. In particular
   no multiplicity of witness tables enters the subdivision.
3. **Cut into boxes.** On the lifted faces cut every coordinate,
   including returns, at every integer. Each piece is a face of
   a circulation polytope with integral lower and upper bounds,
   hence integral. It is an affine section of a translated unit
   cube. These cuts are coherent downstairs. Let $\phi$ be the sum
   over coordinates of the linear interpolant of the square function
   at integers. On a cell of g, its value on the optimal lift is
   convex with linearity cells given by the cuts. Assign to all
   lattice points the heights $g+\epsilon\phi$ evaluated on the
   lift. For small positive $\epsilon$ this refines the first
   subdivision. Indeed take a supporting affine function of g
   for each maximal cell, extend the affine support of each cut
   piece and perturb the first support by the second. The strict
   inequalities outside the original cell persist on the finite
   point set. All cut vertices are in that set.
4. **Pull in one order.** Use a common ordering of all projected
   lattice points and pull the vertices with successively smaller
   height perturbations. This restricts to the same triangulations
   on common faces. Haase, Paffenholz, Piechnik and Santos,
   [*Existence of Unimodular Triangulations — Positive Results*,
   v3, §2, Theorem 2.3, pp. 16–17](https://arxiv.org/pdf/1405.1687v3#page=16),
   characterize these integral cube sections as compressed. Every
   pulling triangulation of each piece is unimodular. Step 2
   transfers this assertion to the projected lattice. ∎

This proof also describes a half-open sum. Let D be the dimension
and define the ordinary numerator by

~~~math
 \sum_{d\ge0}\#(d\mathcal P_{n,R,s}\cap\mathbb Z^{\mathcal E})\,v^d
       =\frac{h^*(v)}{(1-v)^{D+1}}.
~~~

Cone over the triangulation at height one. Displace each point
infinitesimally in one generic interior direction to decide which
maximal cone owns it. In the basis of rays of a cone, require a
strictly positive coordinate where the direction has a negative
coordinate. The other coordinates may vanish. Unimodularity makes
these coordinates integral at lattice points. If $o(\Delta)$ counts
the strict coordinates, then

$$ h^*(v)=\sum_{\Delta\text{ maximal}}v^{o(\Delta)}. $$

For $(n,R,s)=(2,1,1)$ the four direct and four boundary coordinates
satisfy one conservation equation and admit a relative interior
point with all edge bounds slack. Thus $D=7$. Direct counts give

$$ h^*(v)=1+80v+767v^2+1600v^3+823v^4+88v^5+v^6. $$

There are 3,360 maximal simplices by normalized volume. Unimodality
for the entire family needs additional work. Ferroni,
[*Unimodality shenanigans in Ehrhart theory*, v2, Theorem 1.2 and
Proposition 2.2, pp. 2, 6](https://arxiv.org/pdf/2609.10513v2#page=2),
provides counterexamples to that inference even with a regular
unimodular flag triangulation.

The fractional subdivision in Mickler, *Macdonald Littlewood-Richardson
coefficients via congruences*, `hidden_structure_2/wall_factorization_2.tex`,
blob `0c766efe5fd62ec886e7a796b6f7aebf3c27cf9e`, `thm:subdivision`,
concerns weighted routes. See `fd31fdf:notes/bdd_kernel_flows.md`,
Theorem 2, for the extension on the forward cone. The regular
triangulation here gives a disjoint count after projection. To use
it for the wall identity one must still sum the edge and block
weights on each half-open piece.

## 4. The return condition preserves some log-concavity

Use **unit weights** throughout this section. Let $x_j:=ns-c_j$
and $b:=(r,x)$. Thus $|b|=m$. Write $A_b$ for the number of
forward points with these margins, zero outside the support.
Let $U_b$ count the same points with the return condition removed
and only $c_j\le ns$ retained.

**Proposition.** The factorial normalization of U is Lorentzian.
Both U and A satisfy log-concavity along every root direction.
The factorial normalization of A need not be Lorentzian.

### The unrestricted network

Replace a direct slot from $X_j$ to $Z_i$ by a new source of
supply one. It sends the occupied amount to $Z_i$ and the
complement to $X_j$. Connect all old sources and sinks to one
new sink. All vertices other than the unit supplies and final
sink have balance zero.

~~~text
        unit source for slot (i,j,p)
              /             \
          1 − Pₑ             Pₑ
            /                 \
           Xⱼ ──▶ through ──▶ Zᵢ
            \                 /
             xⱼ             rᵢ
               \           /
                 new sink
~~~

Indeed $X_j$ receives ns minus the occupied slots in its column.
After its through supply is sent, exactly $ns-c_j$ remains.
This is a bijection on integral flows. Parallel arrows can each
be subdivided by a distinct vertex of balance zero.

Mészáros and Setiabrata,
[*Lorentzian polynomials from polytope projections*, v1,
(1.2), Theorem 5.1, p. 2 and Proposition 3.4, p. 5](https://arxiv.org/pdf/1912.01651v1#page=2),
apply to this directed acyclic graph with one sink and nonnegative
supplies elsewhere. Their projection records the last edges. In
variables y the Lorentzian polynomial is

~~~math
 \sum_{|b|=m} U_b\,\frac{y^b}{\prod_i b_i!}.
~~~

For the count without fixing b, the generalized Lidskii formulas
of Mészáros and Morales, [*Volumes and Ehrhart polynomials of flow
polytopes*, v2, Theorem 1.1, pp. 1–2](https://arxiv.org/pdf/1710.00701v2#page=1),
also apply to this augmented graph. Keeping b fixed amounts to
deleting the last sink and prescribing the corresponding balances.

By [Mészáros and Setiabrata, Corollary 5.2, p. 8](https://arxiv.org/pdf/1912.01651v1#page=8),
the resulting Kostant partition counts satisfy the inequality
below for U. For A the only change is setting some counts to zero.
If both neighbours are retained then their midpoint is also retained
by convexity of the translated zonotope in §2 and integrality of
the return table. Hence for every pair of indices i and j,

$$ A_b^2\ge A_{b+e_i-e_j} A_{b-e_i+e_j}. $$

### A four by four obstruction

Brändén and Huh, [*Lorentzian polynomials*, v8, Theorem 2.25
and the criterion following it, p. 22](https://arxiv.org/pdf/1902.03719v8#page=22),
require every derivative of order $m-2$ of a Lorentzian polynomial
to have Hessian with at most one positive eigenvalue.

For the projected 88-point example, differentiate the normalized
polynomial of A with multi-index $(0,1,0,1)$ in order
$(r_1,r_2,x_1,x_2)$. The Hessian is

~~~math
 \begin{pmatrix}
 10&10&7&4\\
 10&0&4&0\\
 7&4&2&2\\
 4&0&2&0
 \end{pmatrix}.
~~~

In fact take one intermediate vertex, $n\ge2$ and $s\ge1$.
For $s > 1$ this one-vertex network is an auxiliary test since
actual partitions have $R\ge s$. Set

~~~math
 \delta:=(0,s,0,\ldots,0\,;\,ns-s-1,ns-1,ns,\ldots,ns).
~~~

Factorial normalization makes the Hessian entries exactly
$A_{\delta+e_i+e_j}$. In the order $(r_1,x_1,r_2,x_2)$ its
indicated principal submatrix has the form

~~~math
 \begin{pmatrix} C&B\\ B^{\mathsf T}&0\end{pmatrix},
 \qquad B=2^s\begin{pmatrix}(s+1)^2+s&s+1\\s+1&1\end{pmatrix}.
~~~

For the zero block, either $c_2 < 0$ or $r_2 > s+c_2$. For B,
all four margins are attainable. Put s units at site 21 and
the remaining zero or one units as required at 11 and 22.
Each mask below the prescribed margins gives exactly one
through flow. Its 21 slots are arbitrary. An extra unit of
row 1 or column 2 permits the empty choice or one of s slots
at 11 or 22 respectively. With both extras there are also s
choices of a single slot at 12 instead. This gives B.

Its determinant is $s\cdot 4^s$. In the quadratic form with variables
v and w, replace w by $w-\tfrac{1}{2} B^{-1}Cv$ to eliminate C.
The resulting form has two positive and two negative directions.

The same test with $n=R=s=2$ gives these exact counts for the
two capacity-two words. The first row omits the forbidden arrow.

| Word | Forward points | B in row order | Determinant of B |
|---|---:|---|---:|
| $e_2$ | 93,040 | (334, 60), (60, 13) | 742 |
| $e_1^2$ | 194,878 | (584, 97), (97, 19) | 1,687 |

Thus the obstruction occurs for both graphs needed for
$(2,2,1^k)$. It concerns the indicated count polynomial.
It places no restriction on the truth of Conjecture 3.

## 5. A cubical resolution for the direct masks

Fix through margins $(\rho,\sigma)$ of equal size. Everything in
this section works for any number of intermediate vertices.
Let E be the m labelled slots viewed as edges of a bipartite
multigraph. A mask is **viable** if adding it to the through
margins admits a return table. Orient unused slots from sources
to sinks and reverse occupied slots.

**Proposition.** A mask is viable exactly when its orientation
can ship supplies $\sigma$ to demands $\rho$ with unit capacities.
A partial orientation gives a cube of viable masks, allowing
arbitrary flips on J, exactly when the fixed edges alone can
ship the demand.

**Proof.** Split an integral table into a binary vector Q on the
slots, in the same indexing as the mask vector P. In the reference
direction from sources to sinks set

$$ f:=Q-P. $$

At an unused slot f is zero or one. At an occupied slot it is zero
or minus one. Its column and row sums are $\sigma$ and $\rho$.
Conversely any such integral flow gives $Q=P+f$. Real feasibility
suffices by integrality of bounded network flows.

Keep the fixed orientations and allow $-1\le f_e\le1$ on J.
The projection of this compact convex feasible set onto J meets
every closed orthant exactly when it contains the origin. Indeed
strict separation from zero would exclude the orthant opposite
the separating functional. Zero on J means the remaining edges
alone suffice. ∎

This is a realizable lopsided set in the terminology of Lawrence,
[*Lopsided sets and orthant-intersection by convex sets*,
Pacific J. Math. 104 (1983), §2, Theorem 1, p. 156](https://msp.org/pjm/1983/104-1/pjm-v104-n1-p12-s.pdf#page=3).
The convex set here is the intersection of the demand equations
with the signed unit box. Closed orthants matter because a slot
with zero flow can point either way.

### A small example

Take one level, two rows and two columns. Ship one unit from
source 2 to sink 1. The three edges of the detour point in
the required directions just when 22 and 11 are unused and 21
is occupied.

~~~text
            direct                 detour

         X₂ ──────▶ Z₁         X₂ ──────▶ Z₂
                                            │
                                            ▼
                               Z₁ ◀────── X₁

      viable masks                   counts

      12 unused             full 3-cube on 11, 21, 22
      12 occupied           one vertex, P = {12,21}
                            attached by a single 12 edge
~~~

The feasible complex is a cube with a pendant edge. Its face
numbers are 9, 13, 6, 1.

### Acyclicity in every multidegree

Take all cubes whose vertices are viable. Any intersection with
a coordinate subcube is empty or contractible. To prove this,
fix the prescribed orientations and induct on the remaining
slots. With none left this is immediate. For a free edge e take
the two end complexes. If either is empty, use the other. If
both are nonempty, take one feasible flow from each end. Their
other orientations may differ. Interpolate inside the signed
box on all remaining free slots to get a flow zero on e. Choose
the orientations of the other slots according to its signs.

Thus the complex with e deleted is nonempty. It is exactly the
common subcomplex of the two ends after identifying their other
coordinates, by the proposition. The full complex consists of
the two ends and a prism over that subcomplex. The ends and the
common subcomplex are contractible by induction. Gluing the
prism to the two ends along its bases gives a contractible
complex, since all inclusions are subcomplex inclusions.

### The ideal and the Betti numbers

Use independent variables $x_e,y_e$ over a field, unrelated to
the complement coordinates in §4. Define the ideal

~~~math
 I_{\rho,\sigma}:=\left(
      \prod_{e\notin P}x_e\prod_{e\in P}y_e
                 \ \middle|\ P\text{ viable}\right).
~~~

**Proposition.** Label each vertex by its generator and every
cube by the least common multiple of its vertex labels. The
cubical complex gives a minimal linear cellular resolution of
the ideal as a module. Its total Betti numbers satisfy

~~~math
 \boxed{\displaystyle
 \sum_i\beta_i(I_{\rho,\sigma})\,v^i
   =\sum_{\substack{H\subseteq E\\
             H\text{ can ship the demand}}}
                   (1+v)^{m-|H|}.}
~~~

On the right H is undirected, with unit capacity per labelled
edge. The empty feasible family gives the zero ideal and zero sum.

**Proof.** For a monomial bound, divisibility of vertex labels
specifies a subcube, or excludes every vertex. The preceding
argument verifies Bayer and Sturmfels,
[*Cellular Resolutions of Monomial Modules*, v1, Proposition 1.1,
p. 2](https://arxiv.org/pdf/alg-geom/9711023v1#page=2).
Each free edge contributes both of its variables to the cube
label. Passing to a facet loses one variable. This proves
minimality and degree $m+i$ in homological degree i. The
zero-demand case is the full cube of Yang,
[*A Homological Theory of Functions*, v3, Theorem 2.46,
p. 20](https://arxiv.org/pdf/1701.02302v3#page=20).

For a specified free set J count viable orientations on the
remaining edges. For simple graphs the equality with the
corresponding subgraph count follows from the stronger
cost-preserving bijection of Elmaleh and Feldheim,
[*Min-cost-flow preserving bijection between subgraphs and
orientations*, v1, Theorem 1, p. 1](https://arxiv.org/pdf/2112.09250v1#page=1).
Here is a count proof allowing parallel slots. Hold all other
edge constraints fixed, each directed, undirected or deleted.
For a single edge let the two events be feasibility in each
direction. Their union is feasibility with the edge undirected.
Their intersection is feasibility with that edge deleted, by
interpolating to flow zero. Hence

~~~math
 \mathbf{1}_{\to}+\mathbf{1}_{\leftarrow}
      =\mathbf{1}_{\text{undirected}}+\mathbf{1}_{\text{deleted}}.
~~~

Iterate over the edges outside J. Each feasible undirected H
contributes once for each J disjoint from H. Summing over J
gives the displayed polynomial. ∎

In the example, H either contains 12 or contains all three detour
edges and omits 12. The formula gives $(2+v)^3+(1+v)$, as above.

### Where the signed mask sum occurs

At fixed through flow the direct factor is

~~~math
 D_{\rho,\sigma}(w):=\sum_{P\text{ viable}}(-1)^{|P|}\prod_{e\in P}w_e
   =[d^m]\,K_{I_{\rho,\sigma}}(x_e=d,\ y_e=-d\,w_e).
~~~

Here K is the numerator for the **ideal**. The equality follows
because only the generators have total degree m. Positive
homological degrees start at $m+1$. This extracts one degree of a
different K-polynomial from the tangent-cone numerator in §1.

In the polynomial D at a wall $w_e=1$, every pair differing
only at e cancels. For
each orientation of the other slots, test whether deleting e
leaves a feasible shipment. If so, both choices occur. Otherwise
at most one occurs, and only those orientations requiring e
contribute. This implements a single wall by a deletion test.
Multiple simultaneous walls require summing the remaining signs.
This substitution is in D alone. If another factor has a pole,
first clear or cancel it in the full expression before evaluating.

## 6. Why a positive count at fixed through margins is insufficient

Take $T=((2,1),(1);(2,1,1))$. Its two added cells are a vertical
strip. In order from left to right the physical site weights are

~~~math
 (Z_i X_j)=\begin{pmatrix}qt&t^{-1}\\q^2t^2&q\end{pmatrix}.
~~~

These follow from $Z_i=q^{1+i}u^{1+\nu'_{i+1}}$ and
$X_j=q^{-j}u^{-\lambda'_{j+1}}$ using **zero-based physical**
columns. The displayed matrix uses **one-based site** labels
as in §5. With $\rho=(1,0)$ and $\sigma=(0,1)$, the three-cube
and its extra vertex give

$$ D_{\rho,\sigma}=(1-qt)(1-q)(1-q^2t^2)+q^2t. $$

There is only one through routing. By [the hook calculation](hook-resolution.md),
§5, (7), with two positive through coordinates, this entire
group contributes to the cleared numerator

~~~math
 (q-1)(t-1)(qt^2-1)(q/t)(1-t/q)\,t^{-1}D_{\rho,\sigma}.
~~~

On $q=1+2a$, $t=1+a$ the prefactor is positive for $a > 0$.
At $a=1/100$ the group is positive. At $a=1$ the mask sum is
−332 and the group is −1,826. Thus even a fixed overall sign
cannot make this grouping positive along the ray. Any proof
via these groups must allow cancellations between through
margins or use a different expansion. This test precedes the
endpoint factors in §1.

Bajo et al., [*Weighted Ehrhart theory: Extending Stanley’s
nonnegativity theorem*, v2, Theorem 2.6, p. 4](https://arxiv.org/pdf/2303.09614v2#page=4),
give coefficientwise nonnegativity of the weighted Ehrhart
numerator for homogeneous nonnegative sums of products of linear
forms nonnegative on the homogenized cone. Products of edge
coordinates and homogenized capacity slacks provide examples
here. This is useful for positive moments of the flow distribution.
The signed mask and block factors fail those hypotheses, and the
series variable there counts dilations.

## 7. Fixing total margins gives Segre syzygies

There is another way to group the sum. It includes the signs,
the boundary weights and the change of block weight when a vertex
is unused. It works for **every elementary word with at least one
intermediate vertex and one direct level**.

~~~text
    Hold fixed                     Let vary together

    total margins                       Xⱼ
    internal arrows                   /    \
    other vertices'             level 0     v
      boundary arrows                 \    /
    direct levels p > 0                  Zᵢ
~~~

Choose a vertex v. Use one fixed, feasible set of total margins,
so the existence of a return witness is settled for the entire
group. Subtract from the sink and source totals the contributions
of all frozen edges. Write the remaining nonnegative capacities
as a and b, respectively. Write I and O for the fixed internal
inflow and outflow at v. We must have

$$ |b|+I=|a|+O. $$

Check conservation at the other vertices as well. Discard any
frozen data failing these conditions.

### The simplicial complex

**Deduction.** The remaining choices are precisely the faces of
the generalized chessboard complex $\Delta_{a,b}$. Its faces are
subsets P of the level-zero sites having at most $a_i$ rooks in
row i and $b_j$ rooks in column j. Indeed the two remaining sets
of boundary amounts are forced to be

~~~math
 a_i-\deg_i(P),\qquad b_j-\deg_j(P).
~~~

They are nonnegative exactly on those faces. The balance equation
above gives conservation for every P since each rook subtracts
one from both totals. Removing a rook increases the two
corresponding boundary amounts by one, replacing a direct
edge by the path through v. In particular this operation preserves
the total monomial $Z^r X^c$.

Put $E(a,b):=\sum_{P\in\Delta_{a,b}}(-1)^{|P|}$, including the
empty face. Set E to zero if any argument is negative. This is
minus the reduced Euler characteristic. For nonnegative arguments
it has a classical algebraic interpretation. Let S be the
polynomial ring on the sites, over a field K. Let $M_\ell$ be
the Segre module spanned by monomials in two alphabets of total
degree difference $\ell:=|a|-|b|$. A site acts by the product of
its row and column variables. Reiner and Roberts,
[*Minimal Resolutions and the Homology of Matching and Chessboard
Complexes*, J. Algebraic Combin. 11 (2000), Propositions 3.1–3.2,
author PDF pp. 12–14](https://www-users.cse.umn.edu/~rober005/chessmatch.pdf#page=12),
identify the multigraded Koszul homology,

~~~math
 \mathrm{Tor}^S_i(M_\ell,K)_{a,b}
     \simeq\widetilde H_{i-1}(\Delta_{a,b};K),
 \qquad
 E(a,b)=\sum_i(-1)^i\dim_K\mathrm{Tor}^S_i(M_\ell,K)_{a,b}.
~~~

In the Koszul complex the exterior generators are exactly the
rooks. The differential replaces one rook by the corresponding
two boundary units with the usual face sign. When I and O are
equal we have $\ell=0$, and the module is the coordinate ring of
the rank-at-most-one matrix variety. Internal flux explains why
the **shifted** Segre modules occur in higher rank.

For three rows and three columns with all bounds one, the numbers
of placements with zero, one, two and three rooks are 1, 9, 18
and 6. Thus 34 lattice points in this margin give E equal to 4.
Each two-rook placement extends uniquely to a three-rook
placement, so the triangle boundaries are independent. Any two
sites in a common row or column have a site disjoint from both.
The complex is connected. Only reduced homology in degree one
contributes, of rank four.

Limonchenko and Yu,
[*Homotopy types and torsion in homology of generalized chessboard
complexes*, v1, p. 1 and Theorems 1.1–1.3, p. 2](https://arxiv.org/pdf/2610.37827v1#page=2),
give torsion-free integral homology for at most three positive
row capacities. Remove zero rows and columns before applying
their result. Their examples in higher ranks exhibit torsion.
This makes at most three growing columns a useful starting range
for a chain calculation. Torsion-freeness alone gives no sign
for an alternating sum.

### Restoring the boundary and block weights

For the edge convention in `fd31fdf:notes/bdd_kernel_flows.md`,
§1, Theorem 1, each positive boundary amount has weight $1-z$.
Write $h(P)$ for the number of positive residual boundary amounts
at v. Call v active if its throughput is positive. Let $L_1,L_0$ be
the values of the block factor (1) with v active or inactive,
keeping the other vertices fixed. All other
factors, including the higher direct levels, are constant in this
group. Let $T(a,b)$ count binary tables with exact margins a and b,
zero when the totals differ.

**Proposition.** After removing these constant factors, the
contribution of the group is

~~~math
 \begin{aligned}
  &L_1\sum_{D\subseteq [2n]}(-z)^{|D|}
       E(a-\mathbf{1}_{D_r},b-\mathbf{1}_{D_c})\\
  &\quad +(L_0-L_1)\,\mathbf{1}_{I=O=0}\,(-1)^{|a|}T(a,b).
 \end{aligned}
~~~

Here $D_r,D_c$ are the row and column parts of D. If activation
is impossible one can use any auxiliary value for $L_1$ since
its coefficient cancels.

**Proof.** Temporarily give every face the active factor. Expand
$(1-z)^{h(P)}$ by marking a subset D of the positive boundary
amounts. A marked endpoint requires its rook count to be at most
its capacity minus one. For fixed D summing over all placements
gives exactly the displayed E. A vertex is inactive precisely
when both internal amounts vanish and the placement saturates
every row and column. Those placements have boundary factor one
and exactly $|a|$ rooks. Restoring their block factor gives the
second line. ∎

For $R=s=1$ the frozen data consist only of the margins. For
$R=s=2$ use either vertex and freeze the upper mask, the internal
arrows and the boundary of the other vertex. In both cases the
identity applies before the physical substitution. It is a sum of
multigraded Euler characteristics with explicit shifts. It does
not assert exactness of a complex over the tangent-cone ring.

The two complexes in §§5 and 7 index different operations.

| | Cubes in §5 | Chessboards in §7 |
|---|---|---|
| Fixed data | Through margins | Total margins and frozen edges |
| Move | Flip a direct slot | Replace a rook by a path |
| Effect on totals | Changes both endpoints | Preserves both endpoints |
| Algebra | Minimal resolution of the mask ideal | Koszul strand of a Segre module |
| Signed factor | Degree m in the ideal numerator | Alternating homology with boundary corrections |

## 8. Other relevant positivity results and limits

### Macdonald processes and diagonal harmonics

Koshida, [*Free field approach to the Macdonald process*, v3,
Theorem 5.3, pp. 16–17](https://arxiv.org/pdf/1905.07087v3#page=17),
gives a multiple integral for correlations of stable elementary
observables. The specialization in
`18994f9:notes/bdd_flow_precedents.md`, §3, uses parameters
$(u,1/z)$, endpoint alphabets X and $zZ$, empty intermediate
alphabets and the inversion $w_a=z/y_a$. Passing to finite
observables, choosing the first input and clearing the kernel
supply additional steps. Positivity of a probability measure
would concern values at admissible specializations.

The closest match of individual flow weights is Liu, Mészáros and
Morales, [*Flow Polytopes and the Space of Diagonal Harmonics*,
v1, §2.1, (2.1) and the next display, p. 5](https://arxiv.org/pdf/1610.08370v1#page=5).
Put $\Omega(v):=(1-zv)/(1-v)$. For a positive amount b across
two blocks, sum over the splits between the two parallel arrows.
The result is exactly their positive-flow edge factor at $(u,z)$
with the common normalization accounted for,

~~~math
 [v^b]\frac{\Omega(uv)}{\Omega(v)}
      =-(1-z)(1-u)\frac{u^b-z^b}{u-z}.
~~~

For edges within one block the weight is $-(1-z)z^{b-1}$.
Boundary edges, masks and the block factors are also different.
[Their Theorems 1.2 and 3.8, pp. 2, 9](https://arxiv.org/pdf/1610.08370v1#page=9)
connect a complete graph with unit supplies to diagonal harmonics
and give a Tutte evaluation at the second parameter one for
threshold graphs in their prescribed setup. [Example 6.2,
p. 19](https://arxiv.org/pdf/1610.08370v1#page=19)
has a negative coefficient even for a threshold graph with
netflow $(-9,3,3,3)$. Changing the supplies is significant.

Danilov, Karzanov and Koshevoy,
[*Coherent fans in the space of flows in framed graphs*, FPSAC
2012, §§2–4, Theorem 1, pp. 482–484](https://dmtcs.episciences.org/articles/3056/download#page=3),
give unique coherent route decompositions, integral for integral
flows. Their edge framings induce a class of orders on incoming
prefixes. The comparison with the more general orders and the
separate averaging step is in `18994f9:notes/bdd_flow_precedents.md`,
§4. For the two-shift problem, `fd31fdf:notes/bdd_kernel_flows.md`,
Theorem 3, (8)–(10), already gives a positive triangle path
calculation in $u,z,1-z$ for the normalized words. The specialization
and endpoint factors in §1 still matter.

Zinn-Justin, [*Honeycombs for Hall polynomials*, v2, Theorem 1,
p. 3](https://arxiv.org/pdf/1909.10720v2#page=3), computes the
structure constants in a finite Hall–Littlewood setting by
summing local weights over honeycombs with fixed boundaries.
A useful comparison would specialize the pairing first, remove
the norm and integral-form factors and compare the resulting
coefficients. The physical nodes can have negative powers of q,
so setting q to zero in individual routes is unjustified.

### Positivity from the geometry

* Magyar, [*Affine Schubert Varieties and Circular Complexes*,
  v1, pp. 14, 17, unnumbered theorem attributed there to
  Mehta–Trivedi](https://arxiv.org/pdf/math/0210151v1#page=17),
  describes the affine Schubert model and reports normality,
  Cohen–Macaulayness and rational singularities for the indicated
  circular complex and its orbit closures. Check the ranks and
  orbit closure before using it. The full union cone can include
  nilpotents, as in [the strip calculation](../../geometric_symmetries/hook_matrix_cone.md).
* Kinser, Knutson and Rajchgot,
  [*Three combinatorial formulas for type A quiver polynomials
  and K-polynomials*, v3, Theorem 4.27, PDF p. 23](https://arxiv.org/pdf/1503.05880v3#page=23),
  degenerate a bipartite type A quiver locus to a reduced union of
  products of matrix Schubert varieties. This suggests looking for
  a type A presentation of a filtered piece. The pair of opposite
  arrows of a circular complex lies outside that hypothesis.
* Anderson, Griffeth and Miller,
  [*Positivity and Kleiman transversality in equivariant K-theory
  of homogeneous spaces*, v4, Theorem 4.1, p. 12](https://arxiv.org/pdf/0808.2785v4#page=12),
  control signs of Schubert expansion coefficients on a homogeneous
  space for invariant varieties with rational singularities, with
  their positive basis and boundary divisor hypotheses. To transfer
  the sign we would need a suitable presentation and control of
  the two plane characters under restriction.
* Castillo, Cid-Ruiz, Mohammadi and Montaño,
  [*K-polynomials of multiplicity-free varieties*, v3, Theorem A
  (7.9), p. 1](https://arxiv.org/pdf/2212.13091v3#page=1),
  show that the support of the twisted K-polynomial of a
  multiplicity-free multiprojective variety is a generalized
  polymatroid. Test the multiplicity-free assumption on a specific
  projectivized piece before using those inequalities. Schur
  support of T alone does not give this hypothesis.

## 9. What to try next

1. **Capacity two, at most three growing columns.** Use the marked
   boards of §7 for both words. A mark lowers one bound by one,
   hence gives an inclusion of face complexes on forgetting it.
   Compute the induced maps on reduced homology, including the
   exact-table correction. Compare the two words after the
   first-input coefficients are restored. A cancellation between
   these strands would address the sign change in §6.
2. **Walls.** Apply the deletion test of §5 at one wall, then
   track the indispensable orientations in the chessboard
   calculation. A flip changes total margins, so one must compare
   adjacent margin groups. A degree-preserving face differential
   by itself cannot perform the flip.
3. **Geometry.** Compare the resulting graded modules and maps
   with the two extensions in [the hook resolution](hook-resolution.md).
   The local written argument `f15562b:notes/bdd_circular_positroids.md`,
   Theorem 1, treats positivity for all hook inputs. The first new
   family here is $(2,2,1^k)$. For a proposed split degeneration,
   `e49cc7d:notes/bdd_split_cm.md`, Theorem 1, requires
   Cohen–Macaulayness of the least-cost associated graded ring and
   both opposite limit dimensions equal to N. Section 6 there
   explains the obstruction from excess dimension. Equality of
   alternating characters does not verify these conditions.

## 10. Reproducible checks

Run [the exact enumeration](../../../tools/check_flow_literature.py)
from the repository root with assertions enabled.

~~~sh
python3 -B tools/check_flow_literature.py
~~~

The script enumerates simple bipartite forests through n = 4.
For each of the next three rows it compares the two descriptions
of viable masks, counts cubes separately for every set of free
slots, checks the Betti formula and Euler sum, and tests every
two-sided transfer with both neighbours present. Here each
through pair is counted once, as for a single vertex.

| n | s | Total margins | Through pairs | Viable masks summed over pairs | Cube faces | Transfers |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 15 | 19 | 88 | 267 | 6 |
| 2 | 2 | 65 | 85 | 4,624 | 55,845 | 146 |
| 3 | 1 | 328 | 571 | 26,732 | 326,619 | 864 |

It also computes the Hessian blocks in §4, the two rational
specializations in §6 and dilation counts from 0 through 8 in §3.
For §7 it compares every power of z separately for active and
inactive vertices with the marked Euler sum. It checks all the
above one-vertex cases and both two-vertex graphs of §4,
distinguishing the first vertex. For one internal arrow it checks
21,629 groups, and for two it checks 49,201. In each graph there
are 355 distinct residual capacity and internal flux pairs.
The independent route count splits each boundary total between
the two vertices and distributes the internal flux over the
allowed arrows.

These are finite checks of the identities, independent of the
general proofs. The script computes neither a resolution of
$\mathrm{TC}_T$ nor a positivity certificate for the pairing.
No new Lean theorem or admission is used in this note.
