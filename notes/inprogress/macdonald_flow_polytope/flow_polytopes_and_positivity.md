# Flow polytopes and positivity for the Macdonald pairing

**13 December 2026.** The integral Macdonald pairing
$G_T=\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}$ is an endpoint factor
times a signed sum over the lattice points of a flow polytope
([three computations, §2](three_computations.md#2-where-the-polytope-comes-from)).
This note compares that sum with results in the literature on flow
polytopes, zonotopes, Lorentzian polynomials, monomial resolutions and
chessboard complexes. It asks which of these results could give the
positivity in Conjecture 3 of Ben Dali and D'Adderio (§1).

Two ways of grouping the sum lead to classical objects. Fix the total
margins and replace a direct edge by a path through one chosen
intermediate vertex. The choices then form a **generalized chessboard
complex**, and these complexes compute syzygies of Segre modules. Section
7 gives the exact signed formula with the Macdonald boundary weights.
Alternatively fix the margins of the routes through the intermediate
vertices. Changing the value of a direct edge then changes the total
margins, and the feasible choices form a cubical complex. Section 5
resolves the monomial ideal of this complex and counts its Betti numbers
by subgraphs.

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

The results and their status are as follows. Each section says which
statements are theorems of the cited authors and which are deductions
made here. No priority is claimed for the deductions.

1. **The margins** (§2). The projection of the flow polytope to its
   margins is a dilated graphical zonotope, also on lattice points.
   Written proof. The lattice-point count then follows from a theorem of
   D'Adderio and Moci.
2. **A triangulation** (§3). The whole flow polytope has a regular
   unimodular triangulation, also after deleting the arrows that a word
   forbids. Written proof, which uses a theorem of Haase, Paffenholz,
   Piechnik and Santos. The $`h^*`$-polynomial of one example is an exact
   computation.
3. **Log-concavity** (§4). With unit weights, the lattice-point counts at
   fixed margins are log-concave along every root direction. Written
   deduction from a theorem of Mészáros and Setiabrata. Their factorial
   normalization need not be Lorentzian: exact computations give
   counterexamples, and a written computation treats one intermediate
   vertex.
4. **A cubical resolution** (§5). For fixed through margins, the viable
   direct masks form a cubical complex. It supports a minimal linear
   cellular resolution of a monomial ideal, whose Betti numbers count
   subgraphs. Written proof, which uses a criterion of Bayer and
   Sturmfels.
5. **A sign change** (§6). For one triple, a group of terms with fixed
   through margins changes sign along a ray in the parameters. Exact
   computation.
6. **Segre syzygies** (§7). For fixed total margins, each group of terms
   is an alternating sum of multigraded Euler characteristics of
   generalized chessboard complexes, with explicit boundary and block
   weights. Written proof. The identification of these Euler
   characteristics with Koszul homology of Segre modules is a theorem of
   Reiner and Roberts.
7. **Checks** (§10). The finite statements above are checked exactly by
   [`checks/check_flow_positivity.py`](../../../checks/check_flow_positivity.py).
   The run with this note on 13 December 2026 passed, and a run on
   14 December 2026 printed the same output.

This note adds no Lean declaration and no admission. The polytope and
the edge and block weights are defined in Lean, and its cut description
and the identity between the pairing and the signed sum are proved there
(§1). The positivity of the
pairing for capacity two is open. The resolution in §5 is over a ring
with two variables for each direct slot, while the
[resolution for the hook family](hook_resolution.md) is over the ambient
ring of the tangent cone. Relating the two constructions is open.

For a quick test of a proposed positivity argument, see the
[Hessian obstruction](#a-four-by-four-obstruction), the
[sign change](#6-why-a-positive-count-at-fixed-through-margins-is-insufficient)
and the [next steps for capacity two](#9-what-to-try-next).

**A related computation.** The
[capacity-two construction](chessboard_resolution.md#6-resolving-by-relative-chessboards)
uses relative chessboard complexes to construct a resolution of the
coordinate ring of the tangent cone, given its ideal. Its main case has
three growing columns, a vertical strip and at least two added cells in
each column. There the relative chessboard page has 223 candidate cubic
equations in total degree three. An exact computation of the lifted
differential with the scheme equations finds 223 further pivots, which
cancel them
([chessboard construction, §8](chessboard_resolution.md#8-exact-checks-and-bounds-of-the-result)).

## 1. Which positivity would prove the conjecture?

Let $T=(\mu,\nu;\lambda)$ with $k:=|\mu| > 0$, $N:=|\lambda|=k+|\nu|$
and $\nu\subseteq\lambda$. A column of λ is *growing* if it is longer in
λ than in ν. Let n be the number of growing columns, $h_i$ the number of
cells added to growing column i, $s:=\mu'_2$ and $R:=k-\mu'_1$, as in
[three computations, §§1–2](three_computations.md#1-what-each-side-computes).
Then

```math
\begin{aligned}
 G_T(q,t)&=E_s\,𝒩_s(T),\qquad E_s:=(B/A)\,C_{h,s},
 \\ 𝒩_s(T)&=\sum_{F\in𝒫_{n,R,s}\cap ℤ^{ℰ}}
             W_\mu(F)\,Z^{r(F)}X^{c(F)}.
\end{aligned}
```

Here B is the reversed-hook product of ν and λ, A is the interaction
between pairs of growing columns and $C_{h,s}$ is the endpoint
correction, all defined in
[the ambient theorem note, §4](ambient_theorem.md#4-the-exact-endpoint-identity).
The flow polytope $𝒫_{n,R,s}$ in the space of forward edges ℰ, the signed
edge and block weight $W_\mu(F)$ of a lattice point F and its sink and
source margins $r(F)$ and $c(F)$ are defined in
[three computations, §2](three_computations.md#2-where-the-polytope-comes-from).
The cleared numerator $𝒩_s(T)$ is formed in independent variables
$X_j$ and $Z_i$ and then evaluated at the physical nodes. Lean proves
$`G_T=E_s\,𝒩_s(T)`$ for nonempty μ, $\nu\subseteq\lambda$ and
$|\lambda|=|\mu|+|\nu|$ as
[`MacdonaldFlow.macPair_eq_endpointFactor_mul_latticeSum`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean),
with no admissions.
[`MacdonaldFlow.macPair_eq_flowPairing`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean)
covers every triple, with the other cases treated separately.

Ben Dali and D'Adderio,
[*Macdonald characters from a new formula for Macdonald polynomials*,
arXiv:2404.03904v2, (35)–(36) and Conjecture 3, pp. 18–19](https://arxiv.org/pdf/2404.03904v2#page=19),
conjecture that the pairing of the polynomials $J_\rho/(1-t)^{|\rho|}$,
at $q=1+\alpha\gamma$ and $t=1+\gamma$, is a polynomial in α and γ
with nonnegative integer coefficients (see the
[guide](../../../HIGHLIGHTS.md#the-conjectures)).
Since $(1-t)^{2N}=\gamma^{2N}$, this is the statement

```math
 \gamma^{-2N}G_T(1+\alpha\gamma,1+\gamma)\in ℕ[\alpha,\gamma],
```

in the form of the
[hook family theorem](../../hook_family/hook_family_nonnegativity.md#1-the-result-and-the-geometric-question).
The coefficient of $a^ib^j$ in $G_T(1+a,1+b)$ becomes the coefficient of
$\alpha^i\gamma^{i+j-2N}$. The coefficients with $i+j < 2N$ vanish, and
the term of order zero in γ is the Jack pairing, by the Jack limit of
the integral Macdonald polynomials. This is the degeneration relevant to
Stanley's [Conjecture 8.3](../../../HIGHLIGHTS.md#the-conjectures). The
dilation variable of a polytope used below is a separate variable.

For nonempty inputs and **positive ordinary Littlewood–Richardson
coefficient**, the [ambient theorem](ambient_theorem.md#1-the-two-formulas-and-the-result)
also gives the geometric interpretation

```math
 𝒩_s(T)=q^{a(\mu)}t^{k(k+1)/2}
                      K_{𝒱_s}(\mathrm{TC}_T).
```

Here $`a(\mu)`$ is the total arm length of μ, and $`\mathrm{TC}_T`$ is the
scheme-theoretic tangent cone of the union correspondence at the
monomial triple. The space $`𝒱_s`$ is the representation of dimension
$`2N+k+n^2s`$ defined in (6) of the
[ambient theorem note](ambient_theorem.md#3-changing-the-ambient-space-of-the-actual-cone),
and $`K_{𝒱_s}`$ is the equivariant K-polynomial of a cone in it. Lean
proves this identity in a graded presentation of the cone as part of
[`MacdonaldFlow.Cone.threeEqualities_exists`](../../../StanleyConj/MacdonaldFlowAmbient.lean).
Its only transitive admissions are the two cited theorems of Haiman used
by [Claim K](../../grojnowski_union/k_theoretic_union_theorem.md#from-the-theorem-to-claim-k),
[`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`](../../../StanleyConj/UnionProcesiFreeOpen.lean)
and
[`UnionCorr.haiman2001_theorem_2_monomial_fibre`](../../../StanleyConj/UnionFKHaimanCited.lean).
The counting arguments below do not use this identity.

### The three sets of data

Write $m:=n^2s$. The forward edges ℰ are those of
[three computations, §2](three_computations.md#2-where-the-polytope-comes-from).
Take $R,s > 0$ unless stated otherwise. For a first input with a single
column both vanish and the polytope is one point. A lattice point of the
polytope is described by three sets of data.

* A **through flow** runs from the sources $X_j$ through one or more of
  the R ordered intermediate vertices to the sinks $Z_i$, and is
  conserved at each intermediate vertex. The graph has two parallel
  internal arrows from each intermediate vertex to each later one. Each
  elementary word specifies which arrows are allowed. Write $(\rho,\sigma)$
  for the sink and source totals of the through flow, its *through
  margins*.
* A **mask** P is a subset of the m direct slots $e=(i,j,p)$ with
  $0\le p < s$. At a lattice point these slots have values zero or one,
  and P is the set of slots with value one. Write $(r, c)$ for the total
  margins after adding P. Put $u:=t^{-1}$, $z:=t/q$ and
  $w_e:=u^p Z_i X_j$. The mask contributes the product of $-w_e$ over
  its occupied slots.
* A **return table** is an n × n table with entries in $[0,s]$, row sums
  r and column sums c. It closes the circulation from the sinks to the
  sources. A forward point lies in the polytope when some return table
  exists, and it is counted once however many exist.

For the real polytope let each direct slot range over $[0,1]$. Lean
defines $𝒫_{n,R,s}$ as this projection of the feasible circulations
([`MacdonaldFlow.polytope`](../../../StanleyConj/MacdonaldFlowPolytope.lean)),
proves that it is an integral polytope
([`MacdonaldFlow.isIntegralPolytope`](../../../StanleyConj/MacdonaldFlowPolytope.lean)),
and proves that an integer forward vector in it admits an integral
return table
([`MacdonaldFlow.mem_latticePoints_iff`](../../../StanleyConj/MacdonaldFlowPolytope.lean)).
The cut inequalities
([`MacdonaldFlow.mem_polytope_iff_cuts`](../../../StanleyConj/MacdonaldFlowCuts.lean)
and
[`MacdonaldFlow.exists_integral_return_iff_cuts`](../../../StanleyConj/MacdonaldFlowCuts.lean))
describe both conditions without the return table. An integer
decomposition argument for these polytopes is in the note
*Checking the projected polytope and computing Macdonald pairings*,
`bdd_flow_examples.md`, §1, Proposition 3, on the unpushed branch
`codex/bdd-circular-lattice` (commit `99aefe1`).

## 2. Forgetting the routes gives a graphical zonotope

**Deduction made here.** Give the source coordinates negative signs.
Write $e_1,\ldots,e_{2n}$ for the standard basis of $ℝ^{2n}$, and $Z(G)$
for the graphical zonotope of a bipartite graph G, the Minkowski sum of
the segments from 0 to $e_i-e_{n+j}$ over its edges. The image of the
whole polytope under $F\mapsto(r,-c)$ is

```math
 M_{n,s}:=\sum_{i,j}[0,s]\,(e_i-e_{n+j})=s\,Z(K_{n,n}).
```

The return table proves one inclusion. Conversely put each table entry
into the s direct slots of that pair and set the through flow to zero.
Integral entries split integrally. Thus the same description holds on
lattice points.

Delete one redundant row of the signed incidence matrix. A set of edges
is independent precisely when it is a forest. Each forest has lattice
multiplicity one, by elimination at leaves. D'Adderio and Moci,
[*Ehrhart polynomial and multiplicity Tutte polynomial*, arXiv:1102.0135v2,
Theorem 3.2, proof II, (2), p. 4](https://arxiv.org/pdf/1102.0135v2#page=4),
give the Ehrhart polynomial of a lattice zonotope in terms of the
multiplicities of its independent sets. Applied here it gives the exact
count at integer dilation d,

```math
 \#(d M_{n,s}\cap ℤ^{2n})
 =\sum_{H\text{ a forest of }K_{n,n}}(sd)^{|H|}.
```

| n | Numbers of forests by increasing number of edges | Margins for s = 1 |
|---|---|---:|
| 2 | 1, 4, 6, 4 | 15 |
| 3 | 1, 9, 36, 84, 117, 81 | 328 |
| 4 | 1, 16, 120, 560, 1784, 3936, 5632, 4096 | 16,145 |

For $(n, R, s)=(3, 1, 1)$, the case of three isolated corners in three
computations, the 26,732 forward points project to 328 margins. Using
the 512 binary 3 × 3 tables as a summation index for margins would
overcount them.

Two results apply to this image.

* Beck, Jochemko and McCullough,
  [*h⁎-polynomials of zonotopes*, arXiv:1609.08596v3, Theorem 1.2, p. 2](https://arxiv.org/pdf/1609.08596v3#page=2),
  prove that the Ehrhart numerator of every lattice zonotope is
  real-rooted. Here the valuation is the ordinary lattice-point count.
  Applied to $M_{n,s}$ this gives log-concavity and unimodality of the
  numerator of the margin count.
* Crowley and Partida,
  [*Graded Ehrhart Theory of Unimodular Zonotopes*, arXiv:2603.07873v1,
  Proposition 1.1 and Theorems 1.4–1.5, pp. 2–3](https://arxiv.org/pdf/2603.07873v1#page=2),
  give a Tutte evaluation of the count by orbit harmonics and a
  Cohen–Macaulay algebra for this graded theory. For $M_{n,s}$ use s
  parallel copies of each edge. This grading can be compared with a
  filtration on functions of the margins. Identifying it with either
  Macdonald parameter would require another theorem.

## 3. A regular unimodular triangulation after projection

There are two triangulation problems. With fixed through margins, the
graph of the through flow is acyclic with prescribed net flows. For fixed
**total** margins one can replace each arc of capacity one by a unit
source, as in §4, and prescribe the new balances. Berggren,
[*Framing Triangulations for Arbitrary Integer Flow Polytopes*,
arXiv:2605.24328v2, Theorem A, p. 3 and Theorem 4.8, p. 22](https://arxiv.org/pdf/2605.24328v2#page=22),
constructs a unimodular triangulation from a framed augmentation in this
setting. The correspondence with the original slice of fixed margins is
an affine lattice isomorphism.

For variable margins the return edges create directed cycles, and the
projection identifies distinct witnesses. Gijswijt and Regts,
[*Polyhedra with the Integer Carathéodory Property*, arXiv:1004.4552v1,
Theorems 5–6, pp. 5–6](https://arxiv.org/pdf/1004.4552v1#page=5),
prove results which imply the integer Carathéodory property for this
projection of a totally unimodular system with integral right side. The
following construction makes one compatible choice of simplices.

**Proposition** (written proof here). The projected polytope
$𝒫_{n,R,s}$ admits a regular unimodular triangulation in the lattice of
its affine span. The same holds after deleting the arrows that a word
forbids.

**Proof.** Write Q for the polytope with the return entries included,
and $\pi(F,H):=F$ for the projection that forgets the return table H. The
through graph is acyclic, so the total return capacity bounds all
coordinates of Q. Its incidence equations and integral bounds give
integral vertices.

1. **Select one return table for each point.** Give the return entries
   costs whose alternating sum is nonzero on every simple bipartite
   cycle. Minimize the total cost at fixed F. In any optimum the entries
   strictly between zero and s form a forest. Otherwise one can perturb
   alternately around a cycle and reduce the cost. Two optima would have
   an optimal midpoint. Their difference would be a nonzero circulation
   supported on its forest, which is impossible.
2. **Check the lattice.** The minimum value $g(F)$ is convex and
   piecewise affine. The lower faces of the image of Q under
   $(F,H)\mapsto(F,\mathrm{cost}(H))$ give its regular subdivision. The
   optimal lift is affine on each cell, by uniqueness and convexity. At a
   relative interior point of a lifted face, every return entry at a
   bound stays at that bound throughout the face. Solve for the remaining
   entries on the forest by successive balances at leaves. This expresses
   them as integral affine functions of F. Projection is therefore a
   lattice isomorphism on each lifted cell. In particular no multiplicity
   of witness tables enters the subdivision.
3. **Cut into boxes.** On the lifted faces cut every coordinate,
   including the return entries, at every integer. Each piece is a face
   of a circulation polytope with integral lower and upper bounds, hence
   integral. It is an affine section of a translated unit cube. These
   cuts are coherent after projection. Let φ be the sum over the
   coordinates of the linear interpolant of the square function at the
   integers. On a cell of g, its value on the optimal lift is convex,
   with linearity cells given by the cuts. Assign to all lattice points
   the heights $g+\epsilon\phi$ evaluated on the lift. For small
   positive ε this refines the first subdivision. Indeed take a
   supporting affine function of g for each maximal cell, extend the
   affine support of each cut piece and perturb the first support by the
   second. The strict inequalities outside the original cell continue to
   hold on the finite point set. All vertices of the cuts are in that
   set.
4. **Pull in one order.** Use a common ordering of all projected lattice
   points and pull the vertices with successively smaller height
   perturbations. This restricts to the same triangulations on common
   faces. Haase, Paffenholz, Piechnik and Santos,
   [*Existence of Unimodular Triangulations — Positive Results*,
   arXiv:1405.1687v3, §2, Theorem 2.3, pp. 16–17](https://arxiv.org/pdf/1405.1687v3#page=16),
   characterize these integral sections of cubes as compressed polytopes,
   so every pulling triangulation of each piece is unimodular. Step 2
   transfers this assertion to the projected lattice. ∎

The proof also gives a half-open decomposition. Let D be the dimension of
$𝒫_{n,R,s}$ and define the Ehrhart numerator $`h^*`$ by

```math
 \sum_{d\ge0}\#(d𝒫_{n,R,s}\cap ℤ^{ℰ})\,v^d
       =\frac{h^*(v)}{(1-v)^{D+1}}.
```

Take the cone over the triangulation at height one. Displace each point
infinitesimally in one generic interior direction to decide which maximal
cone contains it. In the basis of rays of a cone, require a strictly
positive coordinate where the direction has a negative coordinate. The
other coordinates may vanish. Unimodularity makes these coordinates
integral at lattice points. If $o(\Delta)$ counts the coordinates
required to be strictly positive for a maximal simplex Δ, then

```math
h^*(v)=\sum_{\Delta\text{ maximal}}v^{o(\Delta)}.
```

For $(n, R, s)=(2, 1, 1)$ the four direct and four boundary coordinates
satisfy one conservation equation, and there is a relative interior point
at which no edge bound is attained. Thus $D=7$. The lattice-point counts
of the dilates 0 through 8 are 1, 88, 1,443, 10,736, 51,165, 183,504,
540,519, 1,378,112 and 3,146,553, and they give

```math
h^*(v)=1+80v+767v^2+1600v^3+823v^4+88v^5+v^6.
```

There are 3,360 maximal simplices, the normalized volume. Unimodality for
the whole family needs additional work. Ferroni,
[*Unimodality shenanigans in Ehrhart theory*, arXiv:2609.10513v2,
Theorem 1.2 and Proposition 2.2, pp. 2, 6](https://arxiv.org/pdf/2609.10513v2#page=2),
gives polytopes with a regular unimodular flag triangulation whose
$`h^*`$-polynomial is not unimodal.

Mickler, *Macdonald Littlewood–Richardson coefficients via congruences*,
working copy `hidden_structure_2/wall_factorization_2.tex` in the
companion research repository, version of 7 December 2026, Git blob
`0c766efe5fd62ec886e7a796b6f7aebf3c27cf9e`, Theorem 6.10 (the Fractional
Subdivision theorem, label `thm:subdivision`, p. 38 of the PDF compiled
from that blob), concerns weighted routes. Theorem 2 of the note
`bdd_kernel_flows.md` on the unpushed branch `codex/bdd-circular-lattice`
(commit `fd31fdf`) extends it to the forward cone. The regular
triangulation above gives a disjoint count after projection. To use it
for the wall identity one must still sum the edge and block weights on
each half-open piece.

## 4. The return condition preserves some log-concavity

Use **unit weights** throughout this section. Let $x_j:=ns-c_j$ and
$b:=(r,x)$, so that $|b|=m$. Write $A_b$ for the number of forward points
with these margins, zero outside the support. Let $U_b$ count the same
points with the return condition removed and only $c_j\le ns$ retained.

**Proposition.** The factorial normalization of U is Lorentzian. Both U
and A are log-concave along every root direction. The factorial
normalization of A need not be Lorentzian.

The first statement is a deduction from a theorem of Mészáros and
Setiabrata. In the second, the statement for U is their Corollary 5.2
and the statement for A is a written deduction made here. The third is
an exact computation together with the written computation at the end
of this section.

### The unrestricted network

Replace each direct slot from $X_j$ to $Z_i$ by a new source of supply
one. It sends the occupied amount $P_e$ to $Z_i$ and the complement
$1-P_e$ to $X_j$. Connect all old sources and sinks to one new sink. All
vertices other than the unit supplies and the final sink have balance
zero.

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

Indeed $X_j$ receives ns minus the number of occupied slots in its
column. After its through supply is sent, exactly $ns-c_j$ remains. This
is a bijection on integral flows. Each of two parallel arrows can be
subdivided by a distinct vertex of balance zero.

Mészáros and Setiabrata,
[*Lorentzian polynomials from polytope projections*, arXiv:1912.01651v1,
(1.2), Theorem 5.1, p. 2 and Proposition 3.4, p. 5](https://arxiv.org/pdf/1912.01651v1#page=2),
treat a directed acyclic graph with one sink and nonnegative supplies
at the other vertices. Their projection records the values on the edges
into the sink. Applied to this graph, their results give the Lorentzian
polynomial, in variables y,

```math
 \sum_{|b|=m} U_b\,\frac{y^b}{\prod_i b_i!}.
```

For the count without fixing b, the generalized Lidskii formulas of
Mészáros and Morales, [*Volumes and Ehrhart polynomials of flow
polytopes*, arXiv:1710.00701v2, Theorem 1.1, pp. 1–2](https://arxiv.org/pdf/1710.00701v2#page=1),
also apply to this augmented graph. Fixing b amounts to deleting the last
sink and prescribing the corresponding balances.

By [Mészáros and Setiabrata, Corollary 5.2, p. 8](https://arxiv.org/pdf/1912.01651v1#page=8),
the resulting Kostant partition function satisfies the inequality below
for U. For A the only change is that some counts are set to zero. If both
neighbours $b\pm(e_i-e_j)$ are in the support, then so is b, by convexity
of the translated zonotope of §2 and integrality of the return table.
Hence for every pair of indices i and j,

$$ A_b^2\ge A_{b+e_i-e_j} A_{b-e_i+e_j}. $$

### A four by four obstruction

Brändén and Huh, [*Lorentzian polynomials*, arXiv:1902.03719v8,
Theorem 2.25 and the criterion following it, p. 22](https://arxiv.org/pdf/1902.03719v8#page=22),
show that every derivative of order $m-2$ of a Lorentzian polynomial of
degree m has a Hessian with at most one positive eigenvalue.

For $(n, R, s)=(2, 1, 1)$, whose polytope has 88 lattice points, differentiate
the normalized polynomial of A with multi-index $(0, 1, 0, 1)$ in the order
$(r_1, r_2, x_1, x_2)$. The Hessian is

```math
 \begin{pmatrix}
 10&10&7&4
 \\ 10&0&4&0
 \\ 7&4&2&2
 \\ 4&0&2&0
 \end{pmatrix}.
```

**Written computation.** Take one intermediate vertex, $n\ge2$ and
$s\ge1$. For $s > 1$ this one-vertex network is an auxiliary test, since
actual partitions have $R\ge s$. Set

```math
 \delta:=(0,s,0,\ldots,0\,;\,ns-s-1,ns-1,ns,\ldots,ns),
```

in the order $(r_1,\ldots,r_n;x_1,\ldots,x_n)$, so that $|\delta|=m-2$.
Factorial normalization makes the Hessian entries of the derivative of
order δ exactly $A_{\delta+e_i+e_j}$. In the order $(r_1, x_1, r_2, x_2)$
its principal submatrix has the form

```math
 \begin{pmatrix} C&B\\ B^{𝖳}&0\end{pmatrix},
 \qquad B=2^s\begin{pmatrix}(s+1)^2+s&s+1\\s+1&1\end{pmatrix}.
```

For the zero block, either $c_2 < 0$ or $r_2 > s+c_2$. For B, all four
margins are attainable. Put s units at the sites $(2, 1)$ and the
remaining zero or one units as required at $(1, 1)$ and $(2, 2)$. Each mask
below the prescribed margins gives exactly one through flow. Its slots at
$(2, 1)$ are arbitrary. An extra unit of row 1 or of column 2 permits the
empty choice or one of the s slots at $(1, 1)$ or $(2, 2)$ respectively.
With both extras there are also s choices of a single slot at $(1, 2)$
instead. This gives B.

Its determinant is $s\cdot 4^s$. In the quadratic form with variables v
and w for the two blocks, replace w by $w-\tfrac{1}{2} B^{-1}Cv$ to
eliminate C. The resulting form has two positive and two negative
directions, so the derivative is not Lorentzian.

The same test with $n=R=s=2$ gives the following exact counts for the
two words of capacity two. The graph of the word $e_2$ omits the arrow
that this word forbids.

| Word | Forward points | B, by rows | Determinant of B |
|---|---:|---|---:|
| $e_2$ | 93,040 | (334, 60), (60, 13) | 742 |
| $e_1^2$ | 194,878 | (584, 97), (97, 19) | 1,687 |

Thus the obstruction occurs for both graphs needed for the first inputs
$(2,2,1^k)$. It concerns the count polynomial A and places no
restriction on the truth of Conjecture 3.

## 5. A cubical resolution for the direct masks

Fix through margins $(\rho,\sigma)$ of equal size. Everything in this
section works for any number of intermediate vertices. Let 𝒮 be the set
of the m labelled slots, viewed as the edges of a bipartite multigraph on
the sinks and sources. A mask is **viable** if adding it to the through
margins gives total margins that admit a return table. Orient the unused
slots from sources to sinks and reverse the occupied slots.

**Proposition** (written proof here). A mask is viable exactly when its
orientation can ship the supplies σ to the demands ρ with unit capacities.
For a partial orientation, with a set J of slots left free, all masks
that agree with it are viable, giving a cube of viable masks, exactly
when the slots outside J alone can ship the demand.

**Proof.** Split an integral return table into a binary vector Q on the
slots, indexed in the same way as the mask vector P. In the reference
direction from sources to sinks set

$$ f:=Q-P. $$

At an unused slot f is zero or one. At an occupied slot it is zero or
minus one. Its column and row sums are σ and ρ. Conversely any such
integral flow gives $Q=P+f$. Real feasibility suffices, by integrality
of bounded network flows.

Keep the fixed orientations and allow $-1\le f_e\le1$ on J. The
projection of this compact convex feasible set onto the coordinates in J
meets every closed orthant exactly when it contains the origin. Indeed
strict separation from zero would exclude the orthant opposite to the
separating functional. The value zero on J means that the remaining
edges alone suffice. ∎

The viable masks form a realizable lopsided set in the terminology of
Lawrence,
[*Lopsided sets and orthant-intersection by convex sets*,
Pacific J. Math. 104 (1983), §2, Theorem 1, p. 156](https://msp.org/pjm/1983/104-1/pjm-v104-n1-p12-s.pdf#page=3).
The convex set here is the intersection of the demand equations with the
signed unit box. Closed orthants are needed because a slot with zero flow
can be oriented either way.

### A small example

Take one level, two rows and two columns, and write $ij$ for the slot
from source j to sink i. Ship one unit from source 2 to sink 1. Besides
the direct slot 12 there is a detour through the slots 22, 21 and 11. Its
three edges point in the required directions exactly when 22 and 11 are
unused and 21 is occupied.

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

The feasible complex is a cube with a pendant edge. Its face numbers are
9, 13, 6 and 1.

### Acyclicity in every multidegree

Take all cubes whose vertices are viable. Any intersection of this
complex with a coordinate subcube is empty or contractible. To prove
this, fix the prescribed orientations and induct on the number of
remaining slots. With none left the claim is immediate. For a free slot e
take the two end complexes, with e oriented each way. If either is empty,
use the other. If both are nonempty, take one feasible flow from each
end. Their other orientations may differ. Interpolate inside the signed
box on all remaining free slots to obtain a flow that is zero on e.
Choose the orientations of the other slots according to its signs.

Thus the complex with e deleted is nonempty. By the proposition it is
exactly the common subcomplex of the two ends, after identifying their
other coordinates. The full complex consists of the two ends and a prism
over that subcomplex. The ends and the common subcomplex are contractible
by induction. Gluing the prism to the two ends along its bases gives a
contractible complex, since all inclusions are inclusions of subcomplexes.

### The ideal and the Betti numbers

Use independent variables $x_e$ and $y_e$ for the slots e, over a field.
They are unrelated to the coordinates $x_j$ of §4. Define the ideal

```math
 I_{\rho,\sigma}:=\left(
      \prod_{e\notin P}x_e\prod_{e\in P}y_e
                 \ \middle|\ P\text{ viable}\right).
```

**Proposition** (written proof here). Label each vertex of the cubical
complex by its generator and each cube by the least common multiple of
the labels of its vertices. The cubical complex gives a minimal linear
cellular resolution of the ideal. Its total Betti numbers satisfy

```math
 \sum_i\beta_i(I_{\rho,\sigma})\,v^i
   =\sum_{\substack{H\subseteq 𝒮
             \\ H\text{ can ship the demand}}}
                   (1+v)^{m-|H|}.
```

On the right H is undirected, with capacity one for each labelled edge.
If no mask is viable, the ideal and the sum are zero.

**Proof.** For a monomial bound, divisibility of the vertex labels
specifies a subcube, or excludes every vertex. The preceding argument
therefore verifies the acyclicity criterion of Bayer and Sturmfels,
[*Cellular Resolutions of Monomial Modules*, arXiv:alg-geom/9711023v1,
Proposition 1.1, p. 2](https://arxiv.org/pdf/alg-geom/9711023v1#page=2).
Each free slot contributes both of its variables to the label of a cube.
Passing to a facet loses one variable. This proves minimality and that
homological degree i is in degree $m+i$. For zero demand the complex is
the full cube of Yang,
[*A Homological Theory of Functions*, arXiv:1701.02302v3,
Theorem 2.46, p. 20](https://arxiv.org/pdf/1701.02302v3#page=20).

For a given free set J count the viable orientations of the remaining
edges. For simple graphs the equality with the corresponding count of
subgraphs follows from the stronger cost-preserving bijection of Elmaleh
and Feldheim,
[*Min-cost-flow preserving bijection between subgraphs and
orientations*, arXiv:2112.09250v1, Theorem 1, p. 1](https://arxiv.org/pdf/2112.09250v1#page=1).
The following count allows parallel slots. Hold the constraints on all
other edges fixed, each directed, undirected or deleted. For a single
edge let the two events be feasibility with the edge in each direction.
Their union is feasibility with the edge undirected. Their intersection
is feasibility with the edge deleted, by interpolating to flow zero.
Hence

```math
 𝟏_{\to}+𝟏_{\leftarrow}
      =𝟏_{\text{undirected}}+𝟏_{\text{deleted}}.
```

Iterate over the edges outside J. Each feasible undirected H contributes
once for each J disjoint from H. Summing over J gives the displayed
polynomial. ∎

In the example, H either contains 12, or contains all three detour edges
and omits 12. The formula gives $(2+v)^3+(1+v)$, in agreement with the
face numbers above.

### Where the signed mask sum occurs

At a fixed through flow the direct factor is

```math
 D_{\rho,\sigma}(w):=\sum_{P\text{ viable}}(-1)^{|P|}\prod_{e\in P}w_e
   =[d^m]\,K_{I_{\rho,\sigma}}(x_e=d,\ y_e=-d\,w_e).
```

Here $K_{I_{\rho,\sigma}}$ is the K-polynomial of the **ideal** in the
variables $x_e$ and $y_e$, and $[d^m]$ extracts the coefficient of $d^m$.
The equality holds because only the generators have total degree m, and
the positive homological degrees start in degree $m+1$. This extracts one
degree of a K-polynomial different from the K-polynomial of the tangent
cone in §1.

In the polynomial $D_{\rho,\sigma}$ at a wall $w_e=1$, every pair of
masks that differ only at e cancels. For each orientation of the other
slots, test whether deleting e leaves a feasible shipment. If so, both
choices occur and cancel. Otherwise at most one occurs, and only the
orientations that require e contribute. This computes the sum at a single
wall by a deletion test. Several simultaneous walls require summing the
remaining signs. The substitution is made in $D_{\rho,\sigma}$ alone. If
another factor has a pole, first clear or cancel it in the full
expression before evaluating.

## 6. Why a positive count at fixed through margins is insufficient

**Exact computation.** Take $T=((2,1),(1);(2,1,1))$. The three cells of
λ/ν form a vertical strip in two growing columns, with $n=2$, $R=1$ and
$s=1$. From left to right the physical site weights are

```math
 (Z_i X_j)=\begin{pmatrix}qt&t^{-1}\\q^2t^2&q\end{pmatrix}.
```

These follow from $`Z_i=q^{1+i}u^{1+\nu'_{i+1}}`$ and
$`X_j=q^{-j}u^{-\lambda'_{j+1}}`$, using **zero-based physical** column
indices. The matrix uses **one-based** site labels, as in §5. With
$\rho=(1,0)$ and $\sigma=(0,1)$, the three-cube and its extra vertex in
§5 give

$$ D_{\rho,\sigma}=(1-qt)(1-q)(1-q^2t^2)+q^2t. $$

There is only one through routing. By the
[hook calculation](hook_resolution.md#5-three-columns-and-the-signed-contribution-at-one-point),
§5, (7), with two positive through coordinates, this group contributes

```math
 (q-1)(t-1)(qt^2-1)(q/t)(1-t/q)\,t^{-1}D_{\rho,\sigma}
```

to the cleared numerator. On the ray $q=1+2a$, $t=1+a$ the endpoint factor is
positive for $a > 0$. At $a=1/100$ the group is positive. At $a=1$ the
mask sum is −332 and the group is −1,826. Thus the group changes sign
along the ray, and no fixed overall sign makes this grouping positive.
A proof using these groups must allow cancellations between different
through margins or use a different expansion. This test is made before
the endpoint factor $E_s$ of §1 is applied.

Bajo, Davis, De Loera, Garber, Garzón Mora, Jochemko and Yu,
[*Weighted Ehrhart theory: Extending Stanley’s nonnegativity theorem*,
arXiv:2303.09614v2, Theorem 2.6, p. 4](https://arxiv.org/pdf/2303.09614v2#page=4),
prove coefficientwise nonnegativity of the weighted Ehrhart numerator for
weights that are homogeneous nonnegative sums of products of linear forms
nonnegative on the homogenized cone. Products of edge coordinates and
homogenized capacity slacks are examples here. This applies to positive
moments of the distribution of flows. The signed mask and block factors
do not satisfy those hypotheses, and the series variable there counts
dilations.

## 7. Fixing total margins gives Segre syzygies

A second grouping of the sum includes the signs, the boundary weights and
the change of block weight when a vertex is unused. It works for **every
elementary word with at least one intermediate vertex and one direct
level**.

~~~text
    Hold fixed                     Let vary together

    total margins                       Xⱼ
    internal arrows                   /    \
    other vertices'             level 0     v
      boundary arrows                 \    /
    direct levels p > 0                  Zᵢ
~~~

Choose an intermediate vertex v. Use one fixed, feasible set of total
margins, so that the existence of a return table is settled for the whole
group. Subtract from the sink and source totals the contributions of all
frozen edges. Write a and b for the remaining nonnegative capacities at
the sinks and sources respectively. Write I and O for the fixed internal
inflow and outflow at v. Conservation at v requires

```math
 |b|+I=|a|+O.
```

Conservation at the other vertices is also checked. Frozen data failing
these conditions are discarded.

### The simplicial complex

**Deduction made here.** The remaining choices are precisely the faces of
the generalized chessboard complex $\Delta_{a,b}$. Its faces are the sets
P of level-zero sites with at most $a_i$ rooks in row i and at most $b_j$
rooks in column j. Indeed the remaining boundary amounts at the sinks and
sources are forced to be

```math
 a_i-\deg_i(P),\qquad b_j-\deg_j(P).
```

They are nonnegative exactly on those faces. The balance equation above
gives conservation at v for every P, since each rook subtracts one from
both totals. Removing a rook increases the two corresponding boundary
amounts by one, which replaces a direct edge by the path through v. In
particular this operation preserves the total monomial $Z^r X^c$.

Put $\chi(a,b):=\sum_{P\in\Delta_{a,b}}(-1)^{|P|}$, including the empty
face, and set $\chi(a,b):=0$ if any argument is negative. This is minus
the reduced Euler characteristic of $\Delta_{a,b}$. For nonnegative
arguments it has a classical algebraic interpretation. Let S be the
polynomial ring on the sites over a field 𝕜. Let $M_\ell$ be the Segre
module spanned by the monomials in two alphabets whose degrees differ by
$\ell:=|a|-|b|$. A site acts by the product of its row and column
variables. Reiner and Roberts,
[*Minimal Resolutions and the Homology of Matching and Chessboard
Complexes*, J. Algebraic Combin. 11 (2000), Propositions 3.1–3.2,
author PDF pp. 12–14](https://www-users.cse.umn.edu/~rober005/chessmatch.pdf#page=12),
identify the multigraded Koszul homology:

```math
 \mathrm{Tor}^S_i(M_\ell,𝕜)_{a,b}
     \simeq\widetilde H_{i-1}(\Delta_{a,b};𝕜),
 \qquad
 \chi(a,b)=\sum_i(-1)^i\dim_{𝕜}\mathrm{Tor}^S_i(M_\ell,𝕜)_{a,b}.
```

In the Koszul complex the exterior generators are exactly the rooks. The
differential replaces one rook by the corresponding two boundary units,
with the usual face sign. When $I=O$, $\ell=0$ and the module is the
coordinate ring of the variety of matrices of rank at most one. The
internal flow through v is the reason that shifted Segre modules, with
$\ell\ne0$, occur when there are several intermediate vertices.

For three rows and three columns with all bounds one, the numbers of
placements with zero, one, two and three rooks are 1, 9, 18 and 6. These
34 lattice points give $\chi(a,b)=4$. Each two-rook placement extends
uniquely to a three-rook placement, so the boundaries of the triangles
are independent. Any two sites in a common row or column have a site
disjoint from both, so the complex is connected. Only the reduced
homology in degree one is nonzero, of rank four.

Limonchenko and Yu,
[*Homotopy types and torsion in homology of generalized chessboard
complexes*, arXiv:2610.37827v1, p. 1 and Theorems 1.1–1.3, p. 2](https://arxiv.org/pdf/2610.37827v1#page=2),
prove that the integral homology is torsion-free when at most three row
capacities are positive. Remove zero rows and columns before applying
their result. Their examples with more rows have torsion. This makes at
most three growing columns a useful starting range for a chain
calculation. Torsion-freeness alone gives no sign for an alternating sum.

### Restoring the boundary and block weights

In the edge weights of
[`MacdonaldFlow.edgeWeight`](../../../StanleyConj/MacdonaldFlowWeights.lean),
each positive boundary amount has weight $1-z$. Write $h(P)$ for the
number of positive residual boundary amounts at v. Call v *active* if its
throughput is positive. Let $L_1$ and $L_0$ be the values of the block
weight
[`MacdonaldFlow.blockWeight`](../../../StanleyConj/MacdonaldFlowWeights.lean)
with v active or inactive, with the other vertices fixed. All other
factors, including the higher direct levels, are constant in this group.
Let $\theta(a,b)$ be the number of binary tables with exact row sums a and
column sums b, zero when the totals differ.

**Proposition** (written proof here). After the constant factors are
removed, the contribution of the group is

```math
 \begin{aligned}
  &L_1\sum_{D\subseteq [2n]}(-z)^{|D|}
       \chi(a-𝟏_{D_r},b-𝟏_{D_c})
  \\ &\quad +(L_0-L_1)\,𝟏_{I=O=0}\,(-1)^{|a|}\theta(a,b).
 \end{aligned}
```

Here $[2n]$ indexes the n sinks and the n sources, $D_r$ and $D_c$ are
the sink and source parts of D, $𝟏_{D_r}$ and $𝟏_{D_c}$ are their
indicator vectors, and $𝟏_{I=O=0}$ is one when $I=O=0$ and zero
otherwise. If v cannot be active, any auxiliary value can be used for
$L_1$, since its coefficient cancels.

**Proof.** First give every face the active block weight. Expand
$(1-z)^{h(P)}$ by marking a subset D of the positive boundary amounts. A
marked endpoint requires its rook count to be at most its capacity minus
one. For fixed D the sum over all placements is exactly the displayed χ.
The vertex v is inactive precisely when both internal amounts vanish and
the placement saturates every row and column. Those placements have
boundary factor one and exactly $|a|$ rooks. Restoring their block weight
gives the second line. ∎

For $R=s=1$ the frozen data consist only of the margins. For $R=s=2$ use
either vertex and freeze the upper mask, the internal arrows and the
boundary of the other vertex. In both cases the identity holds before
the physical substitution. It is a sum of multigraded Euler
characteristics with explicit shifts. It does not assert exactness of a
complex over the ring of the tangent cone.

The two complexes in §§5 and 7 index different operations.

| | Cubes in §5 | Chessboards in §7 |
|---|---|---|
| Fixed data | Through margins | Total margins and frozen edges |
| Move | Change the value of a direct slot | Replace a rook by a path |
| Effect on total margins | Changes both endpoints | Preserves both endpoints |
| Algebra | Minimal resolution of the mask ideal | Koszul strand of a Segre module |
| Signed factor | Degree m in the K-polynomial of the ideal | Alternating homology with boundary corrections |

## 8. Other relevant positivity results and limits

### Macdonald processes and diagonal harmonics

Koshida, [*Free field approach to the Macdonald process*,
arXiv:1905.07087v3, Theorem 5.3, pp. 16–17](https://arxiv.org/pdf/1905.07087v3#page=17),
gives a multiple integral for correlations of stable elementary
observables. The specialization in §3 of the note
`bdd_flow_precedents.md` on the unpushed branch
`codex/bdd-circular-lattice` (commit `18994f9`) uses the parameters
$(u, 1/z)$, the endpoint alphabets X and $zZ$, empty intermediate
alphabets and the inversion $w_a=z/y_a$. Passing to finite observables,
choosing the first input and clearing the kernel are further steps.
Positivity of a probability measure would concern values at admissible
specializations.

The closest match of individual flow weights is with Liu, Mészáros and
Morales, [*Flow Polytopes and the Space of Diagonal Harmonics*,
arXiv:1610.08370v1, §2.1, (2.1) and the next display, p. 5](https://arxiv.org/pdf/1610.08370v1#page=5).
Put $\Omega(v):=(1-zv)/(1-v)$. For a positive amount b between two
blocks, sum over the ways of splitting b between the two parallel
arrows. The result is exactly their edge factor for a positive flow at
$(u, z)$, after the common normalization:

```math
 [v^b]\frac{\Omega(uv)}{\Omega(v)}
      =-(1-z)(1-u)\frac{u^b-z^b}{u-z}.
```

For edges within one block the weight is $-(1-z)z^{b-1}$. The boundary
edges, the masks and the block factors differ from theirs.
[Their Theorems 1.2 and 3.8, pp. 2, 9](https://arxiv.org/pdf/1610.08370v1#page=9),
connect a complete graph with unit supplies to diagonal harmonics and
give a Tutte evaluation, at the value one of the second parameter, for
threshold graphs in their setting. [Their Example 6.2,
p. 19](https://arxiv.org/pdf/1610.08370v1#page=19), has a negative
coefficient even for a threshold graph with net flow $(-9, 3, 3, 3)$. The
choice of supplies matters.

Danilov, Karzanov and Koshevoy,
[*Coherent fans in the space of flows in framed graphs*, FPSAC 2012,
§§2–4, Theorem 1, pp. 482–484](https://dmtcs.episciences.org/articles/3056/download#page=3),
prove that route decompositions coherent with a framing are unique, and
integral for integral flows. Their edge framings induce a class of
orders on incoming prefixes. The comparison with more general orders and
with the separate averaging step is in §4 of the note
`bdd_flow_precedents.md` (commit `18994f9`). For the problem with two
shifts, Theorem 3, (8)–(10), of the note `bdd_kernel_flows.md` (commit
`fd31fdf`), both on the unpushed branch `codex/bdd-circular-lattice`,
gives a positive path calculation on a triangle in $u,z,1-z$ for the
normalized words. The specialization and the endpoint factors of §1
still have to be applied.

Zinn-Justin, [*Honeycombs for Hall polynomials*, arXiv:1909.10720v2,
Theorem 1, p. 3](https://arxiv.org/pdf/1909.10720v2#page=3), computes the
structure constants in a finite Hall–Littlewood setting by summing local
weights over honeycombs with fixed boundaries. A comparison would first
specialize the pairing, remove the norm and the factors of the integral
form, and compare the resulting coefficients. The physical nodes can
have negative powers of q, so setting q to zero in individual routes is
not justified.

### Positivity from the geometry

* Magyar, [*Affine Schubert Varieties and Circular Complexes*,
  arXiv:math/0210151v1, pp. 14, 17](https://arxiv.org/pdf/math/0210151v1#page=17),
  describes the affine Schubert model of a circular complex. In an
  unnumbered theorem, which Magyar attributes to Mehta and Trivedi, the
  paper states normality, Cohen–Macaulayness and rational singularities
  for the circular complex and its orbit closures. The attribution is
  Magyar's and was not checked against the paper of Mehta and Trivedi. Check the ranks and the orbit
  closure before using the result. The union tangent cone can have
  nilpotents, as in [the strip calculation](../../geometric_symmetries/hook_matrix_cone.md#1-the-support-and-a-nonzero-square-zero-class).
* Kinser, Knutson and Rajchgot,
  [*Three combinatorial formulas for type A quiver polynomials and
  K-polynomials*, arXiv:1503.05880v3, Theorem 4.27, PDF p. 23](https://arxiv.org/pdf/1503.05880v3#page=23),
  degenerate a bipartite type A quiver locus to a reduced union of
  products of matrix Schubert varieties. This suggests looking for a
  type A presentation of a filtered piece. The pair of opposite arrows
  of a circular complex does not satisfy that hypothesis.
* Anderson, Griffeth and Miller,
  [*Positivity and Kleiman transversality in equivariant K-theory of
  homogeneous spaces*, arXiv:0808.2785v4, Theorem 4.1, p. 12](https://arxiv.org/pdf/0808.2785v4#page=12),
  prove sign conditions for the coefficients of Schubert expansions on a
  homogeneous space, for invariant subvarieties with rational
  singularities, under their hypotheses on the positive basis and the
  boundary divisor. Transferring the sign would require a suitable
  presentation and control of the two plane characters under
  restriction.
* Castillo, Cid-Ruiz, Mohammadi and Montaño,
  [*K-polynomials of multiplicity-free varieties*, arXiv:2212.13091v3,
  Theorem A (7.9), p. 1](https://arxiv.org/pdf/2212.13091v3#page=1),
  prove that the support of the twisted K-polynomial of a
  multiplicity-free multiprojective variety is a generalized polymatroid.
  The multiplicity-free hypothesis has to be checked on a specific
  projectivized piece before those inequalities are used. A positive
  Littlewood–Richardson coefficient of T alone does not give it.

## 9. What to try next

1. **Capacity two, at most three growing columns.** Use the marked boards
   of §7 for both words. A mark lowers one bound by one and therefore
   gives an inclusion of face complexes when it is forgotten. Compute the
   induced maps on reduced homology, including the correction by exact
   tables. Compare the two words after the coefficients of the first
   input are restored. A cancellation between these strands would
   address the sign change of §6.
2. **Walls.** Apply the deletion test of §5 at one wall, then follow the
   orientations that require the deleted slot through the chessboard
   calculation. Changing a direct slot changes the total margins, so
   adjacent groups of margins must be compared. A face differential that
   preserves degree cannot by itself change a direct slot.
3. **Geometry.** Compare the resulting graded modules and maps with the
   two extensions in [the hook resolution](hook_resolution.md). For a
   hook first input the capacity is at most one. The note
   `bdd_circular_positroids.md`, Theorem 1, on the unpushed branch
   `codex/stanley-83` (commit `f15562b`), gives a written proof of the
   positivity in Conjecture 3 when either input is a hook. For the input
   $(2,1^k)$ Lean proves Conjecture 3, with three cited inputs in the cases
   of Littlewood–Richardson coefficient zero and one
   ([hook family theorem](../../hook_family/hook_family_nonnegativity.md)).
   The first family with capacity two is $(2,2,1^k)$. For a proposed
   split degeneration, Theorem 1 of the note `bdd_split_cm.md` on the
   unpushed branch `codex/bdd-circular-lattice` (commit `e49cc7d`)
   requires that the associated graded ring of least cost is
   Cohen–Macaulay and that both opposite limits have dimension N. Section
   6 of that note explains the obstruction from excess dimension.
   Equality of alternating characters does not verify these conditions.

## 10. Reproducible checks

Run the [exact enumeration](../../../checks/check_flow_positivity.py)
from the repository root, with assertions enabled.

~~~sh
python3 -B checks/check_flow_positivity.py
~~~

The script enumerates the forests of $K_{n,n}$ for n up to 4 (§2). For
each of the three rows of the table below it compares the two
descriptions of viable masks in §5, counts the cubes separately for every
set of free slots, and checks the Betti formula and the Euler sum. It
tests the log-concavity inequality of §4 for A at every b in the
support and every pair of indices. The column "Transfers" counts the inequalities in which both
neighbours are in the support. Here each through pair is counted once,
as for a single intermediate vertex.

| n | s | Total margins | Through pairs | Viable masks summed over pairs | Cube faces | Transfers |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 15 | 19 | 88 | 267 | 6 |
| 2 | 2 | 65 | 85 | 4,624 | 55,845 | 146 |
| 3 | 1 | 328 | 571 | 26,732 | 326,619 | 864 |

It also computes the Hessian blocks of §4, the two rational
specializations of §6 and the dilation counts 0 through 8 of §3. For §7
it compares every power of z separately, for active and inactive
vertices, with the marked Euler sum. It checks all the one-vertex cases
above and both two-vertex graphs of §4, with the first vertex
distinguished. For one internal arrow it checks 21,629 groups and for two
it checks 49,201. In each graph there are 355 distinct pairs of residual
capacities and internal flow. The independent route count splits each
boundary total between the two vertices and distributes the internal
flow over the allowed arrows.

The output recorded with this note on 13 December 2026 agrees with a run
on 14 December 2026, which took under two seconds. These are finite checks of
the identities, independent of the written proofs. The script computes
neither a resolution of $\mathrm{TC}_T$ nor a positivity certificate for
the pairing.
