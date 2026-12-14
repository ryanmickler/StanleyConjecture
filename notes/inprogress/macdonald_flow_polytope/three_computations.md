# Three ways to compute a Macdonald pairing

**14 December 2026.** For a triple $T=(\mu,\nu;\lambda)$ of partitions
the integral Macdonald pairing $G_T$ can be computed in three ways: with
Macdonald difference operators, as a signed sum over the lattice points
of a flow polytope, and as the K-polynomial of the tangent cone of the
union correspondence. This note defines the three computations, states
the identities between them and follows the staircase triple
$T_\star:=((2,1),(2,1);(3,2,1))$ through each of them. Section 1
defines the cleared numerator $𝒩_s(T)$, the factors $E_s$, $D_T$ and
$m_\mu$, and the K-polynomials $K_{V_T}$ and $K_{𝒱_s}$ used below. The
status of each claim is as follows.

- **Operators and polytope.** The identity $`G_T=E_s\,𝒩_s(T)`$ of §1 has a
  Lean proof without admissions:
  [`MacdonaldFlow.macPair_eq_endpointFactor_mul_latticeSum`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean)
  for nonempty μ, $|\lambda|=|\mu|+|\nu|$ and $\nu\subseteq\lambda$, and
  [`MacdonaldFlow.macPair_eq_flowPairing`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean)
  for every triple.
- **Operators and cone.** The identity $`G_T=D_T\,K_{V_T}(\mathrm{TC}_T)`$
  of §1 is Claim K. Its Lean form is
  [`MacdonaldFlow.macPair_eq_claimKFactor_mul_corrRestrK`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean),
  proved from [`UnionCorr.unionMacAll`](../../../StanleyConj/UnionFKTheorem.lean).
  Its only admissions are two cited theorems of Haiman,
  [`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`](../../../StanleyConj/UnionProcesiFreeOpen.lean)
  and [`UnionCorr.haiman2001_theorem_2_monomial_fibre`](../../../StanleyConj/UnionFKHaimanCited.lean).
- **Polytope and cone.** The ambient theorem
  $`𝒩_s(T)=m_\mu\,K_{𝒱_s}(\mathrm{TC}_T)`$ of §1 has a written proof in
  [the ambient theorem note](ambient_theorem.md), §§1–4. Lean proves it
  for nonempty inputs and positive Littlewood–Richardson coefficient in
  [`MacdonaldFlow.Cone.ambientSpaceTheorem_holds`](../../../StanleyConj/MacdonaldFlowAmbient.lean)
  and, together with the other two identities in one presentation, in
  [`MacdonaldFlow.Cone.threeEqualities_exists`](../../../StanleyConj/MacdonaldFlowAmbient.lean).
  These proofs use Claim K and therefore the two Haiman inputs.
- **The staircase triple (§6).** The two sides of the ambient theorem
  agree as Laurent polynomials in five variables, by an exact computation
  with [`checks/check_flow_tangent_cone.py`](../../../checks/check_flow_tangent_cone.py).
- **Wall restrictions.** On either wall the lattice sum is the window
  product times a residual, for arbitrary word coefficients. Lean proof
  without admissions,
  [`MacdonaldFlow.Wall.latticeSum_factorization`](../../../StanleyConj/MacdonaldFlowLatticeWalls.lean).
  The same factorization of $`m_\mu K_{𝒱_s}`$ on Schur support,
  [`MacdonaldFlow.Wall.coneK_factorization`](../../../StanleyConj/MacdonaldFlowLatticeWalls.lean),
  uses Claim K ([the Lean note](lean_formalization.md#from-edges-to-shifts)).
- **Complexes on lattice flags (§4).** Written proof,
  [lattice flags, Theorem 1](lattice_flags.md#2-a-complex-and-its-k-polynomial).
- **Flags of the skew module (§5).** Written proofs in
  [skew module flags](skew_module_flags.md), §§2–5. Lean proves the
  bijection between torus-fixed flags and Pieri chains,
  [`MacdonaldFlow.SkewFlag.pieriEquivFixedFlag`](../../../StanleyConj/MacdonaldFlowFlags.lean),
  and the square count,
  [`MacdonaldFlow.SkewFlag.card_betaEntries`](../../../StanleyConj/MacdonaldFlowFlags.lean).
- **Free resolutions (§7).** For first input $(2,1^{k-2})$ there is a
  written proof with exact checks in [the hook resolution](hook_resolution.md).
  For nonempty inputs with positive ordinary Littlewood–Richardson
  coefficient, [stabilization](stabilization.md) gives a written proof of
  [`MacdonaldFlow.Cone.FlowResolutionConjecture`](../../../StanleyConj/MacdonaldFlowCone.lean)
  allowing identity pairs, that is, direct summands consisting of two
  free generators of equal shift in adjacent homological degrees, with
  the identity as differential. The Lean argument still requires
  `MacdonaldFlow.Cone.GradedResolutionTheorem` and
  `MacdonaldFlow.Cone.FreeDiagramFormula`.

The diagram shows the three computations and the identity on each edge.

```text
                             ALGEBRAIC
                         Macdonald pairing
                                G_T
                              ↗     ↖
                            ↗         ↖
              Endpoint factor E_s      Claim K
                        ↗                 ↖
                      ↗                     ↖
         COMBINATORIAL                         GEOMETRIC
       Signed lattice sum  ──────────────▶  K-polynomial of
       over the polytope   Ambient theorem  the union tangent cone
```

For $T_\star$ the flow polytope has 26,732 lattice points, and the
geometric computation uses the affine cone over the Grassmannian of
three-dimensional subspaces of $ℂ^6$.

## 1. What each side computes

Partitions are written in row notation and drawn in French notation:
the longest row is at the bottom, rows are counted upwards, the arm of
a cell counts the cells to its right and the leg counts the cells above
it. For a partition ρ write $\rho'$ for its transpose, so that
$\rho'_1$ and $\rho'_2$ are the heights of its first two columns. For a
triple $T=(\mu,\nu;\lambda)$ put $k:=|\mu|$ and $N:=|\lambda|$. Unless
stated otherwise, both inputs are nonempty, $\nu\subseteq\lambda$ and
$N=k+|\nu|$.

Let $J_\rho$ be the integral form of the Macdonald symmetric function
and $\langle\cdot,\cdot\rangle_{q,t}$ the Macdonald scalar product
(Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., 1995,
VI (8.3) and VI (1.5)). The **integral Macdonald pairing** of T is

$$ G_T:=\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}. $$

Put $u:=t^{-1}$. The torus $(ℂ^\times)^2$ acts on the plane $ℂ^2$ with
the two characters q and u. For a partition ρ let $a(\rho)$ be the sum
of the arm lengths of its cells and $b(\rho)$ the sum of the leg lengths
plus $|\rho|$. In Macdonald's notation $a(\rho)=n(\rho')$ and
$b(\rho)=n(\rho)+|\rho|$.

A column of λ is **growing** if it is longer in λ than in ν. Let n be
the number of growing columns, $h_i$ the number of cells that λ adds to
growing column i, and $h:=(h_i)$. The **capacity** is $s:=\mu'_2$.

**The combinatorial side.** Section 2 defines the flow polytope
$𝒫_{n,R,s}$ and the **cleared numerator** $𝒩_s(T)$, the signed sum of
weights over its lattice points evaluated at monomials in q and u
determined by ν and λ (Lean
[`MacdonaldFlow.clearedNumerator`](../../../StanleyConj/MacdonaldFlowCone.lean)).
The **endpoint factor** is $`E_s:=(B/A)\,C_{h,s}`$, where B is the
reversed-hook product of ν and λ, A is the interaction between pairs of
growing columns and $C_{h,s}$ is the endpoint correction, which depends
on h and s. The [ambient theorem note, §4](ambient_theorem.md#4-the-exact-endpoint-identity)
gives the three factors as products of binomials in q and u (Lean
[`MacdonaldFlow.endpointFactor`](../../../StanleyConj/MacdonaldFlowWeights.lean)).
The operator calculation gives

```math
G_T=E_s\,𝒩_s(T).
```

This identity holds without any positivity of the Littlewood–Richardson
coefficient.

**The geometric side.** Write $H_m$ for the Hilbert scheme of m points
in $ℂ^2$. The **union correspondence**
$𝔏\subset H_k\times H_{|\nu|}\times H_N$ is the closure of the graph of
the map sending two subschemes with disjoint supports to their union
(see [the guide](../../../HIGHLIGHTS.md#the-geometry-the-union-correspondence)).
The monomial ideals $I_\mu$, $I_\nu$ and $I_\lambda$ give a torus-fixed
point $I_T$ of the product. Let $V_T$ be the tangent space of the
product at $I_T$ and $\mathrm{TC}_T\subset V_T$ the scheme-theoretic
tangent cone of $𝔏$ at $I_T$. For a torus-invariant cone Y in a
representation V, $K_V(Y)$ denotes its K-polynomial (§3), evaluated at
the characters q and u. Put

$$ D_T:=(-1)^N q^{a(\mu)+a(\nu)}t^{b(\lambda)}. $$

**Claim K** is the identity

```math
G_T=D_T\,K_{V_T}(\mathrm{TC}_T)
```

when $I_T$ lies on $𝔏$. Off $𝔏$ the cone is empty and $G_T=0$. See
[the derivation of Claim K](../../grojnowski_union/k_theoretic_union_theorem.md#from-the-theorem-to-claim-k)
for the sign and the two powers.

The triple has **ordinary Schur support** if the ordinary
Littlewood–Richardson coefficient $c^\lambda_{\mu\nu}$ is positive (Lean
[`MacdonaldFlow.SchurSupported`](../../../StanleyConj/MacdonaldFlowCone.lean)).
Then $I_T$ lies on $𝔏$. Indeed the value of $G_T$ at $q=t=0$ is
$c^\lambda_{\mu\nu}$, so $G_T\ne0$. Off $𝔏$ the cone is empty, its
K-polynomial is zero, and the Lean form of Claim K, which holds for
every triple, would give $G_T=0$ (Lean
[`MacdonaldFlow.Cone.Generators.on_union`](../../../StanleyConj/MacdonaldFlowGeneratorFramedBound.lean)).

**The third identity.** The [ambient theorem](ambient_theorem.md#1-the-two-formulas-and-the-result)
embeds the same cone $`\mathrm{TC}_T`$ in a second representation $`𝒱_s`$
of dimension $`2N+k+n^2s`$, defined in (6) of that note. With
$`m_\mu:=q^{a(\mu)}t^{k(k+1)/2}`$ it proves, for nonempty inputs on
ordinary Schur support,

```math
𝒩_s(T)=m_\mu\,K_{𝒱_s}(\mathrm{TC}_T).
```

Passing from $V_T$ to $𝒱_s$ removes some linear equations of the cone
and adds others. Section 3 describes the effect on the K-polynomial.

**The Lean formulation.** The [Lean note](lean_formalization.md) proves the
three identities with the following steps.

- The change of ambient space is proved for every graded presentation
  of the cone in $𝒱_s$, at matching sizes.
- On ordinary Schur support with $k > 0$, the endpoint identity, (8)
  of the [ambient theorem note](ambient_theorem.md), follows from the
  torus weights of $𝒱_s$ alone. It relates the factors $D_T$, $E_s$
  and $m_\mu$ through Euler factors of the ambient weights.
- The [cleared shift sum](lean_formalization.md#the-strip-shift-and-the-cone)
  gives both the pairing and the cone formula in any such presentation.
- The [edge calculation](lean_formalization.md#from-edges-to-shifts) shows
  that $𝒩_s(T)$ equals the shift sum, before the endpoint factor is
  restored.
- For two nonempty inputs on ordinary Schur support,
  [the presentation proof](lean_formalization.md#constructing-the-presentation)
  constructs the graded embedding in $𝒱_s$. After a frame is added,
  the relation $xy^s\in I_\mu$ bounds the number of degree-one
  generators of each weight by the number of direct slots (§2) and
  of other chart coordinates of that weight.

## 2. Where the polytope comes from

The flow network depends on three integers.

| Parameter | What it counts | For $T_\star$ |
|---|---|---:|
| n | Growing columns of λ | 3 |
| $R:=k-\mu'_1$ | Cells of μ outside its first column | 1 |
| $s:=\mu'_2$ | Cells in the second column of μ | 1 |

Solving the vertical Pieri rule for the first column of μ writes
$(-1)^kJ_\mu$ as a linear combination of the products
$`e_{k-|\kappa|}\,g_\kappa`$, where κ runs over the partitions with at
most R cells and at most s rows (Lean
[`MacdonaldFlow.input_expansion`](../../../StanleyConj/MacdonaldFlowInput.lean)).
Here $e_r$ is the elementary symmetric function and $g_\kappa$ is the
product of Macdonald's functions $g_{\kappa_1},g_{\kappa_2},\ldots$
(Macdonald, VI (2.8), p. 311). The rows of κ give the blocks of a
difference-operator word, and the factor $e_{k-|\kappa|}$ gives a final
vertical strip. This is the **first-column expansion**.

A **physical cell** is a cell of one of the diagrams ν and λ. A
**direct slot** is a triple $(i,j,p)$ of a sink i, a source j and a
level $0\le p < s$. Both index sets of sources and sinks are the
growing columns. For $T_\star$ the three cells of λ/ν are isolated
corners.

```text
       Physical diagram                 Direct slots at level 0
       o: cell of ν                       sources
       +: cell of λ/ν                  X₁   X₂   X₃
           ┌───┐                       ┌────┬────┬────┐
           │ + │                    Z₁ │ 11 │ 12 │ 13 │
           ├───┼───┐                   ├────┼────┼────┤
           │ o │ + │                Z₂ │ 21 │ 22 │ 23 │
           ├───┼───┼───┐               ├────┼────┼────┤
           │ o │ o │ + │            Z₃ │ 31 │ 32 │ 33 │
           └───┴───┴───┘               └────┴────┴────┘

           3 cells of λ/ν                 9 direct slots
```

The network has n sources $X_1,\ldots,X_n$, n sinks $Z_1,\ldots,Z_n$
and R intermediate vertices in a fixed order. Its forward edges are the
**boundary edges**, from each source to each intermediate vertex and
from each intermediate vertex to each sink, two **internal edges** from
each intermediate vertex to each later one, and the **direct edges**
from each source to each sink, one for each level. At one intermediate
vertex the two kinds of route look like this.

```text
              Through the vertex                Direct

             X₁ ──╲       ╱──▶ Z₁            X₁ ──▶ Z₁, Z₂, Z₃
                   ╲     ╱
             X₂ ────▶ ● ────▶ Z₂            X₂ ──▶ Z₁, Z₂, Z₃
                   ╱     ╲
             X₃ ──╱       ╲──▶ Z₃            X₃ ──▶ Z₁, Z₂, Z₃
```

The two internal edges from a vertex a to a later vertex b have types
A and B (Lean
[`MacdonaldFlow.Internal`](../../../StanleyConj/MacdonaldFlowPolytope.lean)).
A word κ of the first-column expansion groups the first $|\kappa|$
intermediate vertices into consecutive blocks of sizes
$\kappa_1,\kappa_2,\ldots$. Its weight is zero if any later vertex has
positive throughput. Among the covered vertices, type A edges are
allowed between any two in increasing order. A used type B edge within
one block gives weight zero. Otherwise the word weight is the product
of the edge and block weights
([`MacdonaldFlow.wordWeight`](../../../StanleyConj/MacdonaldFlowWeights.lean)).
This lets one graph serve every word, as in `bdd_kernel_flows.md`,
commit `fd31fdf`, §1, after Theorem 1.

For example, the empty word permits only direct edges. A path sending
one unit through a single intermediate vertex would get $(1-t/q)^2$
from its two boundary edges. The word assigns it zero because the
vertex lies outside every block.

A **flow** puts a nonnegative amount on each forward edge, subject to
the following conditions.

1. At every intermediate vertex, the inflow equals the outflow.
2. Each direct edge has capacity one. There are s direct edges for
   each source-sink pair, one for each level.
3. Let $c_j$ be the total amount leaving source j and $r_i$ the total
   arriving at sink i. These **margins** must be the column and row sums
   of an n by n table with entries between zero and s.

The table in condition 3 is a **return table**. Sending its entries
back from each sink to each source gives a circulation on the graph
with return edges. The amount on each forward edge is at most the
total return capacity $n^2s$ (Lean
[`MacdonaldFlow.forward_le`](../../../StanleyConj/MacdonaldFlowPolytope.lean)),
so the flows form a polytope. The **flow polytope** $𝒫_{n,R,s}$ is its
image in the space $ℝ^ℰ$ of forward edges ℰ, forgetting the return
edges. An integral point of $𝒫_{n,R,s}$ admits an integral return
table, and it counts **once** in the sums below, whatever the number of
return tables. The
[polytope construction](../../../StanleyConj/MacdonaldFlowPolytope.lean)
and the [cut criterion](../../../StanleyConj/MacdonaldFlowCuts.lean)
prove this projection and its integrality in Lean.

Each lattice point F has a signed edge and block weight $W_\mu(F)$ (Lean
[`MacdonaldFlow.signedWeight`](../../../StanleyConj/MacdonaldFlowWeights.lean))
and sink and source margins $r(F)$ and $c(F)$. The cleared numerator is

```math
𝒩_s(T)=
\sum_{F\in𝒫_{n,R,s}\cap ℤ^{ℰ}}
 W_\mu(F)\,Z^{r(F)} X^{c(F)}.
```

The node symbols $X_j$ and $Z_i$ are independent variables while the
polynomial is computed. The **physical nodes** are their values at the
diagrams. Index the growing columns by their zero-based column numbers
j and i in λ, keeping any gaps. With $`L_j:=\lambda'_{j+1}`$ and
$`V_i:=\nu'_{i+1}`$, set

$$ X_j=q^{-j}u^{-L_j},\qquad Z_i=q^{1+i}u^{1+V_i}. $$

The subscripts 1, 2, 3 in the figures enumerate the growing columns.
With $q$ and $t$ independent, we can substitute the physical nodes
term by term in this finite sum. The coefficient $W_\mu(F)$ is
independent of the nodes, and its multiplier is a monomial with
nonnegative exponents
([`MacdonaldFlow.physicalSummand`](../../../StanleyConj/MacdonaldFlowCone.lean)).
The unbounded kernel of §4 can have a pole on a physical wall. Multiply
that kernel by the clearing factor $Δ_{n,s}$ before substituting.

A separate specialization of the parameters can give a pole in a
single routing. In the [square example](one_vertex_resolution.md#9-the-flow-resolution-conjecture),
multiplying the four summands by $1+t/q$ before setting $q=2$ and
$t=-2$ gives −1260, −1260, 2520 and 0. The simple poles cancel in
the sum over this fibre.

The sum can be grouped in two ways with different algebraic meanings.
Fixing the margins of the routes through intermediate vertices, the
direct masks give a cubical resolution. Fixing the total margins, a
direct edge can be replaced by a path through a chosen vertex, which
gives a generalized chessboard complex. See
[flow polytopes and positivity](flow_polytopes_and_positivity.md),
§§5–7, for the two rings, the signed formula and its limits.

For a vertical strip λ/ν with three growing columns of heights at least
two and first input $(2,2,1^{k-4})$ of size k, the
[capacity-two resolution](chessboard_resolution.md) relates the two
levels to Plücker averages and divided differences. The tangent cone
in its original coordinates requires 21 collision quadrics in addition
to the 35 Plücker equations and their 35 derivatives.

For first input $(2,1^k)$, the
[hook polytope and Mickler's lattice sum](hook_triangulation.md)
identify the positive tangent cone of the bounded region at zero and
give a sign-reversing involution. It expresses the full cleared
numerator by one triangulation of Mickler's cone, including both terms
at zero through flow. The same sum computes the K-polynomial in the
ambient theorem under its support hypotheses.

**Precedents.** The note `bdd_flow_precedents.md`, §§1–5, on the
unpushed branch `codex/bdd-circular-lattice` (commit `18994f9`),
compares the construction with earlier formulas. Its conclusions are
as follows.

- Schlosser, *Explicit computation of the q,t-Littlewood–Richardson
  coefficients*, author's nine-page version, Theorems 3.2–3.4 and
  (3.1)–(3.5), pp. 5–8, expands one input into one-row factors and
  iterates the Pieri rule. The two arrays of (3.2), before the last row
  is eliminated, can be read as flows on an acyclic network. This
  reading is ours. In it the parts of the three partitions enter the
  balance conditions, so each triple has its own polytope. In
  $𝒫_{n,R,s}$ all triples with the same n, R and s use one polytope,
  and the margin monomial and the endpoint factor are separate from the
  input weights.
- Fulkerson, *A network-flow feasibility theorem and combinatorial
  applications*, Canad. J. Math. 11 (1959), end of §3 and §4,
  Theorem 3, pp. 445–446, treats integral feasibility of capacitated
  bipartite networks with prescribed intervals for the margins. Here
  each interval is a single value.
- The combined weight of the two internal edges between vertices of
  different blocks is the local factor for positive flow of Liu,
  Mészáros and Morales, *Flow polytopes and the space of diagonal
  harmonics*, arXiv:1610.08370v1, §2.1, (2.1) and the next display,
  p. 5, up to an overall power. The graph, the block weights and the
  endpoint data differ.

The search covered web and arXiv results on Macdonald and Jack
structure constants, weighted honeycombs, difference operators and
Macdonald processes, Tesler matrices, triangulations of flow polytopes
and tables with bounded margins. It found no source for the
combination of one polytope for fixed n, R and s, the signed weights,
the margin monomial and the separate endpoint factor. It did not
cover unpublished work, and no priority is claimed. The citations in
this paragraph are those of that note and were not checked again here.

## 3. Where K-theory enters

Let Y be a torus-invariant affine cone in a representation V of the
torus, and let S be the polynomial ring of V. Take an equivariant
graded free resolution of the coordinate ring of Y,

```math
0\longrightarrow F_m\longrightarrow\cdots\longrightarrow
 F_1\longrightarrow F_0\longrightarrow ℂ[Y]\longrightarrow0.
```

The **K-polynomial** is the alternating sum of the characters of the
free generators. With ℂ the residue field at the origin,

$$ K_V(Y)=\sum_i(-1)^i\mathrm{ch}(F_i\otimes_S ℂ). $$

For one regular equation of weight w there is one free generator of weight 1
in degree zero and one of weight w in degree one, and the K-polynomial
is $1-w$. For two equations forming a regular sequence, the Koszul
resolution has the following generators.

```text
      degree 2             degree 1              degree 0

                            ┌─ w₁ ─┐
        w₁w₂ ──────────────▶│      │──────────────▶ 1
                            └─ w₂ ─┘

         plus                minus                 plus
```

The K-polynomial is $1-w_1-w_2+w_1w_2$. In particular, adding to V a
coordinate of weight w and setting it equal to zero multiplies the
K-polynomial by $1-w$.

The direct edges give this expansion. The clearing factor of the
Macdonald kernel is

$$ Δ_{n,s}:=\prod_{i,j}\prod_{p=0}^{s-1}(1-u^p Z_i X_j). $$

The direct slot $(i,j,p)$ has weight $w=u^p Z_i X_j$, and its direct
edge has two possible values.

| Direct edge | Exterior algebra | Signed contribution |
|---|---|---:|
| Empty | Omit the generator | 1 |
| Occupied | Include the generator | $-w$ |

In the [lattice flag construction](lattice_flags.md#2-a-complex-and-its-k-polynomial)
these are the Koszul generators of the graph equations. The **direct
mask** of a flow is the set P of occupied direct slots. It raises the
homological degree by $|P|$.

The same picture describes the projection of the polytope to its
margins. A set of occupied slots gives a table of counts between zero
and s, and every such table occurs. The row and column sums of the
table are the exponents of the Z and X variables. Conversely every
feasible pair of margins comes from such a table. Thus the margin
polytope is the convex hull of the weights of this exterior algebra,
recorded by their row and column exponents. The full flow polytope also
records the routes through the intermediate vertices for each weight.

## 4. What the intermediate vertices compute

An **elementary word** $d=(d_1,\ldots,d_\ell)$ stands for the product
of the elementary Macdonald difference operators of degrees
$d_1,\ldots,d_\ell$. For a word κ of §2, d is the list of rows of κ,
the sizes of its blocks. Write $ℋ_n[d]$ for its kernel in n source and n
sink variables, defined in (5)–(6) of the note `bdd_triple_kernel.md`,
§3, on the unpushed branch `codex/bdd-circular-lattice` (commit
`f8eca6e`). The cleared kernel is

$$ N_{n,s}[d]:=Δ_{n,s}ℋ_n[d]. $$

The geometry behind $ℋ_n[d]$ is a tower of Grassmannians. Starting with
$L_0:=ℂ[[y]]^n$, choose lattices

```math
L_0\supset L_1\supset\cdots\supset L_\ell,\qquad
yL_{a-1}\subset L_a,\qquad \dim(L_{a-1}/L_a)=d_a .
```

Each step chooses a quotient of dimension $d_a$ of an n-dimensional
space. Over the tower take the bundle of matrices A that vanish on the
last lattice. Pair A with a matrix B by the coefficient of $y^{s-1}$
in the trace of AB, computed modulo $y^s$. Take the Koszul complexes
of the graph equations and of the derivatives of this pairing along
the bundle. Theorem 1 of the [lattice flag note](lattice_flags.md#2-a-complex-and-its-k-polynomial)
computes $N_{n,s}[d]$ as the equivariant Euler characteristic of the
resulting complex, times an explicit monomial that records a
determinant twist and a sign.

One local factor gives the weights of the boundary edges (§2). Put
$z:=t/q$. A symmetric algebra on a
coordinate of weight w contributes $1/(1-w)$, and an exterior generator
with the twist z contributes $1-zw$. Together

```math
Ω(w):=\frac{1-zw}{1-w}
         =1+(1-z)w+(1-z)w^2+(1-z)w^3+\cdots.
```

These are the coefficients on the boundary edges: amount zero has
weight 1 and every positive amount has weight $1-z$. In the
product of these series, the exponent of the variable of an
intermediate vertex is its inflow minus its outflow. Taking the
constant term in that variable imposes conservation.

**Two points with the same margins.** For $T_\star$, send one unit
from the first source to the second sink. Two lattice points have these
margins.

```text
           X₁ ─────────────────────▶ Z₂     one direct slot

           X₁ ─────────▶ ● ────────▶ Z₂     two edges through the vertex
```

Both have monomial $Z_2X_1$. Take the one-vertex term $Δ_{3,1}S_{3,1}$
of the [one-vertex resolution, §2](one_vertex_resolution.md#2-how-this-computes-the-k-polynomial-of-the-tangent-cone),
where the series $S_{3,1}$ has constant term $1+z+z^2$. The series is
normalized so that a positive flow through the vertex on h boundary
edges has coefficient $(1-z)^{h-1}$, which is $1-z$ for two edges. The first
point contributes the constant term times the sign of the occupied slot.
The second point occupies two boundary edges and no slot. Their sum is

$$ -(1+z+z^2)+(1-z)=-2z-z^2. $$

This is a coefficient of one normalized term. The full input for
$T_\star$ also has a constant word and scalar factors. The example shows
how several lattice points contribute to one coefficient, with
cancellation.

## 5. Why the flags give another computation

The complex for a word d can be evaluated at two fixed points of the
matrix space. The comparison uses the torus of the physical nodes.

```text
                      Complex for a word d
                               │
                ┌──────────────┴──────────────┐
                │                             │
           At the origin              At the physical pair
                │                             │
       Graph exterior powers             Flags in the
       and differential forms             skew module
                │                             │
         Internal routings             Fixed flags and
         and direct masks               Pieri chains
                │                             │
                └──────────────┬──────────────┘
                               │
                    Same equivariant Euler
                      characteristic
```

A finite equivariant free complex has the same alternating character
of its generators at either fixed point. Its differentials and its
homology at the two points can differ. For this reason the two sides
can use different index sets.

At the physical pair take the **skew module** $W:=I_\nu/I_\lambda$,
with basis the cells of λ/ν. Multiplication by x moves a cell one step
right and multiplication by y one step up. A step leaving λ/ν gives
zero. The [critical scheme theorem](skew_module_flags.md#2-the-critical-scheme-of-an-arbitrary-word)
(Theorem 1 there, a written proof) identifies the ordinary zero scheme
of the graph and critical equations, specialized at the physical pair,
with the scheme of flags

```math
0=H_0\subset H_1\subset\cdots\subset H_\ell\subseteq W,
\qquad \dim(H_i/H_{i-1})=d_i,
\qquad x H_i\subseteq H_i,\quad y H_i\subseteq H_{i-1},
\quad x W\subseteq H_\ell .
```

The torus-fixed flags are flags of coordinate submodules. Taking
complements gives exactly the Pieri chains from ν to λ (Lean
[`MacdonaldFlow.SkewFlag.pieriEquivFixedFlag`](../../../StanleyConj/MacdonaldFlowFlags.lean)).
No bijection between individual routings and these chains is
asserted. The scheme can have an embedded point at a single fixed flag,
as in [the two-chain example](skew_module_flags.md#two-chains-and-an-embedded-point).

For words of total size k, a related complex on the cotangent bundle
of a partial flag variety accounts for the two-by-two squares in
λ/ν. Each square gives exactly one exterior generator of weight one
(Lean [`MacdonaldFlow.SkewFlag.card_betaEntries`](../../../StanleyConj/MacdonaldFlowFlags.lean)
proves that these generators and the squares are equal in number). Let
c be the number of squares and $P_d(z)$ the
generating polynomial of the homology of that complex, where z is now
a homological variable and not $t/q$. Take the coefficient
$[v^c]P_d(-1+v)$ before restoring the factors in
[Theorem 5](skew_module_flags.md#the-pairing). That formula uses words
of total size k. The first-column polytope of §2 instead allows a final
vertical strip.

Table 1 lists the corresponding objects in the three computations of
§§2–5.

| Algebraic | Combinatorial | Geometric |
|---|---|---|
| An elementary word | Consecutive blocks of intermediate vertices | Dimensions of the successive quotients of a flag |
| The clearing factor $Δ_{n,s}$ | A direct mask | Exterior powers of the graph equations |
| A constant term in an intermediate variable | Conservation at an intermediate vertex | Equal exponents of a character |
| A monomial in the nodes | The sink and source margins | A torus weight |
| A sequence of shifts with nonzero term at the physical nodes | A Pieri chain from ν to λ | A torus-fixed flag of submodules of W |
| The cleared numerator | The signed sum over the polytope | $m_\mu$ times the K-polynomial in $𝒱_s$ |

The fixed flags occur only after specialization to the physical nodes.
Before specialization, many flows can contribute to one coefficient, as
in §4.

## 6. The three corners and the Grassmannian

For $T_\star$ both multiplications on W are zero, since the three cells
of λ/ν are isolated. The first-column input is a linear combination of
the word $e_1$ and the empty word. For the word $e_1$ a flag is a line
in W. These lines form a projective plane with three torus-fixed points.

On the geometric side the tangent cone is the affine cone over
$\mathrm{Gr}(3,6)$ in its Plücker embedding, times two free coordinates.
In the original ambient space $V_{T_\star}$ two further coordinates, of
weights q and u, are set equal to zero. Thus

```math
\begin{aligned}
K_{V_{T_\star}}(\mathrm{TC}_{T_\star})&=(1-q)(1-u)\,K_{\mathrm{Gr}(3,6)},
\\ 𝒩_1(T_\star)&=q t^6 (1-q)(1-u)\,K_{\mathrm{Gr}(3,6)},
\\ G_{T_\star}&=q t^4\,𝒩_1(T_\star),
\end{aligned}
```

where $K_{\mathrm{Gr}(3,6)}$ is the K-polynomial of the Plücker cone in
the twenty Plücker coordinates, with the torus weights given in
[the ambient theorem note, §6](ambient_theorem.md#6-three-corners-and-the-plücker-cone).
The two sides are computed independently, as follows.

```text
     COMBINATORIAL                             GEOMETRIC

     26,732 lattice points                     20 Plücker coordinates
                │                                         │
          Group by margins                         Straighten products
                │                                         │
        328 margin pairs                            Standard monomials
                │                                         │
          Sum signed weights                       Take K-numerator
                │                                         │
                └──────────────────┬──────────────────────┘
                                   │
                      865 matching Laurent terms
                        after the stated factors
```

The check keeps three independent weights for the three corners as
well as q and u. At $(q,t)=(2,3)$ it gives

$$ 𝒩_1(T_\star)=11118272/27,\qquad G_{T_\star}=66709632. $$

To reproduce the comparison, run from the repository root

```sh
PYTHONPATH=checks python3 -B -c 'import check_flow_tangent_cone as c; c.check_example()'
```

The flow polytope has dimension 14, its margin image has dimension five
and the union tangent cone has dimension twelve. The agreement is an
identity of characters. It does not identify these spaces or give a
toric degeneration.

## 7. When does the polytope give a resolution?

To pass from a signed character to a resolution one needs free
generators in each homological degree and polynomial maps between them
that compose to zero and are exact, with cokernel of $F_1\to F_0$ the
coordinate ring of the actual cone.

For the family $\mu=(2,1^{k-2})$ the [hook resolution](hook_resolution.md)
gives a written construction. For a vertical strip in four or more
growing columns it uses a filtration of the nonreduced cone ring with
three pieces.

```text
             One-vertex resolution of the rank-one conormal
                                      │
                         Extend by the determinant layer
                                      │
                         Extend by the pivot ideal
                                      │
                     Resolve the matrix tangent cone
                                      │
                       Add the linear normal equations
                                      │
                         Resolve the union tangent cone
```

The two added layers have Koszul resolutions. Their extension maps
recover a square-zero class that is lost on passing to the reduced
support. For three columns the two pivots form a regular sequence
instead. The two smooth cases use linear Koszul resolutions, with extra
identity pairs where needed to keep the grading on the flow labels.
For nonempty second input, [§7 of the hook proof](hook_resolution.md#7-shortening-the-complex)
shows that the cone is Cohen–Macaulay. Cancellation gives a minimal
resolution of length $n^2+k$ in $𝒱_1$ and can remove labels.

For any two nonempty inputs with positive ordinary Littlewood–Richardson
coefficient, [stabilization](stabilization.md) starts from an ordinary
graded resolution. Adding identity pairs realizes the
prescribed alternating character for each direct mask and pair of
total margins. A differential can connect
arbitrary labels. It remains open in general how to construct the
differentials from the geometry of several intermediate vertices. In particular, the change of basis in the first
input gives signed characters but no maps between the complexes of
different words. The [Plücker formalization](plucker_resolution.md)
records the Lean results for $T_\star$. A Lean proof of the hook
resolution is open.
