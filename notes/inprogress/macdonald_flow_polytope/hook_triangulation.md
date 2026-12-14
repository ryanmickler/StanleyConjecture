# The full hook polytope and Mickler's lattice sum

**14 December 2026. Lean proofs.** Let the first input be
$\mu=(2,1^k)$ of size $k+2$. The [hook resolution](hook_resolution.md)
uses k for the size instead. Let n be the number of growing columns
of $\lambda/\nu$. The full flow polytope has one intermediate vertex
and one direct slot per ordered pair of growing columns. Its positive
tangent cone at the origin is a product of an orthant and Mickler's
cone (§1). A sign-reversing involution converts the **whole** signed
sum on the bounded polytope into a sum over the open faces of **any one**
triangulation of Mickler's cone.

For a fixed Macdonald family and $\nu\subseteq\lambda$ of the prescribed
skew size, the face sum computes the Macdonald pairing after multiplication
by the endpoint factor. For nonempty second input and positive ordinary
Littlewood–Richardson coefficient, the same sum computes the ambient
K-polynomial up to a monomial. The last identification uses Claim K and
its two cited Haiman inputs (§6). Section 8 deduces the Jack forms of
the face expansion and of `thm:gwallsub` from the lattice identities
by a degeneration.

**Source.** Mickler, *Macdonald Littlewood–Richardson coefficients via
congruences*, unpublished manuscript
`hidden_structure_2/wall_factorization.tex`, version of 5 September 2026
(Git blob `01e14a87271fab179fea2e302f5acce9b64ee76a`, commit
`340f07f6`). The labels below refer to that version. The kernel, the
open-face expansion, the wall products and the pivot completion are
Mickler's. The cone of §1 is the cone over the root polytope of Kálmán
and Postnikov, as the manuscript states. We call the variables $x_e$ of
§2 *Mészáros variables*, following Mickler's draft *One decomposition
and two kernels* (`hidden_structure_2/two_kernels.tex`, August 2026).
The September manuscript calls them the variables $x_e$ (`def:kernel`).
The draft names them after the subdivision algebra of Mészáros
(*Root polytopes, triangulations, and the subdivision algebra* I and II,
Trans. Amer. Math. Soc. 363 (2011)). Its deformed triangle relation
$x_{i1}x_{0j}=x_{ij}(x_{i1}+x_{0j}+\eta)$ is Mészáros's relation with
parameter η, the marked row and column serving as the middle index.
The manuscript leaves the proof of `thm:gwallsub` as TODO, with computer
checks for n = 3, …, 6 (`rem:gwallchecks`). Section 4 proves it, and Lean
verifies the proof. The comparison with the bounded flow model, its
involution and the deduction from the all-triples pairing formula are
proved here. Lean names in this note have prefix `MacdonaldFlow.Hook`.

## 1. Which polytope occurs?

Index lattice boxes by sink i and source j. A direct table P has one
coordinate $P_{ij}$ on each direct edge. Write $m=(r,c)$ for the
incoming amounts r at the sinks and the outgoing amounts c at the
sources **through the intermediate vertex**.

```text
                       intermediate
                      ↗            ↘
                  c_j                r_i
                   ↗                  ↘
            source j ───── P_ij ─────► sink i
```

For any table A let $\partial A$ be its row and column sums, in that
order. Write E for the n by n lattice square. The possible **total**
margins form the zonotope $Z_n:=\partial[0,1]^E$. Mickler's cone,
written $\nabla_n$ in `eq:cone`, is

```math
\nabla_n:=\left\{(r,c)\in\mathbb R_{\ge 0}^{2n}:
               \sum_i r_i=\sum_j c_j\right\}.
```

Then the full polytope is

```math
\mathcal P_{n,1,1}\cong
\left\{(P,m): P\in[0,1]^E,\quad m\in\nabla_n,\quad
                      \partial P+m\in Z_n\right\}.
```

Call a table in $[0,1]^E$ a return table. The last condition says
that some return table has margins $\partial P+m$, so that it
balances the forward flow. Each integral forward flow counts once,
regardless of the number of return tables. At integral points P is a
binary mask. The same condition on totals suffices by integrality
of the circulation network.

For zero through flow the entire direct cube occurs. For zero direct
flow the allowed through margins form $Z_n$. Imposing total through
mass one in this latter face gives the root polytope
$Q_{K_{n,n}}=\Delta_{n-1}\times\Delta_{n-1}$ of the complete bipartite
graph, since the table with entries $r_i c_j$ realizes any such
margins. Mickler's manuscript cites Kálmán and Postnikov where it
defines this polytope, just before `eq:cone`.

Our reference for root polytopes is Kálmán and Postnikov, *Root
polytopes, Tutte polynomials, and a duality theorem for bipartite
graphs*, Proc. Lond. Math. Soc. 114 (2017), DOI 10.1112/plms.12015,
cited here in the numbering of arXiv:1602.04449v1. They state that
Postnikov introduced root polytopes of bipartite graphs
(*Permutohedra, associahedra, and beyond*, IMRN 2009, §12). They define
$Q_G$ as the convex hull of the vectors $\mathbf i_e+\mathbf i_v$ over
the edges $ev$ of $G$ (Definition 3.1). For a complete bipartite graph
it is a product of two simplices (Example 3.2). These notes use the
following results of their §3.

- Simplices spanned by vertices of $Q_G$ correspond to forests of $G$,
  and maximal ones to spanning trees. They cite Postnikov's Lemma 12.5.
- Lemma 3.3. For a simplex σ spanned by vertices of $Q_G$, the lattice
  points of $s\cdot\sigma$ are the combinations of its vertices with
  nonnegative integer coefficients of total $s$.
- Lemma 3.4. The simplices of two spanning trees meet in a common face
  exactly when no cycle of $G$ alternates between the two trees.
- Proposition 3.6. The facets of $Q_G$ correspond to the minimal
  directed cuts of $G$.
- Theorem 3.10. All triangulations of $Q_G$ have the same $h$-vector.

Their Theorem 1.1 identifies the interior polynomial of a hypergraph
with the reversed $h$-polynomial of any triangulation. Their Ehrhart
polynomial counts the lattice points of the dilates $s\cdot Q_G$. For
$G=K_{n,n}$ these are the lattice points of the cone over which the
sums of §2 run.
In a vertical strip the ordinary Littlewood–Richardson coefficient is
$C=n-1$, so the lattice square has side $C+1$.

| Object | Dimension for positive n |
| --- | --- |
| Bounded flow polytope | $n^2+2n-1$ |
| Mickler's cone | $2n-1$ |
| Root polytope at unit mass | $2n-2$ |

To identify the directions at zero, take any nonnegative P and any
$m\in\nabla_n$. Choose a nonnegative table T with $\partial T=m$.
Scaling P and the return table $P+T$ by the same sufficiently small
positive number puts both in the unit cube. Conversely every feasible
direction has these signs and balance. Convexity and closedness give

```math
\mathrm{Tan}^{+}_0\mathcal P_{n,1,1}
=\mathbb R_{\ge 0}^{E}\times\nabla_n.
```

This is a tangent cone of a real polytope. The scheme $\mathrm{TC}_T$
in §6 is the tangent cone of the union correspondence.

**Lean.** [Hook coordinates](../../../StanleyConj/Hook21FlowPolytope.lean)
contains `mem_polytope_assemble`, `mem_flows_assemble` and `unit_slice`.
[Dimensions](../../../StanleyConj/Hook21FlowGeometry.lean) and
[positive directions](../../../StanleyConj/Hook21FlowTangent.lean)
give `mickler2026_cone_eq_image`, `mickler2026_cone_dimension`,
`positive_tangent`, `region_affine_dimension` and
`mickler2026_rootPolytope_dimension` for Mickler's `eq:cone` and its slice.
[Pairing](../../../StanleyConj/Hook21FlowPairing.lean) contains
`triplePolytope_hook` and `growing_eq_lr_add_one`.

## 2. The cone sum in Mészáros variables

Take rank-one monomials $M_{ij}:=Z_i X_j$, with Z at sinks and X at
sources. Mickler's `def:kernel`, `def:master` and `def:etaB` use the
kernel and the variables $x_e$, which we call **Mészáros variables**
(see the source paragraph)

```math
k(x,m):=\prod_i Z_i^{r_i}\prod_j X_j^{c_j},
\qquad x_e:=\frac{\eta M_e}{1-M_e}.
```

For $v(m)$ the number of positive coordinates of m, the master sum is

```math
\Phi_n(x;\eta):=\sum_{m\in\nabla_n\cap\mathbb Z^{2n}}
       \eta^{v(m)} k(x,m).
```

A triangulation D of the cone specifies a hereditary family of faces
G of E. Every real point of the cone has a unique nonnegative table
of coefficients supported on a face, with zero coefficients omitted.
These are the coordinates in Mickler's `def:triangulation`. For integral
m the table is integral. Indeed the network integrality theorem gives
an integral table with the same margins supported inside the real
support. Closure under subfaces and uniqueness identify the two tables.

For an explicit triangulation, use chains in the product order on E.
Partition the interval of total mass twice using the two lists of
margins. Overlap lengths give a table supported on a chain. Conversely
every initial rectangle in a chain table has sum equal to the smaller
of the two cumulative margins. Otherwise positive entries in opposite
complements would cross. Taking successive differences recovers the
whole table.

Let $V(G)$ be the incident row and column vertices and $c(G)$ the
number of connected components on them. For a face, a linear relation
among the rays gives two nonnegative tables with equal margins by
separating its two signs. Uniqueness implies independence. Dually
one can prescribe arbitrary differences of vertex potentials on the
edges. The kernel consists of one constant per component. Thus

$$ |V(G)|=|G|+c(G) $$

In the open face all coefficients on G are **strictly positive**.
Its kernel sum is a product of geometric series starting at one.
The empty face contributes one at the origin. Mickler's lemma
`thm:triexpansion` follows for each D.

```math
\Phi_n(x;\eta)=\sum_{G\in D}\eta^{c(G)}\prod_{e\in G}x_e.
```

The real series theorem assumes $0\le M_e < 1$. The rational identity
works over a field when $\eta\ne0$ and no $M_e$ equals one. Equality
among triangulations uses the rank-one specialization of M. No
averaging over triangulations is involved.

**Lean.** [Open faces](../../../StanleyConj/Hook21FlowTriangulation.lean)
proves `Triangulation.mickler2026_open_face_lattice_partition`.
[Staircase](../../../StanleyConj/Hook21FlowStaircase.lean) constructs
`staircase n` for every n. The [series](../../../StanleyConj/Hook21FlowSeries.lean)
and [component proofs](../../../StanleyConj/Hook21FlowForest.lean)
include `Triangulation.mickler2026_master_sum`,
`Triangulation.mickler2026_face_independent`,
`Triangulation.mickler2026_face_components`,
`Triangulation.mickler2026_lattice_sum_eq_forest_sum` and
`Triangulation.mickler2026_master_eq_forest_sum`. The statements about
forests in `lem:forestface` are used here for triangulation faces.

**Subdivision-algebra relations.** Let b be a box with $M_b=1$. Let e
and e′ be boxes in the row and in the column of b, and let f be the
fourth corner of their rectangle. Since M has rank one,
$M_f=M_eM_{e'}$, and the Mészáros variables satisfy

```math
x_e\,x_{e'}=x_f\,(x_e+x_{e'}+\eta).
```

For a rectangle with corners (i,j), (k,l), (i,l) and (k,j),
$M_{ij}M_{kl}=M_{il}M_{kj}$, and

```math
x_{ij}\,x_{kl}\,(x_{il}+x_{kj}+\eta)=x_{il}\,x_{kj}\,(x_{ij}+x_{kl}+\eta).
```

These are `eq:mezbeta` and `eq:mezeta` of Mickler's draft *One
decomposition and two kernels* (`hidden_structure_2/two_kernels.tex`,
commit `7c8c884`, 10 August 2026). The draft identifies the first with
the relation $x_{ij}x_{jk}=x_{ik}(x_{ij}+x_{jk}+\beta)$ of Mészáros's
subdivision algebra (*Root polytopes, triangulations, and the
subdivision algebra* I and II, Trans. Amer. Math. Soc. 363, 2011), with
η in place of β. That identification was not checked against
Mészáros's papers. At η = 0 the relations hold for the Jack variables of
§8 (`eq:mezb` and `eq:mez`). For a rectangle with nonzero $t$ at its
corners, the Laplace transforms of the two triangulations of the cone
over it are equal exactly when $t_{ij}+t_{kl}=t_{il}+t_{kj}$
(`eq:fourterm`).

**Lean.** [Subdivision algebra](../../../StanleyConj/Hook21FlowSubdivisionAlgebra.lean)
proves `mickler2026_lattice_triangle_relation`,
`mickler2026_lattice_four_term_relation`,
`mickler2026_jack_triangle_relation`,
`mickler2026_jack_four_term_relation` and
`mickler2026_laplace_four_term_iff`. The proofs are direct calculations.

## 3. Cancellation in the full bounded sum

Fix D and represent the through margins of an integral flow by their
unique table T on a face. Let $A:=P+T$. Then $\partial A$ is the total
margin vector. For any weight W of the total margins and the occupied
through endpoints, consider the term

$$ (-1)^{|P|} W(\partial A,v(m)) $$

If some entry of A is at least two, choose such a box using A alone.
Flip its direct bit and adjust the through entry by the opposite unit.
The through entry stays positive, so its support and its occupied
endpoints stay fixed. The total margins and the return condition are
unchanged. The same choice of box reverses the operation and the
sign changes.

For example, at a repeated box of multiplicity two the two possibilities
for the direct and through entries are $(0,2)$ and $(1,1)$. They cancel
before any node values are substituted.

The unpaired terms have binary A. They are precisely the pairs of a
face G and a direct mask contained in its complement. Their total table
is itself a return table. For $W(b,h):=F(h)k(x,b)$, summing the masks
in the complement gives

```math
\mathcal B_F(X,Z):=
\sum_{(P,m)\in\mathcal P_{n,1,1}^{\mathbb Z}}
(-1)^{|P|} F(v(m))\,k(x,\partial P+m)
=\sum_{G\in D}F(|V(G)|)\prod_{e\in G} M_e
                           \prod_{e\notin G}(1-M_e).
```

There is no denominator here. All wall specializations are allowed.

**Lean.** [Cancellation](../../../StanleyConj/Hook21FlowCancellation.lean)
defines `partner` and proves `Triangulation.repeated_sum_zero` and
`Triangulation.sum_eq_faces`. [Mészáros variables](../../../StanleyConj/Hook21FlowMeszaros.lean)
defines `meszaros` and proves `Triangulation.bounded_eq_faces`.

## 4. The normalized factor and its walls

Write $B:=1-\eta$, which `def:gfrak` writes σ, and
$\Delta:=\prod_e(1-M_e)$. For nonzero η, Mickler's `def:gfrak`
defines the normalized factor $\mathfrak g_n$ below. We also define $\Sigma_n(h)$ below. Its value at $h=0$ is the
function written $\Lambda_n(\eta)$ in `def:gfrak`.

```math
\mathfrak g_n:=\frac{\Phi_n-B^n}{\eta},
\qquad
\Sigma_n(h):=
\begin{cases}
(1-B^n)/\eta & h=0,
\\ \eta^{h-1} & h>0.
\end{cases}
```

Off the walls, §3 gives the two identities

```math
\mathcal B_{\Sigma_n}=\Delta\,\mathfrak g_n,\qquad
\mathcal B_{\mathbf 1_{h=0}}=\Delta.
```

The second identity will account for the empty word. On a wall the
first left side defines the cleared value directly. For a box b let
$S_b$ be the union of its lattice row and column, including b. This is
Mickler's double star at b (`def:doublestar`), written $W_b$ there.
When $M_b=1$, the formula of Mickler's `thm:gwallsub` is

```math
\mathcal B_{\Sigma_n}=
\prod_{e\in S_b}(1-BM_e)
\prod_{e\notin S_b}(1-M_e).
```

The manuscript leaves its proof as TODO and records computer checks
for n = 3, …, 6 (`rem:gwallchecks`). The following proof has a Lean
version. Order the rows
and columns so that b is in the first row and last column of the
staircase. All cleared terms missing b vanish. A face through b consists
of b together with an arbitrary subset of the other boxes of its row
and column. Each additional box gives one new vertex. Summing the
choice of each box gives $1-M_e+\eta M_e=1-BM_e$. At b the factor
is η. This calculation also holds at intersections of walls.

Mickler's restriction $R_b\Phi_n$ (`def:triwall`) is the limit of
$\Phi_n/x_b$ at the wall. The face polynomial of §2 is multilinear in
the Mészáros variables, so $R_b\Phi_n$ is the coefficient of $x_b$ with
the other variables at their wall values. With all other denominators
and η nonzero this gives Mickler's `thm:wallfacttri`, including the
constant.

```math
R_b\Phi_n=\eta\prod_{e\in S_b\setminus\{b\}}(1+x_e).
```

**Lean.** [Charts](../../../StanleyConj/Hook21FlowCharts.lean) proves
`corner_chart`. [Wall products](../../../StanleyConj/Hook21FlowWall.lean)
and [pivot completion](../../../StanleyConj/Hook21FlowPivot.lean) give
`Triangulation.mickler2026_wall_factorization`,
`mickler2026_lattice_wall_factorization` and the hook ratio
`mickler2026_meszaros_hook_ratio` of `def:etaB`.

## 5. Which factor computes the pairing?

Put $B:=t/q$, $\beta:=q/t$ and $\eta:=1-B$. The first-column
expansion permits exactly the words $\varnothing$ and $(1)$. For the
common scalar and the combined coefficient put

```math
\begin{aligned}
H_k&:=(q-1)\prod_{i=1}^k(t^i-1),
\\ F_{k,n}(h)&:=H_k\left((qt^{k+1}-1)\beta^{n-1}\Sigma_n(h)
                     -(t^{k+2}-1)\mathbf 1_{h=0}\right).
\end{aligned}
```

The one-box word contributes the first term, including its value at
zero. Removing the first column of the hook leaves one box. The only
other vertical Pieri output is the column of size $k+2$. Its coefficient
gives the second term, supported entirely at zero through flow.
See Mickler, *Macdonald Littlewood–Richardson coefficients via congruences*,
unpublished manuscript `hidden_structure_2/wall_factorization_2.tex`, version of
7 December 2026 (Git blob `0c766efe5fd62ec886e7a796b6f7aebf3c27cf9e`),
`prop:doublepieri`, and
[double Pieri](../../hook_family/double_pieri.md), (2)–(3).

Let the j-th growing column be column $a_j$ of the diagram, counted
from zero. Its lengths in λ and ν are $`\lambda'_{a_j+1}`$ and
$`\nu'_{a_j+1}`$. Use
$`X_j:=t^{\lambda'_{a_j+1}}q^{-a_j}`$ and
$`Z_j:=q^{a_j+1}t^{-\nu'_{a_j+1}-1}`$, as in Lean `Xnode` and `Znode`.
For $\nu\subseteq\lambda$ and $|\lambda|-|\nu|=k+2$, let $E_1$ be the
endpoint factor and $\mathcal N_1(T)$ the cleared numerator of the
[three computations](three_computations.md). Then

```math
G_T:=\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}
    =E_1\,\mathcal N_1(T)
    =E_1\,\mathcal B_{F_{k,n}}(X,Z).
```

This includes the case $E_1=0$. The cleared expression in §3 works
even on a wall. Off the walls it becomes

```math
\mathcal N_1(T)
=H_k\Delta\left((qt^{k+1}-1)\beta^{n-1}\mathfrak g_n
                            -(t^{k+2}-1)\right).
```

For the pivot $p:=q^2t^k$, summing the growing heights gives the
identity of Mickler's `prop:dictionary` in cleared form.

$$ B^2p=B^n\prod_i M_{ii}=t^{k+2} $$

With U the chosen product of lattice hooks, Mickler's active pivot
completion in `eq:stanleydef` reads

```math
A(U):=-U\left(\mathfrak g_n(1-Bp)+B^n(1-p)
           -(B^n+B^{n-1})(1-Bp)\right).
```

The last two terms in parentheses combine to
$B^{n-1}(B^2p-1)$. Hence

```math
\mathcal N_1(T)=H_k\,\beta^{n-1} A(\Delta).
```

This comparison uses Δ, the product of the upper hooks $1-M_e$ of all
$n^2$ lattice boxes. Mickler's reference hook product $\mathsf U_n$
(`def:Un`) uses lower hooks at the conjugate monomials above the
diagonal. By `eq:UnvsUall` it is Δ times the unit
$(-1)^{\binom n2}/\prod_{i < j}M_{ij}$, so this unit multiplies the
entire pivot completion. The Lean definition of $\mathsf U_n$ is
`mixedProduct`. At any wall the column correction vanishes,
because its cleared factor Δ contains $1-M_b$. The first term then
specializes by the double-star formula in §4.

The physical Stanley
diagram involves the exterior factor, observer factor and residual
unit in addition to its active factor. The calculation above uses the
endpoint normalization and proves the lattice comparison. It does
not identify those three physical factors separately.

**Lean.** [First column](../../../StanleyConj/Hook21FlowInput.lean)
and [word weights](../../../StanleyConj/Hook21FlowWeights.lean) give
`input_hook`, `empty_word` and `oneBox_word`. The pairing and pivot
modules give `signedWeight_hook`, `macPair_eq_faces`,
`macPair_eq_latticeFactor`, `pivot_dictionary`, `pivot_completion_eq`
and `macPair_eq_active`. [Mixed product](../../../StanleyConj/Hook21FlowMixed.lean)
proves `mickler2026_mixed_lattice_product`, `macPair_eq_mixed_active`
and `bounded_hook_wall`.

## 6. The geometric interpretation and the remaining question

Suppose the second input is nonempty and the ordinary
Littlewood–Richardson coefficient is positive. The
[ambient theorem](ambient_theorem.md) gives one presentation of
the actual scheme $\mathrm{TC}_T$ that works for every D. Its
K-polynomial relative to the ambient representation satisfies

```math
\mathcal B_{F_{k,n}}(X,Z)
   =m_\mu\,K_{\mathcal V_1}(\mathrm{TC}_T),
\qquad m_\mu=q\,t^{(k+2)(k+3)/2}.
```

[Hook cone comparison](../../../StanleyConj/Hook21FlowCone.lean)
proves `faceNumerator_eq_cleared` without admissions and
`exists_presentation_faces` using
[Claim K](../../grojnowski_union/k_theoretic_union_theorem.md#from-the-theorem-to-claim-k).
The latter depends on the
cited inputs `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`
and `UnionCorr.haiman2001_theorem_2_monomial_fibre`. The polytope,
lattice, wall and pairing proofs are independent of both.

**Chain cancellation.** For a triangulation given by a maximizing
cost, defined in
[§2 of the chain cancellation note](hook_chain_cancellation.md#2-why-all-chosen-entries-can-be-used-at-once),
that note cancels the pairs of §3 simultaneously in the conormal
resolution and passes to a free resolution of the actual cone. The new
differential has correction terms through the cancelled generators.
Lean proves the matrix and homotopy statements. The geometric
construction is a written proof based on the hook resolution. For a
triangulation without a maximizing cost the question remains open.

## 7. Exact finite check

Run `python3 -B checks/check_hook_triangulation.py` at the repository
root. The [script](../../../checks/check_hook_triangulation.py)
enumerates all forward flows for n equal to 2 and 3. It verifies both
directions of the involution and compares the signed counts at each
pair of total margins and occupied endpoint count with an independent
enumeration of staircase faces and complementary masks.

| n | Forward flows | Distinct totals | Cancelled pairs | Unpaired terms |
| --- | ---: | ---: | ---: | ---: |
| 2 | 88 | 15 | 8 | 72 |
| 3 | 26,732 | 328 | 8,614 | 9,504 |

## 8. The Jack degeneration

**Statement.** Fix a field K, $z,x\in K^n$ and β ∈ K, and put
$t_{ij}:=z_i+x_j$, a matrix of tropical rank one. In Mickler's hook
dictionary (§`sec:notation`) the Jack upper hook is the limit of
$(1-M)/(1-\mathsf t)$, and the Jack lower hook is $t-\beta$ with
$\beta=\alpha-1$. This β is not the β of §5. The Jack Mészáros
variables are $x^J_e:=-\beta/t_e$, the variables of the volume case of
`def:kernel`. They satisfy $1+x^J_e=(t_e-\beta)/t_e$, the ratio of the
lower to the upper Jack hook. For a triangulation D put

```math
\mathfrak g^J_n:=n+\sum_{G}\prod_{e\in G}x^J_e,
\qquad
J_D:=n\prod_{e}t_e+\sum_{G}(-\beta)^{|G|}\prod_{e\notin G}t_e,
```

where both sums run over the nonempty faces G of D with one connected
component. The factor $\mathfrak g^J_n$ is `def:gfrak` at η = 0: there
$\Lambda_n(0)=n$, and the factor $\eta^{c(G)-1}$ removes the faces
with more than one component. When every $t_e$ is nonzero,
$`J_D=\big(\prod_e t_e\big)\,\mathfrak g^J_n`$. Lean proves two results
for all z, x and β.

- $J_D$ is the same for every triangulation D.
- If $t_b=0$ for a box b, then for every triangulation D the
  following identity holds.

```math
J_D=-\beta\prod_{e\in S_b\setminus\{b\}}(t_e-\beta)\prod_{e\notin S_b}t_e .
```

This is the Jack form of `thm:gwallsub`, with lower hooks on the double
star of b and upper hooks elsewhere. The manuscript states
`thm:gwallsub` for the lattice case only.

**Proof.** Work in the field of Laurent series in ε over K. Put
$Z_i:=1-z_i\varepsilon$, $X_j:=(1+x_j\varepsilon)^{-1}$ and
$B:=1+\beta\varepsilon$, so that $\eta=-\beta\varepsilon$. Then
$M_{ij}=Z_iX_j$ has rank one, $M_b=1$ exactly when $t_b=0$, and

```math
1-M_e=\varepsilon\,t_e\,X_j,
\qquad
1-BM_e=\varepsilon\,(t_e-\beta+\beta z_i\varepsilon)\,X_j .
```

Write $\Sigma_n(0)=\sum_{k < n}(1-\eta)^k$, which avoids dividing by
η. The cleared term of a nonempty face G (§3) is then
$\varepsilon^{n^2+c(G)-1}$ times a power series. When c(G) = 1 the
constant term of that series is the term of G in $J_D$. The cleared
term of the empty face is $\varepsilon^{n^2}$ times a power series with
constant term $n\prod_e t_e$. So the coefficient of $\varepsilon^{n^2}$ in the face
sum of §3 is $J_D$. The bounded sum does not depend on D, which gives
the first result. On the wall, §4 writes the bounded sum as

```math
\eta\prod_{e\in S_b\setminus\{b\}}(1-BM_e)\prod_{e\notin S_b}(1-M_e).
```

Its coefficient of $\varepsilon^{n^2}$ is the right side of the second
result. The degeneration argument is ours.

**Volume case.** The manuscript obtains the volume form by integrating
the kernel $e^{-\xi}$ over the cells of its fractional subdivision
(`def:volmaster`, `lem:evalvol`, `thm:volume`). Here
$\xi(r,c):=\sum_i z_ir_i+\sum_j x_jc_j$, so that $\xi(p_{ij})=t_{ij}$.
Only the full-dimensional cells contribute there, while in the lattice
form every open face contributes with a power of η. For a triangulation
every cell has weight $s_F=1$, the full-dimensional cells are the cones
of the spanning trees of $K_{n,n}$, and the volume sum $\phi_n$ of
`thm:volume` is the part of $\mathfrak g^J_n$ of degree 2n − 1 in the
variables $x^J_e$. The terms of lower degree, including the constant n,
do not occur in $\phi_n$.

Lean proves `thm:volume` for every triangulation D with n > 0 and for
real z and x with every $t_e>0$:

```math
(-\beta)^{2n-1}\int_{\nabla_n}e^{-\xi(m)}\,dm
=\sum_{T}\ \prod_{e\in T}x^J_e,
```

where T runs over the faces of D with 2n − 1 boxes. The integral is for
Lebesgue measure on the hyperplane of pairs (r,c) with equal sums,
normalized by its lattice. The proof has four steps.

1. Unimodularity. A real table that vanishes outside a face of D and
   has integral margins is integral. Adding a large integer on the face
   reduces this to the lattice partition of §2. This is the signed form
   of Lemma 3.3 of Kálmán and Postnikov.
2. Normalization. The normalized volume is the image of Lebesgue
   measure under the root matrix of the double star at (0,0), which is a
   face of the corner chart. This root matrix maps $\mathbb Z^{2n-1}$
   onto the integral points of the hyperplane, and the image of the unit
   cube has volume one. For a face T of D with 2n − 1 boxes, the root
   coordinates of T and of the double star differ by an integral matrix
   with integral inverse. Its determinant is ±1, so the root matrix of T
   also sends Lebesgue measure to the normalized volume.
3. Cells. The open cell of a face T with 2n − 1 boxes contributes
   $`\prod_{e\in T}1/t_e`$, a product of integrals over $(0,\infty)$.
   The open cell of a smaller face lies in a proper subspace and has
   volume zero.
4. Decomposition. By the definition of a triangulation, the open cells
   of the faces of D partition the cone.

Multiplying by $(-\beta)^{2n-1}$ turns each product of the $1/t_e$
into the product of the $x^J_e$. The left side does not involve D,
which gives a second proof that $\phi_n$ is the same for every
triangulation. The proofs are ours.

**Wall factorization in Mészáros variables.** Suppose that β ≠ 0,
$t_b=0$ and $t_e\ne 0$ for every box e ≠ b. Every term of $J_D$ from a
face that misses b has the factor $t_b$. So $J_D$ is
$-\beta\prod_{e\ne b}t_e$ times the coefficient of $x^J_b$ in
$\mathfrak g^J_n$. Dividing the wall identity by this factor gives

```math
\sum_{G\ni b,\ c(G)=1}\ \prod_{e\in G\setminus\{b\}}x^J_e
=\prod_{e\in S_b\setminus\{b\}}\bigl(1+x^J_e\bigr),
```

where G runs over the faces of D that contain b and have one
component. This is the Jack form of `thm:wallfacttri`. In §4 the
constant is η, and here it is 1, because the Jack lattice factor has the
weight $\eta^{c(G)-1}$ in place of $\eta^{c(G)}$.

**Triangulation independence of the coefficients.** Over an infinite
field, a polynomial in β is determined by its values. So the first
result gives, for every j > 0 and any two triangulations D and D′, the
equality of the coefficients of $\beta^j$ in $J_D$ and $J_{D'}$. That
coefficient is $(-1)^j$ times the sum of $\prod_{e\notin G}t_e$ over
the faces G with j boxes and one component. For n > 0 a face with
2n − 1 boxes meets all 2n rows and columns, because #V(G) ≤ 2n and
#V(G) = |G| + c(G) with c(G) ≥ 1. So it has one component, and with
every $t_e$ nonzero the volume sum $\phi_n^D$ is
$(-\beta)^{2n-1}/\prod_e t_e$ times the coefficient sum for
j = 2n − 1. Hence $\phi_n^D$ is the same for every triangulation. The
manuscript obtains this independence from the integral, as in the
volume case above. This proof does not use the integral and holds over
any infinite field.

**Face counts.** Take the bounded sum of §3 with the weight that is 1 at
#V = v and 0 elsewhere, and with every monomial equal to a rational
number m. By §3 it equals the sum of
$m^{|G|}(1-m)^{n^2-|G|}$ over the faces G of D with #V(G) = v. This
holds for every m, so the polynomial with these terms does not depend on
D. Its coefficient at the j-th Bernstein polynomial of degree $n^2$ is
the number of such faces with j boxes divided by $\binom{n^2}{j}$. The
Bernstein polynomials are linearly independent, so for all v and j the
number of faces with j boxes and v − j components is the same for every
triangulation. Summed over v, this count is determined by the h-vector,
which Kálmán and Postnikov show is the same for all triangulations
(Theorem 3.10 in the numbering of arXiv:1602.04449v1). The refinement by
v also follows from known results on unimodular triangulations, for
example by counting interior faces of the restriction of D to each face
of the root polytope as in their Theorem 5.1. The proof from the bounded
sum is ours.

**Lean.** [Jack degeneration](../../../StanleyConj/Hook21FlowJack.lean)
proves `Triangulation.jackFaceSum_eq`,
`Triangulation.jack_wall_factorization`,
`Triangulation.jack_meszaros_wall_factorization`,
`Triangulation.jackTreeSum_eq`, `Triangulation.jackVolumeSum_eq`,
`jackFaceSum_eq_latticeFactor` and `one_add_jackVariable`.
[Face counts](../../../StanleyConj/Hook21FlowFaceCounts.lean) proves
`Triangulation.faceCount_eq`. [Volume](../../../StanleyConj/Hook21FlowVolume.lean)
proves `Triangulation.integral_of_boundary`,
`Triangulation.map_rootMap_eq`,
`Triangulation.mickler2026_open_cell_integral`,
`Triangulation.hookVolume_openCell`,
`Triangulation.mickler2026_cone_integral` and
`Triangulation.mickler2026_volume_expansion`. For each of the main results
`#print axioms` lists only `propext`, `Classical.choice` and
`Quot.sound`.

**Next step.** `JackLimit.macPair_limit` gives the Jack pairing as the
residue of the Macdonald pairing. Applying the degeneration to
`macPair_eq_faces` would write the Jack pairing of the hook family as
a Jack face sum at the physical Jack hooks. This needs the Jack limits
of the endpoint factor $E_1$ and of the weight $F_{k,n}$.

