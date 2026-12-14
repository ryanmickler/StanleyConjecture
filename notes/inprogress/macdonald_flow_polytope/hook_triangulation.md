# The full hook polytope and Mickler's lattice sum

**14 December 2026. Lean proofs.** Let the first input be
$\mu=(2,1^k)$ of size $k+2$. The [hook resolution](hook_resolution.md)
uses k for the size instead. Let n be the number of growing columns
of $\lambda/\nu$. The full flow polytope has one intermediate vertex
and one direct slot per ordered pair of growing columns. Its positive
tangent cone at the origin is a product of an orthant and Mickler's
cone. A sign-reversing involution converts the **whole** signed sum on
the bounded polytope into a sum over the open faces of **any one**
triangulation of Mickler's cone.

For a fixed Macdonald family and $\nu\subseteq\lambda$ of the prescribed
skew size, the face sum computes the Macdonald pairing after multiplication
by the endpoint factor. For nonempty second input and positive Schur
coefficient, the same sum computes the ambient K-polynomial up to a
monomial. The last identification uses the two Haiman inputs in §6.

**Source.** Mickler, *Macdonald Littlewood-Richardson coefficients via
congruences*, unpublished manuscript
`hidden_structure_2/wall_factorization.tex`, Git blob
`01e14a87271fab179fea2e302f5acce9b64ee76a`. The labels below refer to
that file. The lattice cone, kernel, Mészáros variables, open-face
expansion, wall products and pivot completion are Mickler's. The
comparison with the bounded flow model, its involution and the
deduction from the all-triples pairing formula are proved here.
Lean names in this note have prefix `MacdonaldFlow.Hook`.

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
margins form the zonotope $Z_n:=\partial[0,1]^E$. Mickler's cone is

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

The last condition says that some return table in the unit cube
balances the forward flow. Each integral forward flow counts once,
regardless of the number of return tables. At integral points P is a
binary mask. The same condition on totals suffices by integrality
of the circulation network.

For zero through flow the entire direct cube occurs. For zero direct
flow the allowed through margins form $Z_n$. Imposing total through
mass one in this latter face gives Mickler's root polytope
$Q_{K_{n,n}}=\Delta_{n-1}\times\Delta_{n-1}$, since the table with
entries $r_i c_j$ realizes any such margins. In a vertical strip the
ordinary Littlewood–Richardson coefficient is $C=n-1$, so the lattice
square has side $C+1$.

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
kernel and the **Mészáros variables**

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

Write $B:=1-\eta$ and $\Delta:=\prod_e(1-M_e)$. For nonzero η,
Mickler's `def:gfrak` gives

```math
\mathfrak g_n:=\frac{\Phi_n-B^n}{\eta},
\qquad
\Sigma_n(h):=
\begin{cases}
(1-B^n)/\eta & h=0,\\
\eta^{h-1} & h>0.
\end{cases}
```

Off the walls, §3 gives the two identities

```math
\mathcal B_{\Sigma_n}=\Delta\,\mathfrak g_n,\qquad
\mathcal B_{\mathbf 1_{h=0}}=\Delta.
```

The second identity will account for the empty word. On a wall the
first left side defines the cleared value directly. For a box b let
$S_b$ be the union of its lattice row and column, including b. When
$M_b=1$, the formula of Mickler's `thm:gwallsub` is

```math
\mathcal B_{\Sigma_n}=
\prod_{e\in S_b}(1-BM_e)
\prod_{e\notin S_b}(1-M_e).
```

The proof in the cited file is marked TODO. Here one orders the rows
and columns so that b is in the first row and last column of the
staircase. All cleared terms missing b vanish. A face through b consists
of b together with an arbitrary subset of the other boxes of its row
and column. Each additional box gives one new vertex. Summing the
choice of each box gives $1-M_e+\eta M_e=1-BM_e$. At b the factor
is η. This calculation also holds at intersections of walls.

In the multilinear face polynomial take the coefficient of the
**Mészáros variable** $x_b$ and substitute the other variables on the
wall. With all other denominators and η nonzero this gives Mickler's
`thm:wallfacttri`, including the constant.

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
H_k&:=(q-1)\prod_{i=1}^k(t^i-1),\\
F_{k,n}(h)&:=H_k\left((qt^{k+1}-1)\beta^{n-1}\Sigma_n(h)
                     -(t^{k+2}-1)\mathbf 1_{h=0}\right).
\end{aligned}
```

The one-box word contributes the first term, including its value at
zero. Removing the first column of the hook leaves one box. The only
other vertical Pieri output is the column of size $k+2$. Its coefficient
gives the second term, supported entirely at zero through flow.
See Mickler, `hidden_structure_2/wall_factorization_2.tex`, Git blob
`0c766efe5fd62ec886e7a796b6f7aebf3c27cf9e`, `prop:doublepieri`, and
[double Pieri](../../hook_family/double_pieri.md), (2)–(3).

At growing column j of zero-based physical index $a_j$, use
$X_j:=t^{\lambda'_{a_j}}q^{-a_j}$ and
$Z_j:=q^{a_j+1}t^{-\nu'_{a_j}-1}$. For $\nu\subseteq\lambda$
and $|\lambda|-|\nu|=k+2$, let $E_1$ be the endpoint factor of the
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

This comparison uses the **all-upper lattice product**. Mickler's
`eq:UnvsUall` converts it to the mixed lattice product by multiplying
by $(-1)^{\binom n2}/\prod_{i < j}M_{ij}$. This unit multiplies the
entire pivot completion. At any wall the column correction vanishes,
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
`exists_presentation_faces` using Claim K. The latter depends on the
cited inputs `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`
and `UnionCorr.haiman2001_theorem_2_monomial_fibre`. The polytope,
lattice, wall and pairing proofs are independent of both.

**Chain cancellation.** For a regular triangulation the
[repeated-edge cancellation in the hook resolution](hook_chain_cancellation.md)
lifts §3 to a choice of free resolution of the actual cone.
The corrected differential includes paths through matched generators.
Lean proves the matrix and homotopy statements. The geometric lift
uses the written hook resolution. The general case without a
maximizing cost remains open.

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
