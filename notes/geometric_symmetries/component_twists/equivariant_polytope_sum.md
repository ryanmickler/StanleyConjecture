# The component-equivariant Macdonald coefficient as a polytope sum

19 December 2026. Written proof using the physical flow formula, the
transverse slice theorem and Claim K. The extra torus acts by one scalar
per edge-connected component of the skew diagram. We specify its action
on the ambient normal directions below.

**Lean scope.** [The formalization](formalization.md) constructs the grading
and proves slice transport for every Schur-supported triple.
For nonempty inputs, `MacdonaldFlow.Component.exists_component_polytope_sum`
proves the identity for that grading, including the specified normal
corrections. See the [character calculation](formalization.md#character-calculation-and-slice-transport).

## 1. The coefficient and the theorem

Let $T=(μ,ν;λ)$ be a triple of partitions with μ and ν nonempty,
$`ν\subseteq λ`$, $k:=|μ|$, $N:=|λ|=k+|ν|$ and positive
Littlewood–Richardson coefficient $c^λ_{μν}$. Use French diagrams with
zero-based columns and rows. For a cell b write $a_ρ(b)$ and $l_ρ(b)$
for its arm and leg in ρ. Put

```math
a(ρ):=\sum_{b\in ρ}a_ρ(b),\qquad
b(ρ):=\sum_{b\in ρ}(l_ρ(b)+1),\qquad
τ(k):=k(k+1)/2,\qquad u:=t^{-1},\quad β:=qu.
```

Write $I_ρ$ for the monomial ideal in $ℂ[X,Y]$ with standard monomials
the cells of ρ. Let $W:=I_ν/I_λ$. The multiplication matrices on W move
one cell right or up, giving zero outside the skew diagram. Thus
$`W=\bigoplus_A W_A`$ over the edge-connected components A of $λ/ν$.
Give cell $(i,j)$ in A the weight $q^i u^j ζ_A$. The extra scalars
commute with both matrices. Only their ratios matter.

The union correspondence is the closure of triples of two disjoint
subschemes of the plane and their union in the product of the three
Hilbert schemes. Write $V_T$ for the ambient tangent space and
$`\mathrm{TC}_T`$ for the scheme-theoretic tangent cone of the correspondence
at the monomial triple. Use the transverse slice of the framed matrix
graph at W, transverse to changes of basis, with the first Hilbert
chart retained. The extra torus acts by changes of basis on the
matrix pair and trivially on that chart. Transport this action to
the cone using the slice decomposition, giving the smooth factor and
the nested-pair normal space C **trivial extra action**. Their plane
weights are unchanged. This is a choice of grading on the local model.

Use the K-polynomial convention in which setting a coordinate of
weight v equal to zero contributes $1-v$. Define the component-equivariant
Macdonald coefficient in the normalization of Claim K by

```math
K_T(q,t,ζ):=D_T\,K_{V_T}(\mathrm{TC}_T;ζ),\qquad
D_T:=(-1)^N q^{a(μ)+a(ν)}t^{b(λ)}.
```

Thus $K_T(q,t,1)=G_T(q,t)$, where
$`G_T:=\langle J_μ J_ν,J_λ\rangle_{q,t}`$. The raw K-polynomial is
$K_T/D_T$. This definition uses only the geometry.

Let n count the growing columns of $λ/ν$, let $R:=k-μ'_1$ and let
$s:=μ'_2$. Use the graph with forward edge set $ℰ$ in §2.

**Theorem (component-equivariant polytope sum).** For every such T,
with the grading above, the coefficient is

```math
K_T(q,t,ζ)=E_T(q,t,ζ)
\sum_{x\in 𝒫_{n,R,s}\cap ℤ^{ℰ}}
 W_μ(x;q,t)\,𝒦_T(x,ζ). \qquad\text{(1)}
```

The kernel is the monomial in (2), the endpoint is the explicit
Euler product in (3), and §5 gives the signed weights. In particular
the polytope and the weights depend only on μ and n. The product in
(1) is a Laurent polynomial even though its factors are presented
over the rational function field. This theorem does not impose
independent scalings on columns joined by a horizontal edge.

## 2. The polytope and the kernel

Use the actual indices of the growing columns, including any gaps
when taking differences. Put

```math
V_i:=ν'_{i+1},\qquad L_i:=λ'_{i+1},\qquad h_i:=L_i-V_i.
```

There is a source and a sink for every growing column and there are
R ordered intermediate vertices. Include all edges from sources to
intermediate vertices and from intermediate vertices to sinks.
Include two parallel edges A and B from each earlier intermediate
vertex to each later one. Include one direct edge from each source j
to each sink i at each level $`0\le p < s`$.

A point $`x=(x_e)_{e\in ℰ}`$ consists of nonnegative real edge amounts,
conserved at each intermediate vertex and at most one on direct edges.
Let $r_i(x)$ be total inflow at sink i and $c_j(x)$ total outflow at
source j. Require these to be the row and column sums of a real table
with entries in $[0,s]$. This defines $𝒫_{n,R,s}$. At a lattice point
the table can be taken integral by the integral return-table criterion.
The table is not part of x. Count x once.

Each growing column lies in a unique component $A(i)$. Define

```math
Z_i(ζ):=q^{1+i}u^{1+V_i}ζ_{A(i)},\qquad
X_j(ζ):=q^{-j}u^{-L_j}ζ_{A(j)}^{-1}.
```

The **kernel** is

```math
𝒦_T(x,ζ):=\prod_i Z_i(ζ)^{r_i(x)}
             \prod_j X_j(ζ)^{c_j(x)}
 =𝒦_T(x,1)\prod_A ζ_A^{\sum_{i\in A}(r_i(x)-c_i(x))}. \qquad\text{(2)}
```

Here $`i\in A`$ means $A(i)=A$. Equivalently put
$M_{ij}(ζ):=Z_i(ζ)X_j(ζ)$. For any integral return table y the
kernel equals $`\prod_{i,j}M_{ij}(ζ)^{y_{ij}}`$ by collecting powers.
This gives the multiplicative margin kernel of the hook formula.
It also proves invariance under a common rescaling of all components.

## 3. The endpoint factor

The next products use only cell positions and finite linear algebra.
For a character B put $`𝖾(B):=\prod_{v\in B}(1-v)`$ with multiplicities.
A star inverts the weights. In a difference of characters first
cancel equal weights with multiplicity.

Put $m_{ijp}(ζ):=u^p M_{ij}(ζ)$ and $`f_{ij}:=\min(h_i,h_j)`$. Define
the following multisets of weights by summing the indicated monomials
over all ordered pairs of growing columns.

```math
P_s(ζ):=\sum_{i,j}\sum_{s\le p < f_{ij}}m_{ijp}(ζ),\qquad
J_s(ζ):=\sum_{i,j}\sum_{f_{ij}\le p < s}m_{ijp}(ζ).
```

Let $B_{X},B_{Y}$ be the two multiplication matrices on W. Use H and E for the following solution spaces and their characters

```math
H(ζ):=\{D:DB_Y=B_YD\},\qquad
E(ζ):=\{D\in H(ζ):DB_X=B_XD\},\qquad
U(ζ):=β\,(H(ζ)-E(ζ))^*.
```

Here D ranges over endomorphisms of the vector space W. Assign a
matrix entry from cell a to cell b the weight of a divided by that
of b. The equations identify entries or set them to zero. Count one
weight for every free class. Equivalently H has weights
$m_{ijp}(ζ)/q$ for $`0\le p < f_{ij}`$.

For the nested normal space use the following plane character with
no extra component weights. For a cell outside ρ use the signed leg
$l_ρ(i,j):=ρ'_{i+1}-1-j$.

```math
C:=\sum_{b\in λ}q^{a_λ(b)+1}u^{-l_ν(b)}
  +\sum_{b\in ν}q^{-a_ν(b)}u^{l_λ(b)+1}
  -β\,E(1)^*.
```

In particular the last term uses the untwisted centralizer. The
**endpoint factor** is

```math
E_T(q,t,ζ):=(-1)^N q^{a(ν)}t^{b(λ)-τ(k)}
 \frac{𝖾(C)\,𝖾(P_s(ζ))}{𝖾(J_s(ζ))\,𝖾(U(ζ))}. \qquad\text{(3)}
```

The displayed characters are actual representations by the chain-map
description and the nested normal calculation cited in §4. The
denominators are nonzero already at $ζ=1$ by the ambient theorem,
§3 following (7). In particular (3) requires no division by a trivial
direct-slot weight at a horizontal overlap. At $ζ=1$ it is exactly
the reversed-hook and interaction endpoint $(B/A)C_{h,s}$ by (8)
of that theorem. Keeping that endpoint fixed for all ζ would omit
the variation of the quotient in (3).

## 4. Proof

Write $𝒩_T(ζ)$ for the sum in (1) without the endpoint and put
$M_μ:=q^{a(μ)}t^{τ(k)}$. Let $`K_{\rm sl}(ζ)`$ be the tangent-cone
K-polynomial of the transverse slice in the commuting slice tangent
space together with the first Hilbert tangent space.

**The common slice.** The module note at `98eda0f:notes/bdd_module.md`,
Theorem 1, §4 Proposition 4, and §6 Lemma 7, gives the formal product
of the slice and a smooth factor and identifies the nested normals C.
Passing to associated graded rings for the maximal ideals gives the
corresponding product of cones. The smooth coordinates are free,
and the nested normals vanish. Thus

```math
K_{V_T}(\mathrm{TC}_T;ζ)=𝖾(C)\,K_{\rm sl}(ζ). \qquad\text{(4)}
```

For the extra action use the construction of §6, Theorem 8 of the
module note. The component scalars fix the matrix pair and preserve
the graph since conjugation preserves its distinct-point locus
and its closure. Choose invariant transverse complements by splitting
the torus weight spaces. The slice numerator is a single Laurent
polynomial in the plane and component characters, as is also clear
from its finite Tor characters. This construction gives the grading
in §1 without requiring an action on the whole Hilbert scheme.

**The physical identity.** At $ζ=1$ the [ambient theorem](../../inprogress/macdonald_flow_polytope/ambient_theorem.md)
at `32f6611`, §§1–4, (4) and (7), gives

```math
𝖾(P_s(1))\,𝒩_T(1)
 =M_μ\,𝖾(J_s(1))\,𝖾(U(1))\,K_{\rm sl}(1). \qquad\text{(5)}
```

Indeed the vertical chain maps from i to j send the generator to
the cell at height $h_j-1-p$ in chain j for $`0\le p < f_{ij}`$.
As variations of horizontal multiplication their weights are
$m_{ijp}$. The levels at or above s give the removed normals
$P_s$, and the missing levels below s give the added normals $J_s$.
The orbit directions from changes of frame preserving vertical
multiplication are the image of commutation with $B_X$ on H, of
character $H-E$. Their β-twisted dual gives the other added normals
U. Consequently the slice numerator is $𝖾(P_s)K^-$ and the flow
ambient numerator is $𝖾(J_s)𝖾(U)K^-$ in the notation of (7).
Multiplication of the latter by $M_μ$ gives the physical sum.
Eliminating $K^-$ gives (5).

**Varying the gaps.** Order the components from left to right as
$`A_1,\ldots,A_l`$. Distinct components have disjoint row and column
intervals since every skew row and column is contiguous. The components
to the right lie below those to the left. For each consecutive pair
choose an arbitrary nonnegative integer $g_a$. Insert that many
columns by adding $g_a$ to the lengths in both partitions of every
row below the separating horizontal cut. This preserves the partition
conditions and translates each component $A_b$ to the right by
$`d_b:=\sum_{a < b}g_a`$. The skew Schur function is unchanged since
its tableau conditions separate by component. Thus the new triple
still has positive Littlewood–Richardson coefficient.

The matrices on the identified skew cells are unchanged. The new
cell weights are the old weights times $q^{d_b}$ on component $A_b$.
The same slice and invariant complements therefore compute the new
physical slice numerator by restriction to $ζ_{A_b}=q^{d_b}$.
The nodes in §2 transform in exactly this way, and the chain and
orbit characters in §3 do too. The graph, weights and $M_μ$ are
unchanged. The new nested normal factor has already cancelled in
(5), which is why one can apply (5) to the new diagram.

**Interpolation.** Both sides of (5), with 1 replaced by ζ, are
Laurent polynomials in the successive ratios $ζ_{A_{a+1}}/ζ_{A_a}$
over $ℚ(q,t)$. The preceding paragraph proves equality whenever
these ratios are independently $q^{g_a}$. Since q is indeterminate,
each ratio ranges over an infinite set. Clear negative powers and
apply the univariate polynomial identity principle one variable at
a time. Hence

```math
𝖾(P_s(ζ))\,𝒩_T(ζ)
 =M_μ\,𝖾(J_s(ζ))\,𝖾(U(ζ))\,K_{\rm sl}(ζ). \qquad\text{(6)}
```

For one component this already follows from (5). Finally multiply
(6) by $D_T 𝖾(C)$ and divide by $M_μ 𝖾(J_s(ζ))𝖾(U(ζ))$.
Equation (4) gives the left side of (1) after rearrangement, and
$D_T/M_μ=(-1)^N q^{a(ν)}t^{b(λ)-τ(k)}$ gives precisely (3).
This proves the theorem. ∎

## 5. Computing the signed weight

Here is the full rule from `fd31fdf:notes/bdd_kernel_flows.md`, §1,
Theorem 1 and (1)–(2). The canonical input is important for short
first columns. Let m be the height of μ and let σ be the remainder
after deleting its first column. For $`h\ge s`$ let $μ[h]$ be σ with
a first column of height h adjoined. Define $C_{σ,d}(v)$ by the
simultaneous identities in the symmetric function alphabet Y

```math
(-1)^{h+R} J_{μ[h]'}(Y;t,q)
=\left(\prod_{i=1}^{h-s}(t^i-1)\right)
  \sum_{d=0}^R g_{h+R-d}(Y;t,q)\,C_{σ,d}(t^{h-s}).
```

Here $g_j=Q_{(j)}$ with the displayed parameters. Each coefficient
has symmetric degree d and degree at most s in v. Existence and
uniqueness are the first-column theorem at
`8ee4644:notes/bdd_first_column.md`, §§1–2, (2)–(3).
For a finite algorithm take $s+1$ distinct heights $`h>\max(R,s)`$.
Expand in products of g's, remove the unique largest part from each
product, divide by the prefactor and interpolate in v. The largest
part is unique because $h+R-d>d$. Evaluate in n variables and expand

```math
f_μ:=\left(\prod_{i=1}^{m-s}(t^i-1)\right)
\sum_{d=0}^R C_{σ,d}(t^{m-s})
=\sum_κ b_κ\prod_{a=1}^{l(κ)}e_{κ_a}.
```

Use elementary symmetric functions and write the parts of κ in
decreasing order, allowing the empty partition. For each κ put
successive blocks of sizes $κ_a$ on the first $|κ|$ intermediate
vertices. Give the word weight zero if a later vertex has positive
throughput or a type B edge within a block is used.

Otherwise put $z:=t/q$ and $η:=1-z$. Each unused edge has weight 1.
For an edge with positive amount $b=x_e$ use

| Edge | Weight |
|---|---|
| Source to intermediate or intermediate to sink | $η$ |
| Internal A | $-η z^{b-1}$ |
| Internal B | $η u^b$ |
| Direct, level p | $-u^p$ |

For a block of size d with j vertices of positive throughput multiply
by the additional factor

```math
L_{n,d,j}:=
\frac{z^{-nd+\binom{d+1}{2}}}{\binom dj}
\sum_{a=j}^d \binom aj
\frac{(-1)^{d-a}z^{(n-a)(d-a)-\binom{d-a}{2}}}
     {φ_a φ_{d-a}},
\qquad φ_a:=\prod_{b=1}^a(1-z^b).
```

Let $W_κ(x)$ be the product of all the edge and block factors for
this word, subject to the zero rule above. Then

```math
W_μ(x;q,t):=\sum_κ b_κ W_κ(x).
```

In particular the weights contain no component characters. Grouping
(1) by margins gives the equivalent formula

```math
K_T(q,t,ζ)=E_T(q,t,ζ)
\sum_{(r,c)\in ℬ_{n,s}} A_{μ,n}(r,c)\,Z(ζ)^r X(ζ)^c.
```

The coefficient is the sum on one margin fibre.

```math
A_{μ,n}(r,c):=\sum_{\substack{x\in 𝒫_{n,R,s}\cap ℤ^{ℰ}\\ r(x)=r,\ c(x)=c}} W_μ(x;q,t).
```

Here $ℬ_{n,s}$ consists of the margins of integral n by n tables with
entries between 0 and s. Every such table occurs by using only direct
edges. This is the grouping of `MacdonaldFlow.sum_by_margins` and
`f8eca6e:notes/bdd_triple_kernel.md`, §§1–2, (1) and (4).

## 6. Scope and checks

The physical lattice sum is
`MacdonaldFlow.macPair_eq_endpointFactor_mul_latticeSum`.
The new argument is the lift from (5) to (6) for the specified
component grading. This note relies on the written geometric
identifications in the module and ambient notes. Lean proves the graded isomorphisms,
weight balance, interpolation and comparison. The choice of action
on the normal directions is part of the statement.

The [five cone comparisons](formalization.md) compute both sides from
separate local models. In two cases the physical endpoint alone
fails. The [three further examples](margin_kernel.md#exact-checks)
test consequences of (6) by exact division, including the oriented
slice Newton polygon. Run both scripts from the repository root.

```sh
sage -python -B checks/check_flow_component_twists.py
sage -python -B checks/check_flow_margin_kernel.py
```
