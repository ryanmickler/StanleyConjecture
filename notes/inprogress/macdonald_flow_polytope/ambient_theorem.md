# The cleared flow numerator as a K-polynomial of the union tangent cone

**14 December 2026.** Let $T=(\mu,\nu;\lambda)$ be a triple of
partitions with $\mu$ and $\nu$ nonempty and with positive
Littlewood–Richardson coefficient $c^\lambda_{\mu\nu}$. Put
$s:=\mu'_2$, the height of the second column of $\mu$. The
**ambient theorem** (§1, equation (4)) states that the signed sum
$𝒩_s(T)$ over the lattice points of a flow polytope, evaluated at
the physical nodes, equals a monomial in $\mu$ times the
torus-equivariant K-polynomial of the tangent cone $`\mathrm{TC}_T`$
of the union correspondence. The K-polynomial is taken in a
representation $`𝒱_s`$, not in the tangent space $`V_T`$ in which the
cone is first defined. The change of ambient space uses the relation
$`x y^s\in I_\mu`$.

The status of each claim is as follows.

- Equation (1) expresses the integral Macdonald pairing by the
  K-polynomial of $\mathrm{TC}_T$ in $V_T$. It is Claim K. Lean
  proof:
  [`MacdonaldFlow.macPair_eq_claimKFactor_mul_corrRestrK`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean).
  Its only transitive admissions are the two cited theorems of Haiman
  used in Claim K.
- Equation (3) expresses the pairing as an endpoint factor times
  $𝒩_s(T)$. Lean proof:
  [`MacdonaldFlow.macPair_eq_endpointFactor_mul_latticeSum`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean),
  with no admissions.
- The ambient theorem, equation (4), has a written proof in §§2–4.
  Lean proves it as
  [`MacdonaldFlow.Cone.ambientSpaceTheorem_holds`](../../../StanleyConj/MacdonaldFlowAmbient.lean),
  the statement
  [`MacdonaldFlow.Cone.AmbientSpaceTheorem`](../../../StanleyConj/MacdonaldFlowCone.lean).
  There $𝒱_s$ is given by a graded presentation of the cone ring
  whose coordinates have the character (6). Lean constructs this
  presentation from a bound on the generators of degree one, not by
  the linear map of §3. See
  [Constructing the presentation](lean_formalization.md#constructing-the-presentation).
  The transitive admissions are the two theorems of Haiman. They enter
  through Claim K, which is equation (1) in the derivation of (4) and
  also places the monomial triple on the union correspondence.
- Equation (8), the endpoint identity, has a written proof in §4.
  Lean proves it from the weight balance of the ambient coordinates,
  [`MacdonaldFlow.Cone.HasAmbientWeights.endpointIdentity`](../../../StanleyConj/MacdonaldFlowEndpointIdentity.lean),
  with no admissions. The balanced weights come from
  [`MacdonaldFlow.Cone.Generators.ambient_bound`](../../../StanleyConj/MacdonaldFlowGeneratorMultiplicity.lean),
  which assumes that the monomial triple lies on the union
  correspondence. From Schur support this uses Claim K.
- The closed embedding of $\mathrm{TC}_T$ in $𝒱_s$ by a linear map
  (§3) and the statements about walls and the Jack specialization
  (§5) are written proofs.
- The examples of §§6–7 and the character identities of §8, for all
  skew pairs of output size at most 12, are exact computations with
  [`checks/check_flow_tangent_cone.py`](../../../checks/check_flow_tangent_cone.py).
  They were run again on 14 December 2026 and gave the recorded
  output.

The proof does not construct a toric degeneration and does not assign
a monomial of the cone ring to each lattice point. Section 2 shows that
the projection of the flow polytope to its margins is the weight
polytope of an exterior algebra. The full flow polytope also records
the internal flows, which enter the coefficients.

**Sources on unpushed branches.** Several steps use notes of this
project that are on local branches that have not been pushed. Each
can be read with `git show <commit>:notes/<file>`. They contain written
proofs and are not formalized unless stated.

| File | Title | Commit | Branch |
|---|---|---|---|
| `bdd_kernel_flows.md` | *Flow polytopes for arbitrary inputs and a positive formula for two shifts* | `fd31fdf` | `codex/bdd-circular-lattice` |
| `bdd_flow_precedents.md` | *A bounded polytope for the Macdonald pairing and its precedents* | `18994f9` | `codex/bdd-circular-lattice` |
| `bdd_triple_kernel.md` | *A lattice sum for every integral Macdonald pairing* | `f8eca6e` | `codex/bdd-circular-lattice` |
| `bdd_first_column.md` | *The first column as a polynomial parameter* | `8ee4644` | `codex/bdd-circular-lattice` |
| `bdd_flow_examples.md` | *Checking the projected polytope and computing Macdonald pairings* | `99aefe1` | `codex/bdd-circular-lattice` |
| `bdd_route_walls.md` | *Wall factorization on a single route triangulation* | `b0e09dd` | `codex/bdd-circular-lattice` |
| `bdd_module.md` | *The union germ from the module of a skew diagram* | `98eda0f` | `codex/stanley-83` |
| `bdd_two_column_germ.md` | *A determinant formula for the union germ at two-column inputs* | `bdf12e8` | `codex/stanley-83` |
| `bdd_hook_germ.md` | *The union germ and both limit dimensions for an arbitrary hook* | `b498edc` | `codex/stanley-83` |

Below, "the module note" is `bdd_module.md` at `98eda0f` and "the
triple kernel note" is `bdd_triple_kernel.md` at `f8eca6e`.

## 1. The two formulas and the result

**Conventions.** Partitions are written by their row lengths and drawn
in French notation, with the longest row at the bottom and rows
counted upwards. For a cell $z$ of a partition $\rho$, the arm
$a_\rho(z)$ counts the cells of $\rho$ to the right of $z$ and the leg
$l_\rho(z)$ counts the cells above it. Write

$$ a(\rho):=\sum_{z\in\rho}a_\rho(z),\qquad b(\rho):=\sum_{z\in\rho}\big(l_\rho(z)+1\big),\qquad \tau(k):=\frac{k(k+1)}{2}. $$

Thus $a(\rho)$ is the total arm length and $b(\rho)$ is the total leg
length plus the size.

Take $T=(\mu,\nu;\lambda)$ with $\mu$ and $\nu$ nonempty, $k:=|\mu|$,
$N:=|\lambda|=k+|\nu|$ and $c^\lambda_{\mu\nu}>0$. Put $u:=t^{-1}$
and $\beta:=qu$. The torus $(ℂ^\times)^2$ acts on the plane so that
the coordinates $x$ and $y$ have weights $q$ and $u$. The monomial
$x^c y^r$, which corresponds to the cell in column $c$ and row $r$
(both counted from zero), has weight $q^c u^r$. The **integral
Macdonald pairing** of $T$ is

$$ G_T:=\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}. $$

**The geometric formula.** Write $I_\rho\subset ℂ[x,y]$ for the
monomial ideal whose quotient has a basis indexed by the cells of
$\rho$. The union correspondence is the closure, in the product of
Hilbert schemes of points

$$ \mathrm{Hilb}^k(ℂ^2)\times\mathrm{Hilb}^{|\nu|}(ℂ^2)\times\mathrm{Hilb}^N(ℂ^2), $$

of the set of triples $(Z_1,Z_2,Z_1\cup Z_2)$ with $Z_1$ and $Z_2$
disjoint. Let $V_T$ be the tangent space of this product at the
monomial triple $(I_\mu,I_\nu,I_\lambda)$. Because
$c^\lambda_{\mu\nu}>0$, the monomial triple lies on the union
correspondence
([`MacdonaldFlow.Cone.Generators.on_union`](../../../StanleyConj/MacdonaldFlowGeneratorFramedBound.lean),
a consequence of Claim K). Let $\mathrm{TC}_T\subseteq V_T$ be the
scheme-theoretic tangent cone of the union correspondence at this
point.

For a torus representation $V$ and a cone $Y\subseteq V$ defined by
a homogeneous ideal, $K_V(Y)$ denotes the alternating sum of the
characters of the generators of an equivariant free resolution of
$ℂ[Y]$ over the polynomial ring of $V$. We use the substitution
convention of
[Claim K](../../grojnowski_union/k_theoretic_union_theorem.md#from-the-theorem-to-claim-k):
setting a coordinate of weight $w$ equal to zero contributes the
factor $1-w$.

The chart form of Claim K,
[`UnionCorr.unionMacAll`](../../../StanleyConj/UnionFKTheorem.lean),
contains the K-polynomial of the ambient chart as a factor on its
left side. Dividing by this nonzero factor replaces the chart by
$V_T$, as explained in
[The ambient denominator in Lean](../../grojnowski_union/k_theoretic_union_theorem.md#4-the-ambient-denominator-in-lean).
This gives

```math
G_{T}=(-1)^N q^{a(\mu)+a(\nu)}t^{b(\lambda)} K_{V_{T}}(\mathrm{TC}_{T}). \qquad\text{(1)}
```

Lean proves (1) as
[`MacdonaldFlow.macPair_eq_claimKFactor_mul_corrRestrK`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean).

**The physical nodes.** A column of $\lambda/\nu$ is growing if
$\lambda$ has more cells than $\nu$ in it. Let $n$ be the number of
growing columns. Put $R:=k-\mu'_1$, the number of cells of $\mu$
outside its first column, with $s=\mu'_2$ as above. Number all columns
from zero, including those that do not grow. For a growing column
$i$ put

$$ V_i:=\nu'_{i+1},\qquad L_i:=\lambda'_{i+1},\qquad h_i:=L_i-V_i,\qquad w_i:=q^i u^{V_i}. $$

Column $i$ of $\lambda/\nu$ consists of the cells in rows
$V_i,\ldots,L_i-1$, and $w_i$ is the weight of its lowest cell. The
**physical nodes** are the values

$$ Z_i:=\beta w_i=q^{1+i}u^{1+V_i},\qquad X_j:=\frac{u^{-h_j}}{w_j}=q^{-j}u^{-L_j}, $$

for growing columns $i$ and $j$.

**The flow polytope.** The polytope $𝒫_{n,R,s}$
([`MacdonaldFlow.polytope`](../../../StanleyConj/MacdonaldFlowPolytope.lean))
is defined on a directed graph with $n$ sources $X_j$ and $n$ sinks $Z_i$,
both indexed by the growing columns, and $R$ intermediate vertices in
a fixed order. Its set $ℰ$ of forward edges consists of

1. boundary edges from every source to every intermediate vertex and
   from every intermediate vertex to every sink;
2. internal edges from each intermediate vertex to each later one, of
   two types A and B; both types exist between every pair of
   intermediate vertices. A word κ groups the first $|\kappa|$ vertices
   into blocks. Its weight is zero if a later vertex has positive
   throughput or a type B edge inside a block is used;
3. for every source $j$, sink $i$ and level $0\le p < s$, a direct
   edge from $X_j$ to $Z_i$ with capacity one.

A point of $𝒫_{n,R,s}$ is a nonnegative function $F$ on $ℰ$ that is
conserved at every intermediate vertex, is at most one on every direct
edge, and whose margins satisfy one more condition. The sink margin
$r_i(F)$ is the total flow into $Z_i$ and the source margin $c_j(F)$
is the total flow out of $X_j$. The condition is that $r(F)$ and
$c(F)$ are the row and column sums of an $n\times n$ table with
entries between $0$ and $s$. Such a table, the return table, closes
$F$ to a circulation, and $𝒫_{n,R,s}$ is the projection of the
polytope of these circulations to the forward edges.

For a lattice point $F$, let $W_\mu(F)$ be the signed product of the
edge weights and block weights of `bdd_kernel_flows.md` at `fd31fdf`,
§1, (1)–(2), for the elementary words in the first-column expansion of
$\mu$, combined with the coefficients of that expansion as in
`bdd_flow_precedents.md` at `18994f9`, §1. The signed edge sum, or
**cleared flow numerator**, is

```math
𝒩_s(T):=\sum_{F\in𝒫_{n,R,s}\cap ℤ^{ℰ}} W_\mu(F)\,Z^{r(F)} X^{c(F)}, \qquad\text{(2)}
```

with $Z$ and $X$ evaluated at the physical nodes. Each lattice point
$F$ is counted once, whatever the number of its return tables. In
Lean, $𝒩_s(T)$ is
[`MacdonaldFlow.clearedNumerator`](../../../StanleyConj/MacdonaldFlowCone.lean).

**The combinatorial formula.** The second formula for the pairing is

```math
G_{T}=(B/A)\,C_{h,s}\,𝒩_s(T). \qquad\text{(3)}
```

It is (3)–(4) in §2 of the triple kernel note, combined with the flow
expansion above. Here $B$ is the product of the reversed hooks, $A$
is the interaction factor between growing columns and $C_{h,s}$ is
the endpoint correction. Section 4 defines them and computes their
contributions. The numerator $𝒩_s(T)$ includes none of these factors.
Lean proves (3) as
[`MacdonaldFlow.macPair_eq_endpointFactor_mul_latticeSum`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean)
for $\mu$ nonempty, $\nu\subseteq\lambda$ and $|\lambda|=|\mu|+|\nu|$,
whatever the Littlewood–Richardson coefficient.

**Theorem (ambient theorem).** Under the hypotheses above there is a
torus-equivariant linear map from $V_T$ to the representation $𝒱_s$
of (6) whose restriction to the scheme-theoretic cone
$\mathrm{TC}_T$ is a closed embedding. The image has codimension
$k+n^2s$ in $𝒱_s$, and

```math
𝒩_s(T)=q^{a(\mu)}t^{\tau(k)} K_{𝒱_s}(\mathrm{TC}_{T}). \qquad\text{(4)}
```

The hypothesis $c^\lambda_{\mu\nu}>0$ is used to work at a point of
the union correspondence and to apply the description of the union
germ by the skew module. The theorem covers every skew shape
$\lambda/\nu$ under this hypothesis, including shapes in which
adjacent growing columns share rows (overlaps) and shapes that
contain a two-by-two square. Equation (4) is an identity after the
node variables are specialized to the two plane characters. The
independent variables $Z_i$, $X_j$ and the levels need not define a
torus action on the cone.

The geometric input after (1) is the module note: Theorem 1,
Proposition 4, Theorem 6 and Lemma 7. The new steps here are the
truncation by the relation for the second column of $\mu$, the
comparison of the characters of the two ambient spaces, and the
exact monomial in (4).

## 2. The direct edges and the chain maps

Keep the notation of §1. The direct edge from source $j$ to sink
$i$ at level $p$ has signed weight $-m_{ijp}$, where

$$ m_{ijp}:=u^p Z_i X_j=q^{1+i-j}u^{V_i-L_j+1+p}. $$

Let $D_s$ be the representation with one line of weight $m_{ijp}$
for each pair of growing columns $i,j$ and each $0\le p < s$. It has
dimension $n^2s$. Consider the series in the independent variables
$Z_i$ and $X_j$ before the margin condition is imposed. Summing over
the two choices, empty or occupied, at every direct edge multiplies
the series of the remaining edges by the Euler factor of the exterior
algebra of $D_s$, the product of the factors $1-m_{ijp}$. At the
physical nodes some of these factors can vanish.

**Margin projection.** Give the line of $D_s$ at $(i,j,p)$ the
character $Z_iX_j$ in independent variables, and keep the level $p$
as a label. Then, ignoring signs, the weights of the exterior algebra
of $D_s$ are exactly the integral margins $(r,c)$ of points of
$𝒫_{n,R,s}$. A set of lines gives the table whose $(i,j)$ entry
counts the chosen levels at $(i,j)$. Its entries lie between zero and
$s$, every such table occurs, and the weight of the set is
$Z^rX^c$, where $r$ and $c$ are the row and column sums of the table.
Conversely, every integral point of $𝒫_{n,R,s}$ has an integral
return table with entries between $0$ and $s$
([`MacdonaldFlow.mem_latticePoints_iff`](../../../StanleyConj/MacdonaldFlowPolytope.lean)).
A table with entries between $0$ and $s$ defines a point that uses
only direct edges, with the same table as its return table. The same
construction with real amounts shows that the projection of
$𝒫_{n,R,s}$ to its margins equals the convex hull of these weights.
The multiplicities in the exterior algebra count sets of direct
edges, whereas (2) also sums over the internal flows with their
signed weights.

**The chain maps.** Put $W:=I_\nu/I_\lambda$, the module with one
basis vector for each cell of $\lambda/\nu$. Write $A_x$ and $B_y$
for multiplication by $x$ and by $y$ on $W$. As a module over
$ℂ[y]$, $W$ is a direct sum of chains, one for each growing column
$i$, of length $h_i$ with generator $e_i$ of weight $w_i$. Define

$$ H:=\mathrm{End}_{ℂ[y]}(W),\qquad H_s:=\ker\big(B_y^s:H\to H\big),\qquad f_{ij}:=\min(h_i,h_j). $$

The weight of a matrix coefficient of a map is the weight of the
source basis vector divided by that of the target. A basis of the
maps in $H$ from chain $i$ to chain $j$ consists of the maps

$$ e_i\longmapsto y^{h_j-1-p}e_j,\qquad 0\le p < f_{ij}, $$

extended by zero on the other generators. The bound $p < f_{ij}$ is
exactly the condition that $y^{h_i}$ annihilates the image. The
product of this map with $y^s$ is zero exactly when $p < s$. As a variation of
$A_x$, a coefficient has the extra factor $q$, so this map has weight
exactly $m_{ijp}$. Writing $qH$ for $H$ with all weights multiplied
by $q$, it follows that

```math
D_s=q H_s\oplus J_s,\qquad J_s:=\bigoplus_{i,j}\bigoplus_{f_{ij}\le p < s}ℂ_{m_{ijp}}. \qquad\text{(5)}
```

The sites in $J_s$, the levels $p$ with $f_{ij}\le p < s$, have no
corresponding chain map. They are added below as coordinates that
vanish on the cone. This already occurs for a vertical strip with a
first input of two columns. In `bdd_two_column_germ.md` at `bdf12e8`,
Theorems 1 and 4, the matrix coefficients of the determinant graph
have weights $\beta/m_{ijp}$. Their ordinary duals have weights
$m_{ijp}/\beta$, so the duals twisted by $\beta$ have weights
$m_{ijp}$, with the same cutoff $p < \min(s,h_i,h_j)$.

## 3. Changing the ambient space of the actual cone

Let $E:=\mathrm{End}_{ℂ[x,y]}(W)$ be the space of module
endomorphisms of $W$, put $e:=\dim E$, and let

```math
I:=\mathrm{im}\big(H\xrightarrow{[\,\cdot\,,A_x]}qH\big),\qquad Q:=qH/I.
```

Thus $I$ consists of the variations of $A_x$ produced by
infinitesimal changes of frame that preserve $B_y$. The kernel of the
map is $E$, so $I$ has character $H-E$.

The relation $xy^s\in I_\mu$ implies $A_xB_y^s=0$ on $W$. Indeed the
universal ideal of the first input annihilates the skew module on the
locus of the framed union where the points are distinct, and this
extends to the closure by the module note, §3, Lemma 3. Every element
of $H$ commutes with $B_y^s$, so

$$ [h,A_x]B_y^s=hA_xB_y^s-A_xB_y^sh=0\qquad(h\in H), $$

and hence $I\subseteq qH_s$.

Let $T_\mu$ be the tangent space of $\mathrm{Hilb}^k(ℂ^2)$ at
$I_\mu$. By the module note, §§4–5, there are equivariant splittings

$$ V_{T}\simeq C\oplus L_0\oplus T_\mu\oplus F,\qquad \mathrm{TC}_{T}\subseteq L_0\oplus T_\mu\oplus F. $$

Here $C$ is the space of normal coordinates of the nested pair,
$L_0$ is a space of free coordinates of dimension $2N-k-e$, and $F$
is the tangent space of the transverse slice of commuting matrices.
The formal splittings induce linear maps of tangent spaces and
preserve the filtration by powers of the maximal ideal, so the
inclusion of $\mathrm{TC}_T$ holds with its scheme structure.

There is an equivariant splitting $`F\simeq Q\oplus\beta Q^*`$. To
see that $Q$ is a subspace of $F$, vary only $A_x$. The linearized
commutation relation requires the variation to lie in $qH$, and the
conjugations preserving $B_y$ give exactly $I$. For the character of
the quotient, let $D:=\mathrm{End}_ℂ(W)$. The commutator with $B_y$,
from $D$ to $uD$, has kernel $H$ and, by the trace pairing, cokernel
$`uH^*`$. Thus $`H-uH^*=(1-u)D`$. Proposition 4 of the module note
then gives

```math
F=E+\beta E^*-(1-q)(1-u)D=Q+\beta Q^*.
```

**Removing high levels.** Work on the chart of
$\mathrm{Hilb}^k(ℂ^2)$ given by the monomial basis of
$ℂ[x,y]/I_\mu$. Subtracting from $xy^s$ its universal remainder in
that basis gives an element of the universal ideal. Evaluate it on
the two commuting matrices. The resulting matrix equation vanishes on
the graph, hence on the transverse germ. Its differential on $Q$,
with the ideal and $B_y$ fixed, is

$$ [a]\longmapsto a B_y^s. $$

The coefficients of the remainder vanish at the monomial ideal, so
they contribute nothing in this direction. The kernel of the
differential on $Q$ is $qH_s/I$. Choose a torus-stable complement of
this kernel in $Q$. The differential is injective on it, so projecting
the target onto the image gives independent linear equations. These
solve for the coordinates of the complement in terms of the other
coordinates. The equations can have other linear terms, including
variations of the ideal. An equivariant linear change of coordinates
makes them coordinate equations. Their number and character are those
of $P_s:=q(H/H_s)$. The ideal of lowest forms contains all these
linear terms. Dropping the corresponding coordinates, which vanish on
the cone, therefore embeds the same cone in

```math
V^-:=L_0\oplus T_\mu\oplus(qH_s/I)\oplus\beta Q^*.
```

**Adding the other levels.** Add $J_s$ and $`\beta I^*`$ as
coordinates that vanish on the cone. By (5) and the dual of the
sequence $0\to I\to qH\to Q\to 0$, this gives the representation in
(4),

```math
𝒱_s:=L_0\oplus T_\mu\oplus(D_s/I)\oplus uH^*. \qquad\text{(6)}
```

The construction depends on choices of complements, but the
character of $𝒱_s$ does not. Counting dimensions gives
$\dim𝒱_s=2N+k+n^2s$. The cone has dimension $2N$, so its codimension
in $𝒱_s$ is $k+n^2s$.

For a representation $U$ write $𝖾(U):=\prod_{w\in U}(1-w)$, with
weights counted with multiplicity. Adding a coordinate that vanishes
on the cone multiplies the K-polynomial by its factor $1-w$. Writing
$K^-:=K_{V^-}(\mathrm{TC}_{T})$, we obtain

```math
K_{V_{T}}(\mathrm{TC}_{T})=𝖾(C)\,𝖾(P_s)\,K^-,\qquad K_{𝒱_s}(\mathrm{TC}_{T})=𝖾(J_s)\,𝖾(\beta I^*)\,K^-. \qquad\text{(7)}
```

All four Euler factors are nonzero.

- $C$ and $P_s$ are summands of the tangent space $V_T$ of the
  product of Hilbert schemes, which has no trivial weights.
- A trivial weight $m_{ijp}=1$ requires $j=i+1$ and $L_j-V_i=p+1$.
  Then $p < \min(h_i,h_j)$, so such a site does not belong to $J_s$.
- $H$ has no weight $\beta$. A basis map of weight $\beta$ would send
  the generator of chain $i$ one column to the left and one row down,
  to row $V_i-1$. Since $V_{i-1}\ge V_i$, this row lies below the
  lowest cell of the target chain. Hence $I$ has no weight $\beta$
  and $`\beta I^*`$ has no trivial weight.

## 4. The exact endpoint identity

The factor that converts the cleared numerator into the pairing is
determined by

```math
\frac BA C_{h,s}=(-1)^N q^{a(\nu)}t^{b(\lambda)-\tau(k)}\frac{𝖾(C)\,𝖾(P_s)}{𝖾(J_s)\,𝖾(\beta I^*)}. \qquad\text{(8)}
```

By §3 the right side is nonzero, so $(B/A)C_{h,s}\neq0$. Equations
(1), (3), (7) and (8) together prove (4). We verify (8) in detail
because dividing by the Euler product of all direct slots fails at
horizontal overlaps, where some $m_{ijp}$ equal one. Lean proves (8)
as
[`MacdonaldFlow.Cone.HasAmbientWeights.endpointIdentity`](../../../StanleyConj/MacdonaldFlowEndpointIdentity.lean),
in the form
[`MacdonaldFlow.Cone.EndpointIdentity`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean).
The additive version is
[`MacdonaldFlow.Cone.Character.virtual_endpoint`](../../../StanleyConj/MacdonaldFlowEndpointIdentity.lean).

**Binomials as characters.** A virtual character is an integral
combination of weights. Before applying $𝖾$ to a virtual character,
cancel equal weights with opposite signs. Let $ℬ$ be the multiset of
the monomials $w$ in the factors $w-1$ of $B$. These are the reversed
upper hook monomials $q^{a+1}u^{-l}$ and the reversed lower hook
monomials $q^au^{-l-1}$, where $a$ and $l$ are the arm and leg of the
cell. The hook choice is the upper hook on $\nu$ and the lower hook on
$\lambda$ in growing columns, and the reverse in the other columns.
With both indices running over growing columns, set

$$ d:=\sum_{i < j}h_j,\qquad 𝒜:=\sum_{i < j}(\beta-1)q^{j-i}\left(\sum_{r=1}^{L_i-L_j}u^{-r}-\sum_{r=1}^{V_i-V_j}u^{-r}\right). $$

Then $B=(-1)^k𝖾(ℬ)$ and $A=\beta^d𝖾(𝒜)$, by the definition of $F_b$
in §2 of the triple kernel note. The power of $\beta$ from the pair
$i < j$ is $h_i-(h_i-h_j)=h_j$.

Let $T_0$ be the representation with weights $m_{ijp}$ for all $i,j$
and $0\le p < h_j$. By equation (3) of the triple kernel note,
$C_{h,s}$ is the Euler factor of $T_0-T_0/\beta-D_s$. So, apart from
its signed monomial, the left side of (8) has virtual character

```math
ℬ-𝒜+T_0-T_0/\beta-D_s. \qquad\text{(9)}
```

In (9) the common levels of $T_0$ and $D_s$ cancel. If a weight
$m_{ijp}$ is trivial, the two columns $i$ and $j=i+1$ overlap in
$p+1$ rows. The relation $A_xB_y^s=0$ implies that the overlap is at
most $s$, so $p < s$ and the trivial weight cancels. There is no
trivial weight in $T_0/\beta$, since that would require $i=j$ and
$p=h_j$.

For a cell $z$ and a partition $\rho$, use the arm $a_\rho(z)$ and
leg $l_\rho(z)$ computed from the row length and column height of
$\rho$, allowing the leg to be negative when $z$ lies outside
$\rho$. Define the mixed hook character

$$ M:=\sum_{z\in\lambda}q^{a_\lambda(z)+1}u^{-l_\nu(z)}+\sum_{z\in\nu}q^{-a_\nu(z)}u^{l_\lambda(z)+1}. $$

By Lemma 7 of the module note, $`C=M-\beta E^*`$. With
$P_s=q(H-H_s)$, $J_s=D_s-qH_s$ and $I=H-E$, the virtual character of
the Euler quotient in (8) is

```math
C+P_s-J_s-\beta I^*=M+qH-\beta H^*-D_s. \qquad\text{(10)}
```

**Comparing (9) and (10).** Let $M^\circ$ be $M$ with every weight
of its second sum inverted. In this section let
$[r]:=(1-u^r)/(1-u)$ for every integer $r$. For a growing column $i$
and a partition $\rho$, write

$$ G_i(\rho):=\sum_{r=0}^{\rho'_{i+1}-1}q^{\rho_{r+1}-i-1}u^r. $$

Rows and columns in this sum are numbered from zero, while the parts
of $\rho$ have subscripts starting at one. Comparing the hook choices
in $ℬ$ with $M^\circ$ gives

$$ ℬ-M^\circ=\sum_i(u^{-L_i}-\beta u^{-V_i})\big(G_i(\lambda)-G_i(\nu)\big). $$

For a row that first reaches column $i$, the first new term is
$u^r$. Each further cell in a column $j > i$ changes the term by
$(1-q^{-1})q^{j-i}u^r$. The same increments occur in a row that
already meets column $i$. Hence

$$ G_i(\lambda)-G_i(\nu)=u^{V_i}[h_i]+(1-q^{-1})\sum_{j > i}q^{j-i}u^{V_j}[h_j]. $$

By the trace identity $`H-uH^*=(1-u)D`$ of §3, the terms of (10)
other than $M-D_s$ are $q(1-u)D$. In $T_0-T_0/\beta-q(1-u)D$ the
contribution from chain $i$ to chain $j$ is

$$ R_{ij}:=\sum_{r=V_j}^{L_j-1}q^{i-j}\big(qu^{L_i-r}-u^{V_i-r-1}\big). $$

Indeed the levels of $T_0$ from $i$ to $j$ start from the lowest
cell of chain $i$, and multiplying the whole source chain by $1-u$
leaves only its two ends. For $i=j$ the sum $R_{ii}$ cancels the term
$(u^{-h_i}-\beta)[h_i]$ of $ℬ-M^\circ$.

For $i < j$ put $a:=h_i$, $b:=h_j$ and $g:=q^{j-i}u^{V_j-V_i}$. Then
$R_{ij}=g^{-1}u^{-b}[b](\beta u^a-1)$. The contribution of this pair
to $ℬ-M^\circ-𝒜$, divided by $g$, is

$$ (1-q^{-1})(u^{-a}-\beta)[b]+(\beta-1)[b-a]. $$

On the other hand,

```math
(R_{ji}+R_{ij}^*)/g=(\beta u^b-1)u^{-a}[a]+(q^{-1}u^{-a}-u)[b].
```

These two expressions sum to zero by the identities
$[b-a]=u^{-a}([b]-[a])$ and $(1-u^b)[a]=(1-u^a)[b]$. Consequently (9)
minus (10) is

```math
M^\circ-M+\sum_{i < j}(R_{ij}-R_{ij}^*). \qquad\text{(11)}
```

**Recovering the unit.** Let $R$ be a virtual character with no
trivial weights. Inverting each binomial shows that $`𝖾(R-R^*)`$
equals $(-1)^{\dim R}\det R$, where $\dim R$ is the signed number of
weights and $\det R$ is their signed product. For $i < j$ the negative
terms of $R_{ij}$ have nonzero exponent of $q$, and the positive terms
have $L_i-r\ge1$, so $R_{ij}$ has no trivial weights. Each pair of
terms has dimension zero and determinant $\beta u^a$, so

$$ \det R_{ij}=(\beta u^a)^b. $$

The contribution of $M^\circ-M$ is

$$ (-1)^{|\nu|}q^{a(\nu)}u^{\sum_i\sum_{0\le r < V_i}(r-L_i)}, $$

where the outer sum also includes the columns that do not grow. For
each $i$ the inner sum equals $-\tau(L_i)+\tau(h_i)$. Adding the
exponents $\sum_{i < j}h_ih_j$ from the determinants gives
$-b(\lambda)+\tau(k)$, since $b(\lambda)=\sum_i\tau(L_i)$ and
$\tau(k)=\sum_i\tau(h_i)+\sum_{i < j}h_ih_j$. Finally the power
$\beta^d$ from the determinants cancels the one from $A$, and the
sign $(-1)^k$ from $B$ together with $(-1)^{|\nu|}$ gives $(-1)^N$.
This proves (8).

## 5. What the walls detect

A direct slot $(i,j,p)$ lies on an **upper wall** if $m_{ijp}=1$ at
the physical nodes and on a **lower wall** if $m_{ijp}=\beta$. The
lower walls are the slots $(i,i,p)$ with $p=h_i < s$. The **double
star** of a slot $(i,j,p)$ consists of the slots in sink row $i$ or in
source column $j$. The wall factorization of `bdd_route_walls.md` at
`b0e09dd`, §4, Theorem 5 and (14), proved for $𝒩_s(T)$ in Lean as
[`MacdonaldFlow.Wall.clearedNumerator_factorization`](../../../StanleyConj/MacdonaldFlowLatticeWalls.lean),
extracts one linear factor for each slot of the double star of a wall:
the factor $1-m$ at levels $p$ through $s-1$ for a lower wall, and the
normalized factor of $1-m/\beta$ at levels up to $p$ for an upper wall.

At a lower wall in column $i$, these forced factors are the factors
$1-m$ of the slots in row or column $i$ with level at least $h_i$. The
union of these sites over all columns with $h_i < s$ is exactly
$J_s$, with each labelled site once. Thus the product of the
lower-wall factors is $𝖾(J_s)$, the factor contributed by the added
coordinates in (7). In particular, the proof that this product divides
$𝒩_s(T)$ does not need the specialized factors to be coprime.

An upper wall $m_{ijp}=1$ means that $j=i+1$ and that the columns
$i$ and $j$ overlap in $p+1$ rows. The corresponding block of $A_x$
sends $e_i$ to $y^{h_j-1-p}e_j$. Composing it on either side with an
element of $H$ gives a map with source $i$ or target $j$ that is
killed by $y^{p+1}$. Therefore $I$ is contained in the span of the
union, over the upper walls, of the slots of each double star with
level at most $p$. The coordinates of $`\beta I^*`$ give a
subcollection, with multiplicities, of the factors $1-m/\beta$ of these
slots, up to units. The subspace can be proper, so the commutator
argument alone does not give the full product of the upper-wall
factors.

For a vertical strip $A_x=0$ and $I=0$. If in addition $h_i\ge s$ for
all $i$, then $J_s=0$, and the change of ambient space only removes
linear equations. For inputs with two columns, the determinant graph
of `bdd_two_column_germ.md` can still have further equations with
independent linear terms. Formula (6) does not require a minimal
embedding.

**The Jack specialization.** The Jack specialization is a consequence
of (4). Substitute $q=1+\alpha\gamma$ and $t=1+\gamma$. The monomial
in (4) then has constant term one. Set $c:=k+n^2s$. The coefficient
of $\gamma^c$ in $𝒩_s(T)$ is $(-1)^c$ times the multidegree of the
embedding at $(\alpha,-1)$, and all lower coefficients vanish. The sign
uses the convention of
[`UnionCorr.mdegF`](../../../StanleyConj/GenTangentConeDefs.lean), in
which the multidegree is the lowest nonzero homogeneous term of the
K-polynomial after each weight $e^{\gamma}$ is replaced by
$e^{-\gamma}$ and expanded.
A single coordinate of weight $q^au^b$ that vanishes on the cone
contributes $b-a\alpha$ in degree one.

The order of $𝒩_s(T)$ in $\gamma$ is exactly $c$ for indeterminate
$\alpha$. Indeed the right side of (8) has order $2N-c$ by (7) and the
absence of trivial weights. The pairing has order at least $2N$
([`SymFun.bddPair_polynomial_with_jack_specialization`](../../../StanleyConj/BddPairPolynomial.lean)).
At $q=t$ the scalar product is the Hall inner product, and by
triangularity and orthogonality the monic Macdonald functions become
Schur functions. The pairing is then the Schur coefficient
$c^\lambda_{\mu\nu}$ times three integral hook products, with exactly
$2N$ simple vanishing factors. So the leading coefficient of the
pairing is nonzero already at $\alpha=1$. To recover the norm-cleared
Jack pairing $g_{\mu\nu;\lambda}$, restore the factor (8) and take the
coefficient of $\gamma^{2N}$ in the whole pairing. The endpoint ratio
alone may have a pole at $\gamma=0$.

## 6. Three corners and the Plücker cone

Take $\mu=\nu=(2,1)$ and $\lambda=(3,2,1)$. The three cells of
$\lambda/\nu$ share no row or column, so $n=k=3$, $s=R=1$ and every
$h_i=1$. Here $I=J_s=P_s=0$ and $e=9$, so the nested normal space $C$
is zero as well and the original ambient space $V_T$ can be kept. The
formula (4) becomes

```math
𝒩_1(T)=qt^6 K_{V_{T}}(\mathrm{TC}_{T}). \qquad\text{(12)}
```

**The geometric side.** The right side can be computed independently.
By `bdd_hook_germ.md` at `b498edc`, §1, Theorem 1, and §§2–3,
(8)–(9), the cone is the cone over the Grassmannian $\mathrm{Gr}(3,6)$
of three-dimensional subspaces of $ℂ^6$, times two free coordinates.
In detail, the hook chart at these three corners has matrices $A_x$
and $B_y$, scalars of weights $U:=q^2/u$ and $V:=u^2/q$, and two free
translations of weights $q$ and $u$. On the open chart where the first
scalar is nonzero, the Plücker coordinates are that scalar, the
entries of the first matrix, its signed complementary minors divided
by the scalar, and its signed determinant divided by the square of the
scalar. The signs do not affect the characters. The reduced closure is
the Plücker cone, which is also identified in
[`S6Plucker`](../../../StanleyConj/S6Plucker.lean). This presentation
is homogeneous in ordinary degree, so passing to the tangent cone
preserves it. The two coefficients of the characteristic polynomials
that are eliminated have weights $q$ and $u$. The ambient K-polynomial
is therefore $(1-q)(1-u)K_{\mathrm{Gr}}$, where $K_{\mathrm{Gr}}$ is
the K-polynomial of the Plücker cone in its 20 Plücker coordinates.

**Comparison with independent cell weights.** Both calculations can
be compared after replacing the weights of the three added cells by
independent weights $w_1,w_2,w_3$. The direct edge labels become
$qw_i/w_j$. Starting from the first Plücker coordinate, of weight
$U$, replacing a target index $j$ by a source index $i$ multiplies the
weight by $qw_i/(Uw_j)$. On the flow side the input is

$$ f_\mu=(t-1)(q-1)\big((qt^2-1)e_1-(t^3-1)\big), $$

from `bdd_first_column.md` at `8ee4644`, §1, (1)–(2), at $m=2$ with
one box outside the first column. The common factor $t-1$ comes from
the first input, and the duality on the elementary function of one
box contributes $(q-1)/(t-1)$.

The [checker](../../../checks/check_flow_tangent_cone.py) counts
26,732 forward points over 328 margins. It enumerates the sets of
direct edges, counts each with its multiplicity and uses conservation
to recover the other six amounts from the remaining margins. The
constant word requires all six amounts to vanish. On the geometric
side it verifies, by direct expansion, the straightening of all 35
incomparable pairs of maximal minors of a generic three by six matrix.
Each replacement strictly decreases the sorted list of column triples
in lexicographic order. Products of minors indexed by chains of
triples have distinct diagonal leading monomials, since the sorted
entries of each row determine the chain, so these products form a
basis. Splitting the chains according to whether they use a given
triple computes the numerator recursively. The two calculations give
the same Laurent polynomial in $q,u,w_1,w_2,w_3$ with 865 terms,
including the factor $qt^6(1-q)(1-u)$ on the Grassmannian side.

At the physical cell weights $(u^2,qu,q^2)$ and $(q,t)=(2,3)$ the flow
numerator is $11118272/27$. The endpoint factor $qt^4$ gives
$G_T=66709632$, in agreement with `bdd_flow_examples.md` at `99aefe1`,
§2. The example has three different dimensions: the flow polytope has
dimension 14, the cone has dimension 12, and the representation $D_s$
whose weights generate the margins has dimension 9. The margin
polytope itself has dimension five, since the row and column totals
coincide and the nine generators span that hyperplane.

## 7. A two-by-two square on a wall

Take $\mu=(2,2)$, $\nu=(2)$ and $\lambda=(2,2,2)$. Then $\lambda/\nu$
is a two-by-two square, the two chains both have length two, $s=2$
and $J_s=P_s=0$. Between the two chains $A_x$ is a single identity
map. The weight $m_{0,1,1}=1$ occurs in $D_s$. Its direction belongs
to $I$, since rescaling one chain changes this map. Setting the
Euler factor of the direct edges to zero before clearing would
therefore lose the answer.

The space $H$ consists of two by two matrices over $ℂ[y]/(y^2)$.
Commuting with the single off-diagonal matrix unit gives the span of
that matrix unit and of a difference of diagonal units, each with both
allowed powers of $y$. Thus $I$ has weights $1,u^{-1},q,q/u$. The four
added coordinates of $`\beta I^*`$ have weights $\beta,\beta u,u,u^2$.
The double star of the upper-wall slot $(0,1,1)$, through level one,
contains six slots, including two copies of each diagonal weight. Only
four of them correspond to weights of $I$.

Here $W$ is cyclic with annihilator $I_\mu$. Near a cyclic pair of
matrices the ideal is determined by the pair, and a fixed cyclic vector
remains cyclic on an open neighbourhood. To describe the slice, choose
a cyclic vector of the module and use the monomial basis that it
produces. The resulting framed chart is the Hilbert scheme chart times
a choice of basis, and forgetting the vector is smooth of relative
dimension $k$. Explicitly, first-order variations of the ideal come
from the multiplication matrices of the universal quotient in that
basis. A variation with fixed ideal is a change of basis, since the
quotient maps isomorphically onto the cyclic module. Hence the
transverse map to the Hilbert scheme chart has invertible differential.
This description shows that the framed cyclic locus is smooth and that
the transverse graph is the graph of a formal isomorphism. Its cone in
the product of the two tangent spaces is linear with normal
representation $T_\mu$. The graph condition holds on the entire cyclic
chart because ideals of distinct points are dense.

By (7) the resulting test of (4) is

```math
𝒩_2(T)=q^2t^{10}\,𝖾(T_\mu)(1-\beta)(1-\beta u)(1-u)(1-u^2). \qquad\text{(13)}
```

The checker enumerates 194,878 forward points over 65 margins. For
each set of direct edges it distributes the remaining boundary amounts
between the two intermediate vertices. Conservation determines the
total on the two internal edges, which it splits in every possible
way. It uses the four word coefficients of `bdd_kernel_flows.md` at
`fd31fdf`, §5, and restores the common factor $q-1$. After both sides
are multiplied by the common block denominator $2(1-z)^2(1+z)$, with
$z:=t/q$, the two Laurent polynomials are identical. At $(q,t)=(2,3)$
the numerator is $8377600/3$. The endpoint factor $18603/56$ gives
$G_T=927669600$.

Because of the overlap, the words of length less than two contribute
zero in the operator calculation. To test the sum including those words, the checker also
evaluates the same sum for the separated columns of
$(3,3,1,1)/(2,2)$ with the same first input. The endpoint factor
57,024 gives the pairing 25,436,542,095,360 at $(2,3)$, in agreement
with the table in `bdd_flow_examples.md` at `99aefe1`, §2.

## 8. Verification and limits

Run all the checks of this note with

```sh
python3 -B checks/check_flow_tangent_cone.py --size 12
```

The run of 14 December 2026 took eight seconds and reproduced all the
counts below.

The first check covers all 8,583 nonempty skew pairs $(\nu,\lambda)$
with $|\lambda|\le12$, of which 1,526 contain a square. For the
character calculations it also allows an empty inner diagram. For each
pair it compares the centralizer computed by linear equations with the
description of $H$ by chains, computes $E$ from simultaneous
commutation and checks the two descriptions of $F$. For all 43,464
choices of $s$ between the largest overlap of consecutive columns and
$k$, inclusive, it checks the bounds on the weights of $I$, the trivial
weights, and the sign and both exponents in (8), by comparing signed
multiplicities of binomials. These tests of the character identity do
not require a supported first input. Sections 6 and 7 describe the two
flow enumerations and the independent geometric calculations.

The [Lean comparison](lean_formalization.md) proves (3) by identifying (2)
with the cleared shift sum before the endpoint factor is restored. It
proves (8) from the prescribed balance of weights on Schur support, and
it proves (4) for every graded presentation with that balance.
[`MacdonaldFlow.Cone.ambientSpaceTheorem_holds`](../../../StanleyConj/MacdonaldFlowAmbient.lean)
proves (4) under the hypotheses of §1. The
[Lean construction](lean_formalization.md#constructing-the-presentation)
proves the required bound on the weights directly on the framed chart,
using the differential of the same relation for the second column as
in §3, and obtains the character (6) by cancelling the frame weight by
weight. The signed Pieri sum in
[`MacdonaldFlowPieri`](../../../StanleyConj/MacdonaldFlowPieri.lean)
uses weights different from those of (2). The Lean proof of (1) uses
the two theorems of Haiman listed in
[`UnionFKTheorem`](../../../StanleyConj/UnionFKTheorem.lean).

The [one-vertex resolution](one_vertex_resolution.md) gives the
internal weights and the cancellation outside the margin polytope for
the hook input with $R=1$ and a vertical strip. It gives the minimal
Tor character for the three corners of §6. A free complex for the
general block weights and for the change of frame in (6) is open.
