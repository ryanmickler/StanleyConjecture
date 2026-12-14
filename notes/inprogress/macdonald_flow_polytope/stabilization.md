# Stabilizing a free resolution to realize the flow fibres

**13 December 2026. Lean status as of 14 December 2026.** This note
reduces the [flow resolution conjecture](one_vertex_resolution.md#9-the-flow-resolution-conjecture)
to two conditions on a triple and gives arguments for both. For a
triple $T=(\mu,\nu;\lambda)$ with nonempty inputs and positive
ordinary Littlewood–Richardson coefficient, the conjecture asks for a
finite graded free resolution of the coordinate ring of the union
tangent cone $\mathrm{TC}_T$, in the ambient representation $𝒱_s$ of
the [ambient theorem](ambient_theorem.md#3-changing-the-ambient-space-of-the-actual-cone),
whose free generators are assigned to the fibres of the flow polytope.
The generators assigned to a fibre must have the alternating character
prescribed by the flows in that fibre. Section 1 gives the definitions.

1. **Criterion. Lean proof.** For one triple, a labelled resolution
   exists if and only if two conditions hold. The cone must have a
   presentation in $𝒱_s$ that satisfies the ambient identity and has a
   finite graded free resolution. The sum of the flow weights in every
   fibre must be an integral Laurent polynomial in $q$ and $u:=t^{-1}$.
   This is
   [`MacdonaldFlow.Cone.hasFlowResolution_iff_integralFibres`](../../../StanleyConj/MacdonaldFlowCriterion.lean).
   The version for all triples is
   [`MacdonaldFlow.Cone.flowResolutionConjecture_iff_integralFibres`](../../../StanleyConj/MacdonaldFlowCriterion.lean).
   The proof adds identity pairs to a given resolution (§§2–3). An
   identity pair is a direct summand consisting of two free generators of
   equal shift in adjacent homological degrees, with the identity as
   differential. The proof uses no support hypothesis and gives no
   minimal resolution.
2. **Reduction to two hypotheses. Lean proof.**
   [`MacdonaldFlow.Cone.flowResolutionConjecture_of_freeDiagrams`](../../../StanleyConj/MacdonaldFlowDiagramCriterion.lean)
   deduces the conjecture from `AmbientSpaceTheorem`,
   `GradedResolutionTheorem` and `FreeDiagramFormula` (§5). The first is
   proved by
   [`MacdonaldFlow.Cone.ambientSpaceTheorem_holds`](../../../StanleyConj/MacdonaldFlowAmbient.lean),
   whose only transitive admissions are two cited theorems of Haiman.
   The other two are explicit hypotheses in Lean. Neither is admitted.
3. **The two hypotheses. Written arguments.** Section 4 derives the
   integrality of every fibre sum from two written theorems in notes on
   the unpushed branch `codex/bdd-circular-lattice`. Section 5 gives the
   standard proof of the graded resolution theorem. With these written
   inputs, the conjecture holds for every triple with nonempty inputs and
   positive ordinary Littlewood–Richardson coefficient. This conclusion
   is a written proof. Lean does not verify the two hypotheses.
4. **No minimal labelled resolution for the square. Exact computation
   and written deduction.** For $T=((2,2),(2);(2,2,2))$ every labelled
   resolution has at least 6,331,634 free generators. The minimal
   resolution has 4,096 (§6).

Section 5 lists the Lean declarations. The
[construction record, §7](construction_record.md#7-stabilization-and-integral-fibres)
records the build of these modules and a `#sorry_deps` check showing
that the twelve declarations proved in them have no transitive
admissions.

## 1. What the labels require

**The triple.** Write $T=(\mu,\nu;\lambda)$ in row notation, with
$k:=|\mu|$ and $N:=|\lambda|$. Diagrams are in French notation. A
growing column is a column of $\lambda$ that contains a cell of
$\lambda/\nu$. Let $n$ be the number of growing columns. Put
$R:=k-\mu'_1$, the number of cells of $\mu$ outside its first column,
and $s:=\mu'_2$, the height of the second column of $\mu$. Set
$u:=t^{-1}$ and $\beta:=qu$. Let $a(\mu)$ be the sum of the arm lengths
of the cells of $\mu$. The monomial

$$ C_\mu:=q^{a(\mu)}t^{k(k+1)/2} $$

is the factor in the [ambient theorem, (4)](ambient_theorem.md#1-the-two-formulas-and-the-result).
In Lean it is `MacdonaldFlow.coneMonomial`.

**The physical nodes.** Number the columns of $\lambda$ from zero. For
growing columns $`i`$ and $`j`$ put $`V_i:=\nu'_{i+1}`$ and
$`L_j:=\lambda'_{j+1}`$. The physical nodes of the
[ambient theorem, §2](ambient_theorem.md#2-the-direct-edges-and-the-chain-maps)
are

$$ Z_i:=q^{1+i}u^{1+V_i},\qquad X_j:=q^{-j}u^{-L_j}. $$

For $0\le p < s$ the direct slot $(i,j,p)$ has the monomial

$$ m_{ijp}:=u^p Z_i X_j=q^{1+i-j}u^{V_i-L_j+1+p}. $$

**The flow polytope.** Use the network of
[Three ways to compute a Macdonald pairing, §2](three_computations.md#2-where-the-polytope-comes-from).
It has $n$ sources $X_j$, $n$ sinks $Z_i$ and $R$ ordered intermediate
vertices. Boundary edges join the sources and sinks to the intermediate
vertices. Internal edges go forward between intermediate vertices. For
each source $j$, sink $i$ and level $p$ there is a direct edge of
capacity one, the direct slot $(i,j,p)$. A forward flow $F$ is an
integral flow on these edges that is conserved at every intermediate
vertex. Its sink margins $r=r(F)$ and source margins $c=c(F)$ are the
totals arriving at each sink and leaving each source. The flow is
feasible if $(r,c)$ are the row and column sums of a table with entries
between $0$ and $s$. Such a table is a return table. It witnesses
feasibility and is not part of the flow. The set of feasible forward
flows is $𝒫_{n,R,s}\cap ℤ^{ℰ}$, where $ℰ$ is the set of forward edges.

The direct mask $P(F)$ of a forward flow is the set of its occupied
direct slots. Let $W_\mu(F)$ be the signed edge and block weight of
[the ambient theorem, (2)](ambient_theorem.md#1-the-two-formulas-and-the-result),
including the input coefficients of the first input $\mu$.

**Fibres and through margins.** A fibre $b$ is a triple $(P,r,c)$ of a
direct mask and two margins attained by some feasible forward flow. The
flows in $b$ are the feasible forward flows with this mask and these
margins, each counted once whatever the number of return tables. The
physical sum of the fibre is

$$ N_b:=\sum_{F\in b}W_\mu(F)Z^{r}X^{c}, $$

with the node monomial evaluated at the physical nodes. Let $r(P)$ and
$c(P)$ count the slots of $P$ at each sink and at each source. The
through margins of $b$ are

$$ (\rho,\sigma):=\big(r-r(P),c-c(P)\big). $$

They are the totals routed through the intermediate vertices, in sink,
source order. In Lean a fibre is `MacdonaldFlow.Fibre`, its sum is
`MacdonaldFlow.Cone.fibreSum` and its through margins are
`MacdonaldFlow.Cone.through`, all in
[MacdonaldFlowCone](../../../StanleyConj/MacdonaldFlowCone.lean).

**Labelled resolutions.** Let $A$ denote the polynomial ring on $𝒱_s$.
Every coordinate has two torus exponents, for $q$ and $u$, and ordinary
degree one. A free generator $g$ of a graded free $A$-module complex has
a homological degree $i_g$ and a refined weight: two torus exponents
$a_g,d_g$ and an ordinary degree. A labelling assigns to each free
generator $g$ a feasible fibre $b(g)$. It realizes the weights if every
feasible fibre satisfies

$$ N_b=C_\mu\sum_{b(g)=b}(-1)^{i_g}q^{a_g}u^{d_g}. $$

The exterior shift of a mask $P$ adds $|P|$ to the homological degree
and to the ordinary degree, and adds the torus exponents of
$\prod_{(i,j,p)\in P}m_{ijp}$. The labelling satisfies the exterior
condition if for each pair $(\rho,\sigma)$ of through margins there is
one multiset of homological degrees and refined weights such that, at
every feasible fibre with these through margins, the generators
labelled by that fibre form this multiset translated by the exterior
shift of its mask. This compares lists of generators before taking
alternating signs. The two conditions are `RealizesWeights` and
`ExteriorLabels` in
[MacdonaldFlowCone](../../../StanleyConj/MacdonaldFlowCone.lean).

[`MacdonaldFlow.Cone.HasFlowResolution`](../../../StanleyConj/MacdonaldFlowCone.lean)
asks for a presentation of the cone in $𝒱_s$ (`Cone.Presentation`), a
finite graded free resolution of its coordinate ring and one labelling
that satisfies the exterior condition and realizes the weights for
every Macdonald family. A Macdonald family is a family of symmetric
functions with the defining properties of the monic Macdonald
polynomials (`SymFun.IsMacdonaldP`). By Macdonald, *Symmetric Functions
and Hall Polynomials*, 2nd ed. (1995), VI (4.7), p. 322, there is
exactly one. Lean proves this as
`SymFun.macdonald1995_vi_eq_4_7_exists_unique`.
[`MacdonaldFlow.Cone.FlowResolutionConjecture`](../../../StanleyConj/MacdonaldFlowCone.lean)
asks for `HasFlowResolution` for every triple with nonempty inputs and
positive ordinary Littlewood–Richardson coefficient.

**Criterion.** For a fixed triple a labelled resolution exists if and
only if both of the following hold.

1. The scheme-theoretic union tangent cone has a presentation in $𝒱_s$
   that satisfies the ambient identity below for every Macdonald family,
   and its coordinate ring has a finite graded free resolution.
2. Every feasible fibre has $N_b\in ℤ[q^{\pm1},u^{\pm1}]$.

The ambient identity is

$$ \sum_b N_b=C_\mu K_{𝒱_s}(\mathrm{TC}_{T}), $$

where $K_{𝒱_s}$ is the K-polynomial in the coordinates of the
presentation. Its left side is the cleared flow numerator
$𝒩_s(T)$ of the [ambient theorem, (2)](ambient_theorem.md#1-the-two-formulas-and-the-result).
The two conditions are
[`MacdonaldFlow.Cone.ResolvedAmbient`](../../../StanleyConj/MacdonaldFlowReduction.lean)
and [`MacdonaldFlow.Cone.IntegralFibres`](../../../StanleyConj/MacdonaldFlowCriterion.lean).

Necessity follows by forgetting the labels and computing the
K-polynomial by exactness, which gives the first condition. The
prescribed sum on each fibre is $C_\mu$ times a signed sum of monomials,
so it is integral. Sections 2 and 3 prove sufficiency.

## 2. Separating the masks

A routing is a forward flow with no occupied direct slot. For a pair
$(\rho,\sigma)$ let $H(\rho,\sigma)$ be the sum of the signed edge and
block weights, including the input coefficients, over the routings with
sink margins $\rho$ and source margins $\sigma$ that arise by erasing
the direct mask of a feasible forward flow. The node monomial is
excluded. For every feasible fibre $b=(P,r,c)$ with through margins
$(\rho,\sigma)$,

$$ N_b=Z^\rho X^\sigma H(\rho,\sigma)\prod_{(i,j,p)\in P}(-m_{ijp}). $$

A direct slot $(i,j,p)$ contributes the edge weight $-u^p$ and the node
factor $Z_iX_j$, whose product is $-m_{ijp}$. It remains to match the
flows in $b$ with the routings. Erasing the direct edges of a flow in
$b$ leaves the flow on every other edge unchanged, so it gives a routing
with margins $(\rho,\sigma)$. Conversely, take any routing with these
margins that comes from some feasible flow. Restoring the mask $P$
gives the total margins $(r,c)$, so a return table for any flow of $b$
also works for the restored flow. These two operations are inverse
bijections. The erased routing need not have a return table of its own.
In Lean, `MacdonaldFlow.Cone.routings` takes the image of the feasible
flows under erasure and then fixes the margins, and
[`MacdonaldFlow.Cone.fibreSum_eq_routingSum`](../../../StanleyConj/MacdonaldFlowRouting.lean)
proves the displayed identity.

**Signed lists.** Assume the second condition of §1. A pair of through
margins is reachable if it is the pair of some feasible fibre. For each
reachable pair choose one feasible fibre with these through margins.
Divide its sum $N_b$ by the signed mask monomial and by $C_\mu$. Both are
units in $ℤ[q^{\pm1},u^{\pm1}]$, also when some $m_{ijp}$ equals one. The
quotient $Z^\rho X^\sigma H(\rho,\sigma)/C_\mu$ depends only on
$(\rho,\sigma)$. Write it as a list with one generator of torus
exponents $(a,d)$ for each copy of $q^a u^d$, in homological degree zero
for a positive coefficient and one for a negative coefficient. Give every
generator in the list ordinary degree zero. The Lean statements quantify
over every Macdonald family. Since there is exactly one, the lists can be
chosen before the family is supplied (`IntegralFibres.fibreExpansion`).

For each feasible fibre, translate the list of its through margins by
the exterior shift of its mask. The resulting lists satisfy the exterior
condition, and their signed characters equal $N_b/C_\mu$ for every
feasible fibre $b$. This is
[`MacdonaldFlow.Cone.FibreExpansion`](../../../StanleyConj/MacdonaldFlowReduction.lean).

## 3. Realizing the lists by a single exact complex

**The saturated fibre.** Suppose $R>0$ and choose one intermediate
vertex. Send $ns$ units from each source to it and $ns$ units from it to
every sink, with no other flow. The table with every entry equal to $s$
is a return table. Call the fibre of this flow $b_0$. Its mask is empty
and its through margins are $ns$ at every endpoint. No other feasible
fibre has these through margins, since a return table bounds each sink
margin by $ns$, so no direct slot can be occupied. When $R=0$ the first
input is a single column, so $s=0$, and the zero flow gives the required
fibre. This is
[`MacdonaldFlow.Cone.exists_saturated`](../../../StanleyConj/MacdonaldFlowSaturation.lean).
The uniqueness concerns the fibre at these through margins. The fibre
$b_0$ can contain many routings.

**Adding identity pairs.** Start with the graded resolution in the first
condition of §1 and give every one of its generators the label $b_0$.
For each generator of refined weight $w$ in homological degree $d$
requested by §2 at a label $b\ne b_0$, add the direct summand

```math
0\longrightarrow A(-w)\xrightarrow{\ 1\ }A(-w)\longrightarrow 0
```

in homological degrees $d+1$ and $d$. Label the copy in degree $d$ by
$b$ and the copy in degree $d+1$ by $b_0$. For $d=0$ the augmentation is
zero on the new summand. The identity map is homogeneous for the two
torus gradings and the ordinary grading. The direct sum is exact in
every refined weight and has one polynomial-linear differential in each
homological degree. Only finitely many pairs are needed. In Lean these
steps are
[`MacdonaldFlow.FreeTerms.Pair.resolution`](../../../StanleyConj/MacdonaldFlowStabilization.lean)
and [`MacdonaldFlow.FreeTerms.prescribe_profiles`](../../../StanleyConj/MacdonaldFlowStabilization.lean).

Every fibre other than $b_0$ now has exactly the list of §2. Take the
actual multiset of generators at $b_0$ as the list for its through
margins. Its mask is empty and no other fibre has these through margins,
so the exterior condition holds before taking alternating characters.
Adding identity pairs does not change the total alternating character.
Subtracting the identities at all other fibres from the ambient identity
gives the identity at $b_0$ (`MacdonaldFlow.Cone.realizesWeights_of_except`).
This proves sufficiency. The whole construction is
[`MacdonaldFlow.Cone.hasFlowResolution_of_expansion`](../../../StanleyConj/MacdonaldFlowReduction.lean).

The labelling prescribes the generators. It places no restriction on
which labels a differential can join, and the construction uses
identity maps between the saturated fibre and every other fibre.

## 4. Integral fibres from the free diagram formula

This section gives the written argument for the second condition of §1.
It works with independent node variables $X_j,Z_i$ and substitutes the
physical nodes only at the end. It uses four notes on the unpushed local
branch `codex/bdd-circular-lattice`. They are not on this branch and can
be read with `git show <commit>:notes/<file>.md`.

**The first input.** Let $`h:=\mu'_1`$ be the height of the first column
of $`\mu`$ and let $`\tau`$ be the partition left after deleting that column,
so $`\ell(\tau)=s`$. The note `bdd_first_column.md`, *The first column as
a polynomial parameter* (commit `8ee4644`), §1, Theorem, (1)–(2),
constructs symmetric functions $`f_{\tau,d}(z)`$ of degree $`d`$, polynomial
in $z$, and their Macdonald duals $C_{\tau,d}(z)$. Its §2, (3), gives the
recursion and its §§3–4 prove that both have coefficients in
$ℤ[q,t,z]$ in the elementary basis. Let $`g_j(\,\cdot\,;t,q)`$ be the
one-row dual Macdonald function. In the conventions of
`bdd_triple_kernel.md`, *A lattice sum for every integral Macdonald
pairing* (commit `f8eca6e`), §1, (2), the first input is expanded as

```math
(-1)^k J_{\mu'}(W;t,q)=\sum_{d=0}^{k-h} f_d(W)\,g_{k-d}(W;t,q),
\qquad
f_d=\Big(\prod_{i=1}^{h-s}(t^i-1)\Big)\,C_{\tau,d}(t^{h-s}).
```

Thus the coefficient of the large dual Pieri generator $g_{k-d}$ is
$f_d$, and its coefficients in products of elementary functions lie in
$ℤ[q,t]$. Let $f_\mu:=\sum_d f_d$.

The input coefficients in Lean come from
[MacdonaldFlowInput](../../../StanleyConj/MacdonaldFlowInput.lean) and
follow the same recursion. Multiplying the monic Macdonald polynomial of
$\tau$ by the large elementary generator gives the leading vertical
strip with coefficient one. Subtract every other strip with its Pieri
coefficient. Each skipped output has fewer cells outside the first
column. This recursion is `MacdonaldFlow.firstCoeff`, with the horizontal
expansion `MacdonaldFlow.horizontalCoeff` at the leading term.
Multiplication by the reversed hook product in `MacdonaldFlow.inputCoeff`
gives the integral normalization. At each skip the ratio of reversed hook
products gives the factor in (3) of the first-column note after removing
the displayed first-column products. Macdonald duality turns each small
horizontal generator into an elementary generator. Hence the word
coefficients in Lean are those of $f_\mu$, also when the decomposition at
a single height is not unique. This comparison is a written argument.

**Comparing coefficients.** Theorem 1 in §1 of `bdd_kernel_flows.md`,
*Flow polytopes for arbitrary inputs and a positive formula for two
shifts* (commit `fd31fdf`), states that the sum over integral flows of
the edge and block weights of a word equals the coefficient of
$Z^\rho X^\sigma$ in the unbounded kernel $ℋ_n$ of that word. For the
input $f_\mu$ every word uses the common network: positions it does not
use have zero flow, and its forbidden internal edges have weight zero. The
weight vanishes on flows violating either condition. For reachable
through margins, the bijection of §2 includes every routing with these
margins. Since the network is acyclic, the flow on each forward edge is at
most the common total, and the return table imposes no further restriction.
Therefore $H(\rho,\sigma)$ is the coefficient of $Z^\rho X^\sigma$ in
$ℋ_n[f_\mu]$.

Theorem 1 in §1, (1)–(2), of `bdd_lattice_diagrams.md`, *Lattice
diagrams for every Macdonald triple* (commit `1a5ac5d`), with the proof
in its §§2–3, writes the same kernel as a sum over diagrams $D$. A
lattice site is a triple $(i,j,p)$ of a sink, a source and a level
$0\le p < s$, and a diagram is a set of the $n^2s$ lattice sites. These
sites are independent of the physical cells. The exchange rule of that
note uses only addition and multiplication in $ℤ[\beta]$ on each
elementary word. With the input $f_\mu$ the diagram coefficients $a_D$
therefore lie in $ℤ[q,t,t^{-1}]$. For a set $S$ of sites put
$b_S:=\sum_{D\supseteq S}a_D$ and write $\eta:=1-\beta^{-1}$. A site at
level $p$ contributes the series

$$ 1+\eta\sum_{l\ge1}(u^p Z_i X_j)^l. $$

For a table $\theta=(\theta_{ijp})$ of nonnegative integers on the sites
let $S(\theta)$ be its support. Taking the coefficient of
$Z^\rho X^\sigma$ gives

```math
H(\rho,\sigma)=\sum_{\theta\ \text{with margins}\ (\rho,\sigma)}
  b_{S(\theta)}\,\eta^{|S(\theta)|}\,u^{\sum_{i,j,p}p\,\theta_{ijp}} .
```

Each entry of $\theta$ is bounded by the total sink margin, so the sum
is finite. In Lean this finite formula is
[`MacdonaldFlow.Cone.diagramCoefficient`](../../../StanleyConj/MacdonaldFlowDiagramCriterion.lean),
with sites indexed in source, sink, level order. Thus $H(\rho,\sigma)$
is an integral Laurent polynomial. Only now substitute the physical
nodes and restore the direct mask as in §2. No geometric series is
evaluated at a pole. This proves integrality for each fibre separately.

The two theorems above are written results. Their comparison for the
first-column input is the Lean hypothesis
[`MacdonaldFlow.Cone.FreeDiagramFormula`](../../../StanleyConj/MacdonaldFlowDiagramCriterion.lean).
It asks for one family of integral diagram coefficients that works for
all reachable through margins at fixed first input and fixed $n$.
[`MacdonaldFlow.Cone.FreeDiagramFormula.integralFibres`](../../../StanleyConj/MacdonaldFlowDiagramCriterion.lean)
proves that it implies `IntegralFibres`.

## 5. Geometric inputs and Lean status

**Ambient comparison.** Use the [ambient theorem](ambient_theorem.md),
§§1–4, equations (4), (6) and (10), for triples with nonempty inputs and
positive ordinary Littlewood–Richardson coefficient. The linear
embedding of the scheme-theoretic cone preserves the ordinary grading.
Its ambient representation has dimension $2|\lambda|+k+n^2s$. Let $M$ be
the mixed hook character, $D$ the character of the endomorphisms of the
skew module over $ℂ$, $D_s$ the character of the direct slots and
$V_{T}$ the tangent space of the product of the three Hilbert schemes at
the monomial triple. Equation (10) and the trace identity of the
ambient theorem, §3, give

$$ 𝒱_s+M+qD=V_{T}+D_s+\beta D. $$

This is the character required by `Cone.Presentation`. The identity of
§1 is (4) of the ambient theorem. Its left side excludes the endpoint
factor that converts the cleared numerator into the integral Macdonald
pairing. In [MacdonaldFlowAmbient](../../../StanleyConj/MacdonaldFlowAmbient.lean),
[`MacdonaldFlow.Cone.threeEqualities_exists`](../../../StanleyConj/MacdonaldFlowAmbient.lean)
constructs one such presentation and proves the three equalities of the
[Lean comparison](lean_formalization.md#the-three-equalities) for every
Macdonald family. Its only transitive admissions are the two cited
theorems of Haiman used for [Claim K](../../grojnowski_union/k_theoretic_union_theorem.md#from-the-theorem-to-claim-k),
listed in the [dependency record](lean_formalization.md#scope-and-proof-dependencies).

**Ordinary graded resolution.** Let $A$ be a polynomial ring over $ℂ$ in
finitely many variables $x_1,\ldots,x_\ell$ of ordinary degree one, each
with two arbitrary torus exponents. Write $J$ for the ideal generated by
all the variables. For a homogeneous quotient, start with its minimal
graded free cover. At each step, lift a homogeneous basis of $M/JM$ for
the current module $M$. The lifts generate $M$ by induction on ordinary
degree, since $M$ is bounded below. All kernels are graded and finitely
generated by Noetherianity. Each kernel lies in $J$ times the preceding
free module, since the cover is an isomorphism modulo $J$.

For finiteness, tensor the resulting resolution with the Koszul complex
of the variables. The Koszul complex resolves $A/J$, since each variable
is a nonzero divisor modulo the previous ones. Both complexes consist of
free modules and the double complex lies in the first quadrant. Taking
homology first in the resolution direction leaves the Koszul complex
tensored with the original quotient, so the total homology vanishes
above degree $\ell$. Taking homology first in the Koszul direction leaves
the resolution modulo $J$, with zero differentials. In each computation
one row or column remains after the first step, and the diagonals are
finite. Hence there are no free generators in homological degree above
$\ell$. This is the standard proof of Hilbert's syzygy theorem for graded
modules. Restricting the maps to each refined weight gives the required
exact sequences with common polynomial-linear maps. In Lean the
statement is the hypothesis `MacdonaldFlow.Cone.GradedResolutionTheorem`.

**Formalization.** The statements use
`MacdonaldFlow.Cone.FlowResolutionConjecture` as stated in
[one_vertex_resolution.md, §9](one_vertex_resolution.md#9-the-flow-resolution-conjecture).
All declarations below are in the namespace `MacdonaldFlow`.

| Module | Result |
| --- | --- |
| [MacdonaldFlowStabilization](../../../StanleyConj/MacdonaldFlowStabilization.lean) | `FreeTerms.Pair.resolution` adds one identity pair. `FreeTerms.prescribe_profiles` realizes arbitrary lists of generators away from one label. |
| [MacdonaldFlowSaturation](../../../StanleyConj/MacdonaldFlowSaturation.lean) | `Cone.exists_saturated` gives the saturated fibre of §3. |
| [MacdonaldFlowReduction](../../../StanleyConj/MacdonaldFlowReduction.lean) | `Cone.hasFlowResolution_of_expansion` constructs the labelled resolution from the ordinary resolution, the ambient identity and the signed lists. `Cone.flowResolutionConjecture_iff` states the resulting equivalence for all triples. |
| [MacdonaldFlowRouting](../../../StanleyConj/MacdonaldFlowRouting.lean) | `Cone.fibreSum_eq_routingSum` proves the mask factor of §2. |
| [MacdonaldFlowCriterion](../../../StanleyConj/MacdonaldFlowCriterion.lean) | `Cone.hasFlowResolution_iff_integralFibres` and `Cone.flowResolutionConjecture_iff_integralFibres` prove the criterion of §1 for one triple and for all triples. |
| [MacdonaldFlowDiagramCriterion](../../../StanleyConj/MacdonaldFlowDiagramCriterion.lean) | `Cone.flowResolutionConjecture_of_freeDiagrams` deduces the conjecture from the three hypotheses. `Cone.flowResolutionConjecture_iff_ambientSpaceTheorem` proves its equivalence with `Cone.AmbientSpaceTheorem` under the other two hypotheses. |

Applying `Cone.flowResolutionConjecture_of_freeDiagrams` with
`Cone.ambientSpaceTheorem_holds` leaves two hypotheses.
`Cone.GradedResolutionTheorem` supplies finite graded free resolutions
before labelling. `Cone.FreeDiagramFormula` asks for one integral
coefficient family for all reachable margins at fixed first input and
fixed $n$. Lean proves that this formula implies `Cone.IntegralFibres`.
Neither hypothesis is admitted.

## 6. The square excludes minimality

Take $T=((2,2),(2);(2,2,2))$, so $k=4$, $n=2$ and $s=2$. The
[ambient theorem, §7](ambient_theorem.md#7-a-two-by-two-square-on-a-wall)
shows that the cone is linear of codimension $k+n^2s=12$ in $𝒱_2$. Its
normal weights are the eight tangent weights of the Hilbert scheme at
$(2,2)$ and $\beta,\beta u,u,u^2$. Hence the minimal resolution is a
Koszul complex with $2^{12}=4096$ generators in total. Any presentation
in the prescribed ambient dimension has the same minimal ranks: its
graded quotient is a polynomial ring generated in degree one, so after a
linear change of coordinates the kernel is generated by independent
linear forms.

Each free generator contributes one signed monomial to one fibre.
Therefore the sum of the absolute values of the coefficients of the
Laurent polynomial $N_b/C_\mu$ in $q$ and $u$ is a lower bound for the
number of generators labelled $b$. Dividing by $C_\mu$ or by a signed
mask or node monomial does not change this sum. The bound uses that $q$
and $u$ are independent. It does not use the exterior condition.

The [checker](../../../checks/check_flow_tangent_cone.py), run from the
repository root as

```sh
python3 -B checks/check_flow_tangent_cone.py --size 13
```

enumerates 194,878 forward flows, 4,624 fibres and 85 distinct pairs of
through margins for this triple. The run is recorded in the
[construction record, §7](construction_record.md#7-stabilization-and-integral-fibres). It divides the cleared
coefficients exactly over the integers. At the saturated pair, with
through margins $(4,4)$ at both the sinks and the sources, the sum of the
absolute values of the coefficients is **41,226**. Over all fibres it is
**6,331,634**. The single saturated fibre already needs more generators
than the whole minimal resolution.

Starting with the Koszul resolution, the construction of §3 adds
6,290,408 identity pairs. The result has
4,096 + 2 · 6,290,408 = **12,584,912** generators. The script
computes ranks and characters with multiplicities and verifies the
identity at the saturated fibre with $C_\mu=q^2 t^{10}$. Exactness
follows from the direct sum construction. The script does not construct
matrices. These counts are exact computations.

The labels alone therefore determine neither the maps nor the minimal
Betti characters. It is open whether the differential can be constructed
from specified operations on the flows. A requirement of minimality would
already exclude this square.
