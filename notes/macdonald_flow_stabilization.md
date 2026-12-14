# Stabilizing a free resolution to realize the flow fibres

**13 December 2026.** For every triple with nonempty inputs and
positive ordinary Littlewood–Richardson coefficient, the flow resolution
of [§9 of the resolution note](macdonald_flow_resolution.md) exists,
given the written ambient and kernel identities below. The proof uses
the freedom to add two-term identity complexes. It constructs actual
differentials over the ambient polynomial ring. The labelling specifies
the generators, with no restriction on which labels a differential
can join.

**Lean status on 14 December.** Lean proves the equivalence in §1,
the implication from the three inputs in §5 and the ambient comparison.
The [proof of the comparison](inprogress/flow-geometry/triangle.md)
applies to every positive ordinary Littlewood–Richardson multiplicity
with both inputs nonempty. The ordinary graded resolution theorem
and the free diagram formula have written arguments and remain
explicit Lean hypotheses. Section 6 gives an obstruction to requiring
minimality using an exact computation for the square.

## 1. What the labels require

Write $T=(\mu,\nu;\lambda)$, $k:=|\mu|$, $n$ for the number of
growing columns, $R:=k-\mu'_1$ and $s:=\mu'_2$. Set $u:=t^{-1}$,
$\beta:=qu$ and let $a(\mu)$ be the sum of the arm lengths in
the physical diagram of $\mu$. The common monomial is

$$ C_\mu:=q^{a(\mu)}t^{k(k+1)/2}. $$

A fibre b specifies a direct mask P and the total sink and source
margins. Let $N_b$ be the sum of the physical edge weights in the
fibre, including its node monomial. Count each forward flow once,
independently of the number of possible return tables. Removing
the mask gives the **through margins** $(\rho,\sigma)$ in sink,
source order.

**Criterion.** For a fixed triple a labelled resolution exists
if and only if both conditions hold.

1. The scheme-theoretic union tangent cone has a presentation in
   the prescribed ambient representation, satisfying the ambient
   identity, with a finite graded free resolution.
2. Every feasible fibre has $N_b\in\mathbb Z[q^{\pm1},u^{\pm1}]$.

The identity required in the first condition is

$$ \sum_b N_b=C_\mu K_{\mathcal V_s}(\mathrm{TC}_{T}). $$

The conditions are `ResolvedAmbient` and `IntegralFibres` in
`MacdonaldFlow.Cone`. The original `HasFlowResolution` also
requires a single labelling for every Macdonald family. For
each pair of through margins there must be one multiset of
homological degrees and refined weights. At every feasible mask
with these through margins the generator multiset must be the
translation of that list by the exterior shift of the mask.

Necessity follows by forgetting the labels and computing the
K-polynomial by exactness. The prescribed sum on each fibre is
a signed sum of monomials times $C_\mu$, hence integral.

## 2. Separating the masks

Use the physical nodes of the [ambient note](macdonald_flow_tangent_cone.md),
§2. In zero-based physical columns i and j, write $V_i:=\nu'_{i+1}$
and $L_j:=\lambda'_{j+1}$. The level p of a direct slot satisfies
$0\le p < s$. Its unsigned monomial is

$$ m_{ijp}:=u^p Z_i X_j=q^{1+i-j}u^{V_i-L_j+1+p}. $$

Write $H(\rho,\sigma)$ for the sum of the signed edge and block
weights including the input coefficients, with no direct slots
and with the given through margins. The node monomial is excluded.
For every feasible b,

$$ N_b=Z^\rho X^\sigma H(\rho,\sigma)\prod_{(i,j,p)\in P}(-m_{ijp}). $$

Indeed, erasing the direct edges leaves all intermediate throughputs
unchanged. Fix any mask occurring at these through margins.
Restoring it to any such routing gives the same total margins,
so a return table for the original witness works again. This is a
bijection. The erased routing need not admit a bounded return table
by itself. In Lean, `routings` takes the image under erasure first
and then filters by through margins.

Assume the second condition of §1. Choose one feasible mask per
reachable pair of through margins. Divide its fibre sum by the
signed mask monomial and by $C_\mu$. Both are Laurent units, even
when a slot has weight one. Represent the quotient by a list with
one generator of torus weight $(a,d)$ per copy of $q^a u^d$,
in homological degree zero for a positive coefficient and one for
a negative coefficient. Assign ordinary degree zero to this list.
Uniqueness of the Macdonald family makes this choice independent
of the family supplied later.

For each feasible mask, add its cardinality to both the homological
and ordinary degrees and add the torus exponents of its slots.
This gives lists with the required exterior translations and
the correct signed characters for every b.

## 3. Realizing the lists by a single exact complex

For $R>0$, choose one intermediate vertex. Send $ns$ units from
each source to it and $ns$ units from it to every sink. The
constant return table with entry s is a witness. Call the fibre
with these through margins and empty mask $b_0$. No other mask
is possible there, since the bound on the return table already
limits each sink to $ns$. When $R=0$, also $s=0$ and the zero
flow gives the required fibre. This proves `exists_saturated`.
The uniqueness concerns the fibre at its through margins. There
can be many individual routings in that fibre.

Start with the graded resolution in the first condition of §1.
Give every original generator label $b_0$. Let A be the ambient
polynomial ring. For each requested generator of refined weight
w in homological degree d at a label $b\ne b_0$, add a direct
summand

$$ 0\longrightarrow A(-w)\xrightarrow{\ 1\ } A(-w)\longrightarrow 0 $$

in degrees $d+1,d$. Label the lower copy b and the upper copy
$b_0$. For $d=0$ the new summand maps by zero under the
augmentation. The identity is homogeneous for all three
gradings. Taking the direct sum preserves exactness in every
weight and gives one polynomial-linear differential in each
homological degree. Only finitely many pairs are required.

All profiles away from $b_0$ now equal the lists from §2.
Use the actual multiset at $b_0$ as the base list at its
through margins. The mask there is empty and no other fibre
uses this list. This proves the exterior condition before
taking Euler characters. The total Euler character is unchanged.
Subtract the other fibre identities from the ambient identity to
obtain the missing one at $b_0$. This proves sufficiency.

## 4. Integral fibres from the free diagram formula

Here is the written argument for the second condition of §1.
It works before choosing physical nodes. The cited notes on other
local branches can be read with `git show <commit>:notes/<file>.md`.

**First input.** Delete the first column of height h from $\mu$
to obtain $\tau$. Use *The first column as a polynomial parameter*,
`8ee4644:notes/bdd_first_column.md`, §1, (1)–(2), §2, (3) and
the integrality proof in §§3–4. In the conventions of *A lattice
sum for every integral Macdonald pairing*,
`f8eca6e:notes/bdd_triple_kernel.md`, §1, (2), the coefficient of
the large dual Pieri generator of index $k-d$ is

$$ f_d=\left(\prod_{i=1}^{h-s}(t^i-1)\right) C_{\tau,d}(t^{h-s}). $$

Its elementary coefficients are integral in q and t.
The comparison with [MacdonaldFlowInput](../StanleyConj/MacdonaldFlowInput.lean)
uses the recursion. Multiplying the monic polynomial for $\tau$
by the large elementary generator gives the leading vertical
strip with coefficient one. Subtract every other strip with its
Pieri coefficient. Each skipped output has fewer cells outside
the first column. This is `firstCoeff`, with the horizontal
expansion `horizontalCoeff` at the leading term. Multiplication
by the reversed hook product in `inputCoeff` gives the integral
normalization. At each skip the ratio of reversed hook products
gives the factor in (3) after removing the displayed first-column
products. Applying Macdonald duality turns each small horizontal
generator into an elementary generator. Thus the word coefficients
are the ones for the sum of the $f_d$, even when the decomposition
at a single height is nonunique.

**Comparing coefficients.** Work in independent node variables.
By *Flow polytopes for arbitrary inputs and a positive formula for
two shifts*, `fd31fdf:notes/bdd_kernel_flows.md`, §1, Theorem 1,
$H(\rho,\sigma)$ is the coefficient of $Z^\rho X^\sigma$ in the
unbounded kernel for this input. In fact each graph of a word
sits in the universal graph with extra positions unused and the
forbidden type B edges set to zero. The weight vanishes on flows
violating either condition. For any reachable through margins,
the restoration argument in §2 includes every routing with these
margins. Acyclicity bounds each forward edge by the common total.
There is no further restriction from the return table.

By *Lattice diagrams for every Macdonald triple*,
`1a5ac5d:notes/bdd_lattice_diagrams.md`, §1, Theorem 1, (1)–(2)
and §§2–3, the same kernel is a sum over diagrams D on the
$n^2s$ lattice sites. These sites are independent of the physical
cells. The exchange rule uses only addition and multiplication
in $\mathbb Z[\beta]$ on each elementary word, so the coefficients
$a_D$ after including the input lie in $\mathbb Z[q,t,t^{-1}]$.
For a site set S put $B_S:=\sum_{D\supseteq S}a_D$. Write
$\eta:=1-\beta^{-1}$. A site at level p contributes the series

$$ 1+\eta\sum_{l\ge1}(u^p Z_i X_j)^l. $$

For a nonnegative integer table r on the sites let $S(r)$ be
its support. Taking the coefficient gives

$$ H(\rho,\sigma)=\sum_{r\text{ with margins }\rho,\sigma} B_{S(r)}\,\eta^{|S(r)|}\,u^{\sum_{i,j,p}p\,r_{ijp}}. $$

Each table entry is bounded by the total sink margin. This finite
formula is `diagramCoefficient`, with indices in source, sink,
level order in Lean. Thus H is integral Laurent. Only now
substitute physical nodes and restore the direct mask as in §2.
In particular we never evaluate a geometric series at a pole.
This proves integrality for each fibre separately.

## 5. Geometric inputs and Lean status

**Ambient comparison.** Use the [ambient theorem](macdonald_flow_tangent_cone.md)
at `879bab1:notes/macdonald_flow_tangent_cone.md`, §§1–4, (4),
(6) and (10), for the stated support and nonemptiness hypotheses.
The linear embedding of the scheme-theoretic cone preserves the
ordinary grading. Its ambient representation has dimension
$2|\lambda|+k+n^2s$. With M the mixed hook character, D the
endomorphism character of the skew vector space, $D_s$ the
direct slots and $V_{T}$ the ambient Hilbert tangent space,
the trace identity there gives

$$ \mathcal V_s+M+qD=V_{T}+D_s+\beta D. $$

This is the character required by `Cone.Presentation`. The equation
in §1 is (4), with the endpoint factor removed. In
[MacdonaldFlowAmbient](../StanleyConj/MacdonaldFlowAmbient.lean),
`MacdonaldFlow.Cone.triangle_exists` constructs a single such
presentation and proves the three equalities for every Macdonald
family. Its only transitive admissions are the two cited Haiman
inputs to Claim K listed in the
[dependency record](inprogress/flow-geometry/triangle.md#scope-and-proof-dependencies).

**Ordinary graded resolution.** Let A be a polynomial ring over
the complex numbers in N variables of ordinary degree one, with
arbitrary two torus weights on each variable. Write J for the
ideal generated by all variables. For a homogeneous quotient
start with its minimal graded free cover. At each step, for the
current module M lift a homogeneous basis of $M/JM$. Its lifts
generate by induction on ordinary degree, since M is bounded
below. All kernels are graded and finitely generated by
Noetherianity. Each kernel lies in J times the preceding free
module since the cover induces an isomorphism modulo J.

For finiteness, tensor the resulting resolution with the Koszul
complex of the variables. The latter resolves $A/J$ because each
variable is a nonzero divisor modulo the previous ones. Both
complexes consist of free modules and the double complex is in
the first quadrant. Taking homology first in the resolution
direction leaves the Koszul complex tensored with the original
quotient, so total homology vanishes above N. Taking it first in
the Koszul direction leaves the resolution modulo J with zero
differentials. Each computation has one row or column after the
first step and finite diagonals. Thus there are no free generators
above N. Restricting the maps to each refined weight gives the
required exact sequences with common polynomial-linear maps.

**Formalization.** All declarations below are in `MacdonaldFlow`.
The statements use the original `Cone.FlowResolutionConjecture`
from `b5711f0:notes/macdonald_flow_resolution.md`, §9.

| Module | Result |
| --- | --- |
| [Stabilization](../StanleyConj/MacdonaldFlowStabilization.lean) | `FreeTerms.Pair.resolution` adds one identity complex. `FreeTerms.prescribe_profiles` realizes arbitrary lists away from one label. |
| [Saturation](../StanleyConj/MacdonaldFlowSaturation.lean) | `Cone.exists_saturated` supplies the exceptional fibre. |
| [Reduction](../StanleyConj/MacdonaldFlowReduction.lean) | `Cone.hasFlowResolution_of_expansion` constructs the labelled resolution from the ordinary resolution, ambient identity and signed lists. |
| [Routing](../StanleyConj/MacdonaldFlowRouting.lean) | `Cone.fibreSum_eq_routingSum` proves the exact mask factor in §2. |
| [Criterion](../StanleyConj/MacdonaldFlowCriterion.lean) | `Cone.hasFlowResolution_iff_integralFibres` and `Cone.flowResolutionConjecture_iff_integralFibres` prove the criterion for one triple and for the full domain. |
| [Diagram criterion](../StanleyConj/MacdonaldFlowDiagramCriterion.lean) | `Cone.flowResolutionConjecture_of_freeDiagrams` deduces the conjecture from the three inputs. `Cone.flowResolutionConjecture_iff_ambientSpaceTheorem` proves equivalence given the two auxiliary inputs. |

Applying `Cone.flowResolutionConjecture_of_freeDiagrams` with
`Cone.ambientSpaceTheorem_holds` leaves two hypotheses.
`Cone.GradedResolutionTheorem` supplies finite graded resolutions
before labelling. `Cone.FreeDiagramFormula` asks for one integral
coefficient family for all reachable margins at fixed first input
and n. Lean proves that this formula implies `Cone.IntegralFibres`.
Neither remaining hypothesis is admitted.

## 6. The square excludes minimality

Use $T=((2,2),(2);(2,2,2))$. The [ambient note, §7](macdonald_flow_tangent_cone.md)
identifies a linear cone of codimension twelve. Its normal
weights are the eight tangent weights for $(2,2)$ and
$\beta,\beta u,u,u^2$. Hence the minimal resolution is Koszul
and has $2^{12}=4096$ generators in total. Any presentation in
the prescribed ambient dimension has the same minimal ranks.
Indeed its graded quotient is a polynomial ring generated in
degree one, so the kernel is generated by independent linear
forms after a linear change of coordinates.

Each generator contributes one signed monomial to one fibre.
Thus the sum of the absolute values of the Laurent coefficients
of $N_b$ bounds the number of generators at b from below.
Neither the common monomial nor a signed mask or node monomial
changes that bound. This argument uses the independence of q
and u. It does not require the exterior condition.

The [checker](../tools/check_flow_tangent_cone.py), run with
`python3 -B tools/check_flow_tangent_cone.py --size 13`,
enumerates 194,878 forward flows, 4,624 fibres and 85 distinct
pairs of through margins. It divides the cleared coefficients
exactly over the integers. At the saturated pair with both
margins $(4,4)$ the absolute coefficient sum is **41,226**.
Over all fibres it is **6,331,634**. Even the single fibre
exceeds the entire minimal resolution.

Starting with the Koszul resolution, §3 adds 6,290,408 identity
pairs, for **12,584,912** generators. The script computes ranks
and characters with multiplicities and verifies the last fibre
identity with $C_\mu=q^2 t^{10}$. Exactness follows from the
direct sum construction. The script does not construct dense
matrices. These counts are exact computational checks.

This construction explains why the labels alone do not determine
the maps or the minimal Betti characters. A stronger geometric
question is whether the differential can be constructed from
specified operations on the flows. Requiring minimality would
already exclude this square.
