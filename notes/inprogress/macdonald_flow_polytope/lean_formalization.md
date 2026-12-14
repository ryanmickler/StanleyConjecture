# The pairing, the cone and the flow numerator in Lean

**14 December 2026.** This note describes the Lean proofs of the three
identities of [three computations, §1](three_computations.md#1-what-each-side-computes)
between the integral Macdonald pairing, the cleared flow numerator and
the K-polynomial of the union tangent cone. The Lean proofs follow the
written argument of [the ambient theorem note](ambient_theorem.md),
§§1–4. Equation numbers (1)–(11) below refer to that note. The results
are as follows.

- [`MacdonaldFlow.Cone.threeEqualities_exists`](../../../StanleyConj/MacdonaldFlowAmbient.lean):
  for nonempty inputs and positive ordinary Littlewood–Richardson
  coefficient, including coefficients above one, Lean constructs one
  graded presentation of the union tangent cone in the representation
  $𝒱_s$ and proves all three identities in it for every Macdonald
  family. Its only transitive admissions are the two cited theorems of
  Haiman used by Claim K.
- [`MacdonaldFlow.macPair_eq_flowPairing`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean):
  the signed edge and block formula for the pairing holds for every
  triple. It has no admissions.
- [`MacdonaldFlow.corrRestrK_eq_flowPairing_div`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean):
  with Claim K, the same formula gives the relative K-polynomial of the
  cone in its original ambient space for every triple.
- [`MacdonaldFlow.clearedNumerator_eq_shiftNumerator`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean):
  the edge and block numerator equals the difference-operator numerator
  for all diagrams, also when the endpoint factor is zero. It has no
  admissions.
- For the labelled resolution, Lean proves the reduction in
  [stabilization, §5](stabilization.md#5-geometric-inputs-and-lean-status).
  The two remaining hypotheses have written arguments.

## The three equalities

For $T=(\mu,\nu;\lambda)$ write $k:=|\mu|$, $N:=|\lambda|$ and
$`s:=\mu'_2`$. Assume that both inputs are nonempty, that $`N=k+|\nu|`$ and
that the ordinary Littlewood–Richardson coefficient is positive. Lean
states each result for every family P with
[`SymFun.IsMacdonaldP`](../../../StanleyConj/Macdonald.lean) `macQ macT P`,
that is, for the Macdonald functions $`P_\rho`$ of Macdonald, *Symmetric
Functions and Hall Polynomials*, 2nd ed. (1995), VI (4.7). The integral
form is $J_\rho:=c_\rho P_\rho$ (VI (8.3)), where $c_\rho$ is the lower
hook product.

For a partition ρ let $a(\rho)$ be the sum of the arm lengths of its
cells and $b(\rho)$ the sum of the leg lengths plus $|\rho|$. A column
of λ is **growing** if it is longer in λ than in ν. Let n be the number
of growing columns and $h_i$ the number of cells that λ adds to growing
column i. The integral Macdonald pairing and the three factors are

```math
\begin{aligned}
G_T &:= \langle J_\mu\,J_\nu,J_\lambda\rangle_{q,t},
\\ D_T &:= (-1)^N q^{a(\mu)+a(\nu)}t^{b(\lambda)},
\\ E_s &:= \frac{B}{A}\,C_{h,s},
\\ m_\mu &:= q^{a(\mu)}t^{k(k+1)/2}.
\end{aligned}
```

Here B is the reversed-hook product of ν and λ, A is the interaction
between pairs of growing columns, and $C_{h,s}$ is the correction for
the added column heights $h=(h_i)$ at capacity s. Their definitions are
in [the ambient theorem note, §4](ambient_theorem.md#4-the-exact-endpoint-identity).
The cleared numerator $𝒩_s(T)$ is the signed sum over the flow polytope
defined in [Two sums over the same polytope](#two-sums-over-the-same-polytope).
In Lean $D_T$, $E_s$ and $m_\mu$ are
[`UnionCorr.macClaimKFactor`](../../../StanleyConj/UnionMacWeyl.lean),
[`MacdonaldFlow.endpointFactor`](../../../StanleyConj/MacdonaldFlowWeights.lean)
and [`MacdonaldFlow.coneMonomial`](../../../StanleyConj/MacdonaldFlowCone.lean).

Write $K_V$ for the K-polynomial of the scheme-theoretic union tangent
cone $`\mathrm{TC}_T`$ in a representation V, evaluated at $`(q,t^{-1})`$.
The original ambient space $`V_T`$ is the tangent space of the product of
Hilbert schemes at the **monomial point**
$`(I_\mu,I_\nu,I_\lambda)`$ given by the monomial ideals. The second
ambient space $𝒱_s$ is the representation of dimension $2N+k+n^2s$
defined in (6). A **graded presentation** of the cone in $𝒱_s$ (Lean
structure
[`MacdonaldFlow.Cone.Presentation`](../../../StanleyConj/MacdonaldFlowCone.lean))
consists of torus weights on the $2N+k+n^2s$ coordinates of $𝒱_s$ that
satisfy the weight balance of
[What changes with the embedding](#what-changes-with-the-embedding), an
ideal homogeneous for the two plane characters and the ordinary degree,
and an isomorphism of its quotient ring with the coordinate ring of
$\mathrm{TC}_T$ in the original chart coordinates. The isomorphism and
its inverse preserve all three gradings. The structure
[`MacdonaldFlow.Cone.ThreeEqualities`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean)
has three fields, `pairing_cone`, `pairing_flow` and `flow_cone`, which
assert

```math
\begin{aligned}
G_T &= D_T\,K_{V_T},                         &&\text{pairing and cone},
\\ G_T &= E_s\,𝒩_s(T),                 &&\text{pairing and polytope},
\\ 𝒩_s(T) &= m_\mu\,K_{𝒱_s},  &&\text{polytope and cone}.
\end{aligned}
```

In the first line Lean writes $K_{V_T}$ as
[`UnionCorr.corrRestrK`](../../../StanleyConj/UnionFK.lean), the
K-polynomial of the union tangent cone in the chart coordinates,
[`UnionCorr.kTC`](../../../StanleyConj/UnionChart.lean), divided by
that of the chart tangent space,
[`UnionCorr.kTS`](../../../StanleyConj/UnionChart.lean), both at
$(q,t^{-1})$. The last line uses the K-polynomial in the new
coordinates,
[`MacdonaldFlow.Cone.Presentation.coneK`](../../../StanleyConj/MacdonaldFlowCone.lean).

With the umbrella import the three fields can be used together.

```lean
import StanleyConj

open MacdonaldFlow UnionCorr SymFun

example {μ ν lam : YoungDiagram}
    (hm : 0 < μ.size) (hn : 0 < ν.size) (h : SchurSupported μ ν lam) :
    ∃ A : Cone.Presentation μ ν lam, ∀ P : YoungDiagram → SymFun QQt,
      IsMacdonaldP macQ macT P →
        macPair macQ macT P μ ν lam = macClaimKFactor μ ν lam * corrRestrK μ ν lam ∧
        macPair macQ macT P μ ν lam =
          endpointFactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam ∧
        clearedNumerator P μ ν lam = coneMonomial μ * A.coneK := by
  obtain ⟨A, hA⟩ := Cone.threeEqualities_exists hm hn h
  refine ⟨A, ?_⟩
  intro P hP
  have t := hA P hP
  exact ⟨t.pairing_cone, t.pairing_flow, t.flow_cone⟩
```

## Two sums over the same polytope

Both sums run over the integral points of the flow polytope
$𝒫_{n,R,s}$ of [three computations, §2](three_computations.md#2-where-the-polytope-comes-from),
where $`R:=k-\mu'_1`$. That section also defines the margins of a flow,
the physical nodes $`X_j`$ and $`Z_i`$, and the words κ of the first-column
expansion of $`J_\mu`$. Each integral point is counted once. A feasible return table certifies
that a forward vector belongs to the polytope, and the number of such
tables contributes no factor.

- The weight
  [`MacdonaldFlow.signedPieriWeight`](../../../StanleyConj/MacdonaldFlowPieri.lean)
  assigns to an integral point the sum of the signed Pieri products of
  the chains from ν to λ recorded at that point. It depends on both
  endpoint diagrams. For every triple the sum is $G_T$, by
  [`MacdonaldFlow.macPair_eq_pieri_latticeSum`](../../../StanleyConj/MacdonaldFlowPieri.lean).
  With Claim K this gives
  [`MacdonaldFlow.pieri_latticeSum_eq_claimKFactor_mul_corrRestrK`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean).
  At mismatched sizes the pairing and $K_{V_T}$ are both zero.
- The weight
  [`MacdonaldFlow.physicalSummand`](../../../StanleyConj/MacdonaldFlowCone.lean)
  is the signed edge and block coefficient $W_\mu(F)$ times the
  monomial of the margins of F at the physical nodes. At fixed n the
  coefficient depends only on μ. In the sum defining it,
  [`MacdonaldFlow.wordWeight`](../../../StanleyConj/MacdonaldFlowWeights.lean)
  gives zero for a word κ if F uses a vertex beyond the first
  $|\kappa|$ intermediate vertices or a type B edge inside one block.
  The sum over F is the cleared numerator
  $𝒩_s(T)$,
  [`MacdonaldFlow.clearedNumerator`](../../../StanleyConj/MacdonaldFlowCone.lean).
  For $k > 0$, matching sizes and $\nu\subseteq\lambda$,
  [`MacdonaldFlow.macPair_eq_endpointFactor_mul_latticeSum`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean)
  proves $G_T=E_s𝒩_s(T)$ without hypotheses on the words. For all
  triples,
  [`MacdonaldFlow.macPair_eq_flowPairing`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean)
  also covers an empty first input, by orthogonality, and gives zero
  when the size or containment condition fails.

## From edges to shifts

The proof follows the note `bdd_kernel_flows.md`, §§1–2, and the note
`bdd_triple_kernel.md`, §3, both on the unpushed branch
`codex/bdd-circular-lattice` (commits `fd31fdf` and `f8eca6e`). Fix a
word κ of the first-column expansion, the sink degrees $r=(r_i)$ and a
source alphabet $X=(X_j)$. For a vector a of nonnegative integers the
**shifted letters** are $u^{a_j}X_j$, where $u:=t^{-1}$. The alphabet
is **regular** if for every a the shifted letters are nonzero and
pairwise distinct
([`MacdonaldFlow.Kernel.Regular`](../../../StanleyConj/MacdonaldFlowKernelWord.lean)).
The physical source nodes form a regular alphabet
([`MacdonaldFlow.Kernel.regular_Xnode`](../../../StanleyConj/MacdonaldFlowKernelSink.lean)).
The sink letters are arbitrary. The **shift sum** of κ
([`MacdonaldFlow.shiftSum`](../../../StanleyConj/MacdonaldFlowEndpoint.lean))
applies to a function of shift vectors the elementary difference
operators of degrees $\kappa_1,\kappa_2,\ldots$ in turn, starting at the
zero shift. Each operator of degree d raises the shifts of a d-element
set of sources by one, with a rational coefficient in the shifted
letters. The proof has four steps.

**Step 1: one block acts by one elementary shift.** At an intermediate
vertex, the **source product** is the product of the series of the
boundary edges arriving from a set of sources. The exponent of its
variable is the **throughput** of the vertex, the total amount passing
through it.
[`MacdonaldFlow.Kernel.source_eq`](../../../StanleyConj/MacdonaldFlowKernelSource.lean)
expands the source product in partial fractions.
[`MacdonaldFlow.Kernel.source_coeff`](../../../StanleyConj/MacdonaldFlowKernelSource.lean)
extracts the coefficient for one vertex. A vertex of positive
throughput contributes the full operator minus its constant term.
Within a block,
[`MacdonaldFlow.Kernel.source_erase`](../../../StanleyConj/MacdonaldFlowKernelSource.lean)
removes the selected letter, so that it cannot be selected twice.
Between blocks,
[`MacdonaldFlow.Kernel.source_shift`](../../../StanleyConj/MacdonaldFlowKernelSource.lean)
replaces that letter by its shifted value. Call a vertex **active** if
its throughput is positive. For a block of d vertices, the binomial
average over the sets of active vertices, with the weight
[`MacdonaldFlow.blockWeight`](../../../StanleyConj/MacdonaldFlowWeights.lean),
gives one elementary shift by a d-element subset of the letters
([`MacdonaldFlow.Kernel.marked_shift`](../../../StanleyConj/MacdonaldFlowKernelBlock.lean)).

**Step 2: eliminating the vertices.**
[`MacdonaldFlow.Kernel.prefixSum_transfer`](../../../StanleyConj/MacdonaldFlowKernelStateCombination.lean)
eliminates one vertex with a prescribed incoming amount.
[`MacdonaldFlow.Kernel.prefixSum_word`](../../../StanleyConj/MacdonaldFlowKernelElimination.lean)
repeats the elimination over all vertices of the graph. The return
table is not yet imposed at this stage. The function on which the
shifts act is the product over the sinks i of the coefficient of degree
$r_i$ in the cleared sink series (Lean `MacdonaldFlow.Kernel.sinkProduct`).

**Step 3: imposing the return table.** Fix a set B of sources and
multiply the letters $X_j$ with $j\in B$ by a common parameter. A
return table sends at most s units from each source to each sink, so at
sink i at most $s|B^c|$ units come from sources outside B. For every
sequence of shifts, the order of vanishing at zero of the parameter is
at least the sum over the sinks of the remaining deficits
([`MacdonaldFlow.Kernel.path_order`](../../../StanleyConj/MacdonaldFlowKernelSourceScaling.lean)).
Writing $c=(c_j)$ for the source degrees, the resulting bound is

```math
\sum_{j\in B}c_j \ \ge\ \sum_i \max(0,r_i-s|B^c|).
```

[`MacdonaldFlow.Kernel.cuts_iff_forced`](../../../StanleyConj/MacdonaldFlowKernelCuts.lean)
shows that these inequalities, for all B, are the cut inequalities for
the existence of a return table. Because the identity holds for every
regular alphabet, interpolation in the parameter shows that the terms
of each smaller degree in B sum to zero
([`MacdonaldFlow.Kernel.HasOrderAtLeast.restrict`](../../../StanleyConj/MacdonaldFlowKernelVanishingOrder.lean)). After one cut is imposed the
identity still holds for every regular alphabet, so the same argument
applies to the next cut.
[`MacdonaldFlow.Kernel.restrict_cuts`](../../../StanleyConj/MacdonaldFlowKernelCuts.lean)
imposes all cuts. It does not assume that any individual discarded
term vanishes.

**Step 4: summing over the sink degrees.**
[`MacdonaldFlow.Kernel.lattice_by_sink`](../../../StanleyConj/MacdonaldFlowKernelSinkDemands.lean)
groups the integral points by their sink degrees r. Each sink degree
is at most $ns$.
[`MacdonaldFlow.Kernel.restricted_sum`](../../../StanleyConj/MacdonaldFlowKernelSlice.lean)
evaluates the sum over each group by steps 2 and 3. Evaluating each
finite sink polynomial and using linearity of the shift sum proves
[`MacdonaldFlow.Kernel.lattice_word`](../../../StanleyConj/MacdonaldFlowKernelClearing.lean)
for arbitrary sink letters: for a word κ with $|\kappa|\le R$ and at
most s rows, the edge and block sum at a regular source alphabet equals
the shift sum of κ applied to the function

```math
a\ \longmapsto\ \prod_{i,j}\ \prod_{p < a_j}\Bigl(1-\frac{u^pZ_iX_j}{\beta}\Bigr)
  \prod_{a_j\le p < s}\bigl(1-u^pZ_iX_j\bigr),
```

where $\beta:=q/t$ and the product runs over all sinks i and sources j.
The factor for one pair is the **cleared box factor**
([`MacdonaldFlow.clearedBox`](../../../StanleyConj/MacdonaldFlowEndpoint.lean)). No containment or support condition enters
this comparison. Summing over the words κ with the coefficients of the
first-column expansion gives
[`MacdonaldFlow.clearedNumerator_eq_shiftNumerator`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean).

**Wall restrictions.** Fix a level $p < s$, a sink i and a source j.
The pair $(i,j)$ is a **pivot** on the **upper wall** if
$u^pZ_iX_j=1$ and on the **lower wall** if $u^pZ_iX_j=\beta$, where
$\beta:=q/t$ (see [the ambient theorem note, §5](ambient_theorem.md#5-what-the-walls-detect)).
The **window product** at the pivot is the product of the factors that
the wall forces, over the pairs $(r,l)$ with $r=i$ or $l=j$, counting
the pivot once
([`MacdonaldFlow.Wall.windowProduct`](../../../StanleyConj/MacdonaldWallFactors.lean)).
On the upper wall these factors are $1-u^hZ_rX_l/\beta$ for
$0\le h\le p$. On the lower wall they are $1-u^hZ_rX_l$ for
$p\le h < s$. The window product does not depend on the word. The
**residual** is the sum over words of the shift sums that remain after
the window product is extracted
([`MacdonaldFlow.Wall.residual`](../../../StanleyConj/MacdonaldFlowWalls.lean)).

The [wall formulas](../../../StanleyConj/MacdonaldFlowLatticeWalls.lean)
apply Theorem 5 and (14) of the note `bdd_route_walls.md`, §4, on the
unpushed branch `codex/bdd-circular-lattice` (commit `b0e09dd`), to the
edge and block weights.
[`MacdonaldFlow.Wall.latticeSum_factorization`](../../../StanleyConj/MacdonaldFlowLatticeWalls.lean)
writes the lattice sum as the window product times the residual, for a
regular source alphabet, arbitrary sink letters, either wall and
arbitrary word coefficients. At the physical nodes,
[`MacdonaldFlow.Wall.clearedNumerator_div_windowProduct`](../../../StanleyConj/MacdonaldFlowLatticeWalls.lean)
gives the residual as $𝒩_s(T)$ divided by the window product, without
dividing by the endpoint factor.
[`MacdonaldFlow.Wall.macPair_factorization_of_nested`](../../../StanleyConj/MacdonaldFlowLatticeWalls.lean)
restores that factor at matching sizes and nested endpoints for
$k > 0$.
[`MacdonaldFlow.Wall.coneK_factorization`](../../../StanleyConj/MacdonaldFlowLatticeWalls.lean)
gives the same window and residual product for $m_\mu K_{𝒱_s}$ in a
prescribed presentation on ordinary Schur support.

## The strip shift and the cone

The [strip theorem](../../../StanleyConj/MacdonaldFlowStripShift.lean)
[`MacdonaldFlow.stripShiftIdentity`](../../../StanleyConj/MacdonaldFlowStripShift.lean)
applies to $\nu\subseteq\lambda$ with $|\lambda|-|\nu|=k$ and any word κ
with $|\kappa|\le k$. It states that the Pieri sum for the mixed word
$`e_{k-|\kappa|}\,g_\kappa`$, the sum over chains from ν to λ of the
products of Pieri coefficients, equals $B/A$ times the shift sum of κ
applied to the residual strip product, for every overlap of adjacent
columns. The proof follows the note `bdd_shifts.md`, §§1–2, and the
note `bdd_triple_kernel.md`, §5, on the unpushed branch
`codex/bdd-circular-lattice` (commits `e8b6749` and `f8eca6e`), with
the columns in their original order. The **residual strip product** at
a shift vector a with $a_j\le h_j$ for every source j is the product
over all sinks i and sources j of

```math
\prod_{a_j\le p < h_j}\frac{1-u^pZ_iX_j}{1-u^pZ_iX_j/\beta}.
```

If $a_j > h_j$ for some j, it is zero (Lean
[`MacdonaldFlow.stripProduct`](../../../StanleyConj/MacdonaldFlowEndpoint.lean)).

Let $c=(c_1 < \cdots < c_n)$ be the growing columns, fixed throughout.
For an intermediate diagram ρ write $p_i$ for the height of column
$c_i$ in ρ. For a cell x write $a_x$ and $l_x$ for its arm and leg. Put
$\beta:=q/t$ and define

```math
\begin{aligned}
b(a,l)&:=\frac{1-q^a t^{l+1}}{1-q^{a+1}t^l},
\\ H_c(\rho)&:=\prod_i\prod_{x\in\rho\text{ in column }c_i}
  b(a_x,l_x),
\\ P_c(\rho)&:=\prod_{i < j}\frac{\beta^{p_j}}
  {\prod_{l=0}^{p_i-p_j-1}b(c_j-c_i,l)},
\\ D_c(\rho)&:=P_c(\rho)/H_c(\rho).
\end{aligned}
```

The two-argument function $b(a,l)$ is Macdonald's factor for a cell
with arm a and leg l. It is unrelated to $b(\rho)$ above. The boundary
factor $D_c$ is
[`MacdonaldFlow.Strip.boundary`](../../../StanleyConj/MacdonaldFlowStripBoundary.lean).
Let $c_\nu$ be the lower hook product of ν and $c'_\lambda$ the upper
hook product of λ, with factors $1-q^{a_x}t^{l_x+1}$ and
$1-q^{a_x+1}t^{l_x}$ respectively.
[`MacdonaldFlow.Strip.endpoint_ratio`](../../../StanleyConj/MacdonaldFlowStripBoundary.lean)
gives

```math
\frac{B}{A}=(-1)^k c_\nu\,c'_\lambda\,\frac{D_c(\nu)}{D_c(\lambda)}.
```

A vector a of shifts **represents** ρ when $a_i+p_i=L_i$ at each growing
column, where $L_i$ is the height of column $c_i$ in λ, and
$\nu\subseteq\rho\subseteq\lambda$. The proof has four steps.

**Step 1: a horizontal step.** For a horizontal strip from σ to ρ,
[`MacdonaldFlow.Strip.Step.shiftCoeff_eq`](../../../StanleyConj/MacdonaldFlowHorizontalStep.lean)
computes the backward shift coefficient as the horizontal Pieri
coefficient times $D_c(\rho)/D_c(\sigma)$. The factors on each unchanged
column telescope by
[`MacDual.hstrip_unchanged_column`](../../../StanleyConj/MacHPieri.lean).
If the proposed heights increase at two adjacent columns, a cross factor
is zero.
[`MacdonaldFlow.Strip.State.before`](../../../StanleyConj/MacdonaldFlowShiftState.lean)
constructs the previous diagram when the shift coefficient is nonzero.

**Step 2: the final vertical strip.** For a vertical strip ρ/ν,
[`MacdonaldFlow.Strip.State.stripProduct`](../../../StanleyConj/MacdonaldFlowVerticalState.lean)
computes the terminal weight as the vertical Pieri coefficient times
$D_c(\rho)/D_c(\nu)$. It uses the cell form of the vertical Pieri
coefficient in Macdonald, VI (6.23), p. 340, proved as
[`UnionCorr.Hook21Mac.macdonald1995_vi_eq_6_23_psi_prime_cell_form`](../../../StanleyConj/MacVerticalPieriCell.lean).
Reflecting the shift levels gives the rows of the residual strip, and a
repeated row makes a numerator zero.
[`MacdonaldFlow.Strip.exists_vertical_state`](../../../StanleyConj/MacdonaldFlowVerticalState.lean)
also excludes shifts that pass the height of λ.

**Step 3: summing the local identities.**
[`MacdonaldFlow.Strip.horizontal_indicator`](../../../StanleyConj/MacdonaldFlowShiftIndicator.lean)
and
[`MacdonaldFlow.Strip.vertical_indicator`](../../../StanleyConj/MacdonaldFlowShiftIndicator.lean)
sum the local identities, using the indicator of a shift vector times
$D_c(\rho)/D_c(\nu)$. The horizontal generators commute, so reading the
word from the other end gives the same pairing. All intermediate
boundary quotients cancel.

**Step 4: clearing the terminal strip.**
[`MacdonaldFlow.path_cancellation`](../../../StanleyConj/MacdonaldFlowEndpoint.lean)
replaces the terminal strip by the cleared product without dividing by
a box factor that may vanish. The
[sum over input words](../../../StanleyConj/MacdonaldFlowShiftCone.lean)
defines the **shift numerator**
[`MacdonaldFlow.shiftNumerator`](../../../StanleyConj/MacdonaldFlowShiftCone.lean).
Write $a_{\mu,\kappa}$ for the coefficient of κ in the first-column
expansion
([`MacdonaldFlow.inputCoeff`](../../../StanleyConj/MacdonaldFlowInput.lean)),
$C_s$ for the **cleared product**, the function of shift vectors given
by the product of the cleared box factors at the physical nodes
([`MacdonaldFlow.clearedProduct`](../../../StanleyConj/MacdonaldFlowEndpoint.lean)),
and $S_\kappa$ for the shift sum of κ started at the zero shift
([`MacdonaldFlow.shiftSum`](../../../StanleyConj/MacdonaldFlowEndpoint.lean)).
Then

```math
N^{\mathrm{shift}}_s(T):=\sum_\kappa
  a_{\mu,\kappa}\,S_\kappa(C_s),\qquad
G_T=E_s\,N^{\mathrm{shift}}_s(T).
```

[`MacdonaldFlow.macPair_eq_endpointFactor_mul_shiftNumerator`](../../../StanleyConj/MacdonaldFlowShiftCone.lean)
proves the identity on the right for $k > 0$, matching sizes and nested
endpoints, including excess overlap (defined in the next section).
[`MacdonaldFlow.endpointFactor_mul_shiftNumerator_eq`](../../../StanleyConj/MacdonaldFlowShiftCone.lean)
identifies $`E_s\,N^{\mathrm{shift}}_s(T)`$ with $D_TK_{V_T}$ using
Claim K. For a prescribed graded presentation on ordinary Schur support,
[`MacdonaldFlow.Cone.Presentation.shiftNumerator_eq`](../../../StanleyConj/MacdonaldFlowShiftCone.lean)
and
[`MacdonaldFlow.Cone.Presentation.threeEqualities_iff_numerators`](../../../StanleyConj/MacdonaldFlowShiftCone.lean)
give $`N^{\mathrm{shift}}_s(T)=m_\mu\,K_{𝒱_s}`$ and show that the
three equalities of
[`MacdonaldFlow.Cone.ThreeEqualities`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean)
hold exactly when $`𝒩_s(T)=N^{\mathrm{shift}}_s(T)`$.

The shift numerator sums over the subsets selected by the difference
operators. The cleared numerator sums the individual edge and block
weights.
[`MacdonaldFlow.clearedNumerator_eq_shiftNumerator`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean)
identifies the two sums for every family P and all diagrams.

## When can we divide by the endpoint factor?

For a diagram ρ write $`\rho'_b`$ for the height of its column b,
counting columns from 1. The pair $`(\nu,\lambda)`$ has **excess overlap**
at capacity s if two adjacent columns of λ/ν overlap in more than s
rows, that is, $`\lambda'_{b+1} > \nu'_b+s`$ for some b (Lean
[`MacdonaldFlow.ExcessOverlap`](../../../StanleyConj/MacdonaldFlowPairing.lean)).
[`MacdonaldFlow.endpointFactor_eq_zero_iff`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean)
proves, with no containment hypothesis,

$$ E_s=0 \iff \lambda'_{b+1} > \nu'_b+s\ \text{for some}\ b. $$

The reversed hooks and the pair interactions are nonzero. A zero of the
remaining numerator forces the source column $b+1$ to be immediately to
the right of the sink column b, at level $\lambda'_{b+1}-\nu'_b-1$. This
level occurs in the numerator after cancellation exactly when the two
columns overlap in more than s rows.

On ordinary Schur support,
[`MacdonaldFlow.SchurSupported.macPair_ne_zero`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean)
uses the value of the pairing at $q=t=0$, which is the
Littlewood–Richardson coefficient. An excess overlap forces the Pieri
sum to vanish, so
[`MacdonaldFlow.SchurSupported.not_excessOverlap`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean)
excludes it for $k > 0$. Thus
[`MacdonaldFlow.SchurSupported.endpointFactor_ne_zero`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean)
allows division by $E_s$, independently of the physical weights and of
any new embedding.

For any candidate numerator x,
[`MacdonaldFlow.SchurSupported.eq_claimKFactor_mul_corrRestrK_div_iff`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean)
gives, on ordinary Schur support with $k > 0$,

```math
G_T=E_s\,x \quad\Longleftrightarrow\quad
x=\frac{D_T}{E_s}\,K_{V_T}.
```

[`MacdonaldFlow.clearedNumerator_eq_corrRestrK_ratio`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean)
proves this formula for $x=𝒩_s(T)$ at matching nested endpoints with
$k > 0$ and no excess overlap, also outside Schur support. For all
triples
[`MacdonaldFlow.corrRestrK_eq_flowPairing_div`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean)
divides the full pairing formula by the nonzero signed monomial $D_T$.

## Constructing the presentation

[MacdonaldFlowPresentation](../../../StanleyConj/MacdonaldFlowPresentation.lean)
proves
[`MacdonaldFlow.Cone.nonempty_presentation_of_onUnion`](../../../StanleyConj/MacdonaldFlowPresentation.lean):
a graded presentation in $𝒱_s$ exists if both inputs are nonempty, the
sizes match, $\nu\subseteq\lambda$ and the monomial point lies on the
union correspondence. The proof has no admissions. It uses the
following lemmas in the namespace `MacdonaldFlow.Cone.Generators`.

**Step 1: counting generators.** For each plane weight d,
[`MacdonaldFlow.Cone.Generators.weightMultiplicity`](../../../StanleyConj/MacdonaldFlowGeneratorSpace.lean)
is the dimension of the span of the classes of the coordinates of
weight d in the cone ring. For an ideal homogeneous in the plane
weights, a linear functional on this span gives a tangent direction
supported on the coordinates of weight d that kills the linear parts of
all equations. To bound `number` it therefore suffices to find
coordinates that detect every such direction
([`MacdonaldFlow.Cone.Generators.weightMultiplicity_le_of_detect`](../../../StanleyConj/MacdonaldFlowGeneratorTangent.lean)).

**Step 2: the framed chart.** Add a frame, that is, a basis of the skew
module $W:=I_\nu/I_\lambda$. Use the chart and the lowest forms of
Proposition 2.4 and Corollary 4.5 of the unpublished note
`hidden_structure_2/window_germ_algebraic.tex` in the companion Stanley
research repository (build of 8 December 2026). The comparison uses
[`UnionCorr.WGA.chartTC`](../../../StanleyConj/WGAChartStage1.lean) and
[`UnionCorr.WGA.lowFormsA`](../../../StanleyConj/WGACor44.lean). The
inclusion of ideals
[`UnionCorr.WGA.aIdeal_le_piIdeal`](../../../StanleyConj/WGAIdeal.lean)
suffices, since additional equations can only decrease the number of
generators.

**Step 3: the direct slots.** Keep the variation of the first input
ideal, all entries of the variation of multiplication by y, and
selected entries of the variation of multiplication by x. To check
injectivity, set the first two variations to zero. Let B be
multiplication by y on W and a the remaining variation of
multiplication by x. Differentiating the commutation relation and the
equation of $xy^s$ minus its universal remainder gives

```math
aB=Ba,\qquad aB^s=0.
```

The remainder equation is
[`MacdonaldFlow.Cone.Generators.second_equation`](../../../StanleyConj/MacdonaldFlowGeneratorBorder.lean)
and the cutoff is
[`MacdonaldFlow.Cone.Generators.variation_cutoff`](../../../StanleyConj/MacdonaldFlowGeneratorLinear.lean).
Under y the cells of each growing column of λ/ν form a chain. A map
that commutes with y is determined by the image of the first cell of
each chain. Only the last s cells of a target chain can occur in that
image, and the distance from the last target cell gives the level of a
direct slot. The lemmas
[`chain_zero`](../../../StanleyConj/MacdonaldFlowGeneratorChains.lean),
[`label_injective`](../../../StanleyConj/MacdonaldFlowGeneratorGraph.lean)
and [`label_weight`](../../../StanleyConj/MacdonaldFlowGeneratorGraph.lean)
in `MacdonaldFlow.Cone.Generators` give distinct direct slots with the
required weights, even if several weights coincide.

**Step 4: the character bound.** Write D for the character of
$`\mathrm{End}_{ℂ}(W)`$, L for the character of the free chart coordinates
([`MacdonaldFlow.Cone.Generators.smoothChar`](../../../StanleyConj/MacdonaldFlowGeneratorFramedBound.lean)),
$`T_\mu`$ for the character of the tangent space of the first Hilbert
scheme at $I_\mu$, $D_s$ for the character of the direct slots and M
for the mixed hook character of [the ambient theorem note, §4](ambient_theorem.md#4-the-exact-endpoint-identity).
Write C for the character counted by `number`, $u:=t^{-1}$ and
$\beta:=qu$. The bound
[`MacdonaldFlow.Cone.Generators.framed_bound`](../../../StanleyConj/MacdonaldFlowGeneratorFramedBound.lean)
and the identity of multisets
[`MacdonaldFlow.Cone.Generators.balance`](../../../StanleyConj/MacdonaldFlowGeneratorBalance.lean)
give

```math
\begin{aligned}
C+D &\le T_\mu+uD+D_s+L,
\\ V_T+D_s+\beta D+D &= T_\mu+uD+D_s+L+M+qD.
\end{aligned}
```

The inequality holds coefficient by coefficient. The identity uses
[`MacdonaldFlow.Cone.Generators.mixed_char`](../../../StanleyConj/MacdonaldFlowGeneratorMixed.lean),
proved by telescoping the changes along rows and columns. Cancelling the
frame character D gives
[`MacdonaldFlow.Cone.Generators.ambient_bound`](../../../StanleyConj/MacdonaldFlowGeneratorMultiplicity.lean),

```math
C+M+qD\le V_T+D_s+\beta D.
```

**Step 5: the presentation.** It follows that the subtraction in
[`MacdonaldFlow.Cone.ambientWeights`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean)
leaves no negative multiplicities. The result has $2N+k+n^2s$ entries,
where n counts the growing columns. Choose a basis in each degree-one
weight space, assign it to ambient coordinates and send the unused
coordinates to zero. The map from the new polynomial ring onto the
original cone ring has homogeneous kernel. The resulting isomorphism
of quotients and its inverse preserve the two plane weights and the
ordinary degree
([`MacdonaldFlow.Cone.Generators.presentation_of_bound`](../../../StanleyConj/MacdonaldFlowGeneratorBound.lean)).
All these steps use the ideal of lowest forms with its scheme structure,
not its radical.

On ordinary Schur support the pairing is nonzero at the Schur point,
and Claim K then puts the monomial point on the union correspondence
([`MacdonaldFlow.Cone.Generators.on_union`](../../../StanleyConj/MacdonaldFlowGeneratorFramedBound.lean)).
This proves
[`MacdonaldFlow.Cone.nonempty_presentation`](../../../StanleyConj/MacdonaldFlowPresentation.lean).
The Lean argument does not identify the individual summands of the
transverse slice in (6).

## What changes with the embedding

For a multiset V of weights put $𝖾(V):=\prod_{w\in V}(1-w)$, counting
multiplicity. For any presentation,
[`MacdonaldFlow.Cone.Presentation.kPoly_eq`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean)
writes the new K-polynomial as the difference operators of the ambient
weights applied to the original Hilbert function. The graded
isomorphism preserves ordinary degree. Consequently two presentations
have the same refined K-polynomial
([`MacdonaldFlow.Cone.Presentation.kPoly_eq_of_presentation`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean)).

The difference operators commute. Applying those of both coordinate
systems to the common Hilbert function gives
[`MacdonaldFlow.Cone.Presentation.changeAmbient_refined`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean).
Specializing, using the chart tangent formula and cancelling the
nonzero chart factor gives, at matching sizes,
[`MacdonaldFlow.Cone.Presentation.changeAmbient`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean):

```math
𝖾(𝒱_s)\,K_{V_T}
  = 𝖾(V_T)\,K_{𝒱_s}.
```

The weights of $V_T$ are nontrivial
([`MacdonaldFlow.Cone.tangentEuler_ne_zero`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean)).
Some direct slots can have weight
one, so the Euler product of the direct slots cannot be cancelled in
general.
[`MacdonaldFlow.Cone.ambientWeights`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean)
therefore subtracts multisets before specialization: the **weight
balance**
([`MacdonaldFlow.Cone.HasAmbientWeights`](../../../StanleyConj/MacdonaldFlowCone.lean))
requires that the weights of $𝒱_s$ plus $M+qD$ equal
$V_T+D_s+\beta D$ as multisets.
[`MacdonaldFlow.Cone.HasAmbientWeights.weights_eq`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean)
shows that the subtraction is exact when the balance holds.

Cross multiplying (8) gives the scalar **endpoint identity**
[`MacdonaldFlow.Cone.EndpointIdentity`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean),

```math
D_T\,𝖾(V_T)
   = E_s\,m_\mu\,𝖾(𝒱_s).
```

Multiplying the change of ambient space by $E_sm_\mu$ and using this
identity gives $G_T=E_sm_\mu K_{𝒱_s}$. Conversely, on ordinary Schur
support the original cone restriction is nonzero, and cancelling it
recovers the endpoint identity. These two implications give
[`MacdonaldFlow.Cone.threeEqualities_iff`](../../../StanleyConj/MacdonaldFlowThreeEqualities.lean):
for a presentation on ordinary Schur support, the three equalities hold
exactly when $G_T=E_s𝒩_s(T)$ and the endpoint identity holds.

## Proof of the endpoint identity

[`MacdonaldFlow.Cone.Character.character_identity`](../../../StanleyConj/MacdonaldFlowHookCharacter.lean)
sums the virtual characters (9)–(11) against any function of the two
weight exponents with values in an additive commutative group. In each
row the successive changes in arm length telescope. For each pair
of columns, the difference between the two twists of the endomorphism
character leaves only the endpoints of the chains. The diagonal terms
cancel. The two orientations of a pair of distinct columns contribute
the interaction plus a character minus its dual.

The [Euler calculation](../../../StanleyConj/MacdonaldFlowEuler.lean)
records a product as an integer, the number of its zero factors, and a
unit, the product of its nonzero factors. This permits cancellation of
the same trivial slots on both sides. For a nontrivial weight w the
ratio of the factor $1-w$ to the factor $1-w^{-1}$ is $-w$. Applying
this to the antisymmetric part leaves a determinant. The sign of each
reversed initial hook cancels the sign from its inversion. The
remaining sign is $(-1)^N$.

Write $h_i:=L_i-V_i$ and $\tau(k):=k(k+1)/2$, so that $k=\sum_ih_i$.
The [determinant proof](../../../StanleyConj/MacdonaldFlowDeterminant.lean)
uses

```math
\tau(k)=\sum_i\tau(h_i)+\sum_{i < j}h_i h_j.
```

The first sum comes from the mixed hooks and the second from the pairs
of distinct columns.
[`MacdonaldFlow.Cone.Character.virtual_endpoint`](../../../StanleyConj/MacdonaldFlowEndpointIdentity.lean)
gives (8) at the level of these additive data, under containment,
matching sizes and no excess overlap.
[`MacdonaldFlow.Cone.HasAmbientWeights.endpointIdentity`](../../../StanleyConj/MacdonaldFlowEndpointIdentity.lean)
uses the weight balance to recover the specialized Euler products on
ordinary Schur support with $k > 0$. These proofs have no admissions.

## Transfer across first inputs

Fix ν and λ. Write $U_s$ for the new level of direct slots when the
capacity increases from s to $s+1$ (Lean
[`MacdonaldFlow.Cone.levelWeights`](../../../StanleyConj/MacdonaldFlowEndpointTransfer.lean)).
With $u:=t^{-1}$ and the sink and source nodes $Z_i$ and $X_j$, its
Euler product is

$$ 𝖾(U_s)=\prod_{i,j}(1-u^s Z_i X_j). $$

[`MacdonaldFlow.Cone.directWeight_eval`](../../../StanleyConj/MacdonaldFlowEndpointTransfer.lean)
identifies the weight of each slot with the corresponding node
monomial. While s is less than the height $h_j$ added to the source
column, the factor occurs in the numerator of the old correction. From
that height on it is nonzero and occurs in the denominator of the new
correction. Hence
[`MacdonaldFlow.Cone.endpointFactor_succ`](../../../StanleyConj/MacdonaldFlowEndpointTransfer.lean)
gives $E_s=E_{s+1}𝖾(U_s)$, even when a new slot has weight one.

Take another first input κ of size k and put $r:=\kappa'_2$. Write
$T':=(\kappa,\nu;\lambda)$ and $𝒱'_r$ for its second ambient space.
Subtracting the two weight balances cancels the mixed hook and
endomorphism terms. Iterating the identity for one level gives
[`MacdonaldFlow.Cone.endpointFactor_mul_planeEuler_eq`](../../../StanleyConj/MacdonaldFlowEndpointTransfer.lean),

```math
E_s\,𝖾(𝒱_s)\,𝖾(V_{T'})
  = E_r\,𝖾(𝒱'_r)\,𝖾(V_T).
```

The arm contribution of the first input cancels in $D_T/m_\mu$. Thus
[`MacdonaldFlow.Cone.endpointIdentity_iff_of_same_skew`](../../../StanleyConj/MacdonaldFlowEndpointTransfer.lean)
transfers (8) in either direction. It needs only the two weight
balances and equal input sizes.
[`MacdonaldFlow.Cone.ThreeEqualities.of_same_skew`](../../../StanleyConj/MacdonaldFlowEndpointTransfer.lean)
transfers a proved triangle on ordinary Schur support to the input κ
when the new triple is on ordinary Schur support, κ is nonempty, a
presentation for $T'$ is given and the word comparisons
[`MacdonaldFlow.FittingWordComparisons`](../../../StanleyConj/MacdonaldFlowClearing.lean)
hold. The word comparisons hold for every triple, by
[`MacdonaldFlow.fittingWordComparisons_iff`](../../../StanleyConj/MacdonaldFlowStripShift.lean)
and
[`MacdonaldFlow.fittingClearedWords`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean).

## Scope and proof dependencies

[`MacdonaldFlow.Cone.ambientSpaceTheorem_holds`](../../../StanleyConj/MacdonaldFlowAmbient.lean)
proves (4) for nonempty inputs and every positive ordinary
Littlewood–Richardson coefficient.
[`MacdonaldFlow.Cone.threeEqualities_exists_of_onUnion`](../../../StanleyConj/MacdonaldFlowAmbient.lean)
also applies outside Schur support. It assumes that the monomial point
lies on the union correspondence, the sizes match, both inputs are
nonempty, $\nu\subseteq\lambda$ and there is no excess overlap. For a
given presentation,
[`MacdonaldFlow.Cone.Presentation.threeEqualities_of_not_excessOverlap`](../../../StanleyConj/MacdonaldFlowLatticeFormula.lean)
needs only a nonempty first input, matching sizes,
$\nu\subseteq\lambda$ and no excess overlap.

The following results have no transitive admissions: the edge and
block sum and its comparison with the pairing, the construction of a
presentation from a point of the union correspondence, the change of
ambient space and the endpoint identity. The geometric comparison
$G_T=D_TK_{V_T}$ and the proof of point membership from Schur support
use [Claim K](../../grojnowski_union/k_theoretic_union_theorem.md#from-the-theorem-to-claim-k).
Their only transitive admissions are two cited theorems of Haiman,
[`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`](../../../StanleyConj/UnionProcesiFreeOpen.lean)
and
[`UnionCorr.haiman2001_theorem_2_monomial_fibre`](../../../StanleyConj/UnionFKHaimanCited.lean).
The [progress record](progress.md#the-ambient-theorem) lists the
verification commands and the code revision.

The separate predicate
[`MacdonaldFlow.Cone.FlowResolutionConjecture`](../../../StanleyConj/MacdonaldFlowCone.lean)
asks for a free resolution whose generators are labelled so that they
realize the individual flow weights in prescribed groups. The three
equalities constrain the alternating character. They do not produce the
differentials or the labelling.

[Stabilization, §§3–5](stabilization.md#3-realizing-the-lists-by-a-single-exact-complex)
gives a written proof of existence by adding identity pairs. An identity
pair is a direct summand consisting of two free generators of equal shift
in adjacent homological degrees, with the identity as differential.
The Lean theorem
[`MacdonaldFlow.Cone.flowResolutionConjecture_of_freeDiagrams`](../../../StanleyConj/MacdonaldFlowDiagramCriterion.lean)
takes three hypotheses. Applying `MacdonaldFlow.Cone.ambientSpaceTheorem_holds`
leaves `MacdonaldFlow.Cone.GradedResolutionTheorem`, which supplies an
ordinary graded free resolution, and `MacdonaldFlow.Cone.FreeDiagramFormula`,
which supplies integral coefficients at fixed margins. Both remain
explicit hypotheses. Neither is admitted.
