# The pairing, the cone and the flow numerator in Lean

**14 December 2026.** [MacdonaldFlowAmbient](../../../StanleyConj/MacdonaldFlowAmbient.lean)
proves `MacdonaldFlow.Cone.triangle_exists`. For nonempty inputs
and any positive ordinary Littlewood–Richardson coefficient,
Lean constructs a single graded presentation of the union tangent
cone and proves all [three equalities](guide.md#1-what-each-side-computes)
for every Macdonald family. The [lattice theorem](../../../StanleyConj/MacdonaldFlowLatticeTriangle.lean)
also gives the signed edge and block formula and the original
relative cone restriction for every triple. The two numerator
expansions agree even when the endpoint factor vanishes.

We use [the ambient calculation](../../macdonald_flow_tangent_cone.md),
`879bab1:notes/macdonald_flow_tangent_cone.md`, §§1–4, (1)–(8).
The Lean results below are in `MacdonaldFlow` or its namespace `Cone`.

## The three equalities

For $T=(\mu,\nu;\lambda)$ write $k:=|\mu|$, $N:=|\lambda|$ and
$s:=\mu'_2$. Take nonempty inputs, $N=k+|\nu|$ and a positive ordinary
LR coefficient.
Write $a(\rho)$ for the total arm length of a diagram and $b(\rho)$
for its total leg length plus its size. The integral Macdonald
pairing and the three multipliers are

~~~math
\begin{aligned}
G_T &:= \langle J_\mu\,J_\nu,J_\lambda\rangle_{q,t},\\
D_T &:= (-1)^N q^{a(\mu)+a(\nu)}t^{b(\lambda)},\\
E_s &:= \frac{B}{A}C_{h,s},\\
m_\mu &:= q^{a(\mu)}t^{k(k+1)/2}.
\end{aligned}
~~~

Here B is the reversed-hook product, A is the interaction between
growing columns and $C_{h,s}$ is the correction for their added heights h.
In Lean, $D_{T}$, $E_s$ and $m_\mu$ are
`UnionCorr.macClaimKFactor`, `prefactor` and `coneMonomial`.

Write $K_{V}$ for the K-polynomial of the scheme-theoretic cone
$\mathrm{TC}_{T}$ in the ambient representation V, evaluated at
$(q,t^{-1})$. The original ambient space $V_{T}$ is the tangent
space of the product of Hilbert schemes. A `Cone.Presentation`
specifies the second ambient space $\mathcal V_s$ and a graded
isomorphism of its cone ring with the original ring. The three
fields of `Cone.Triangle` assert

~~~math
\begin{aligned}
G_T &= D_T\,K_{V_T},                         &&\text{pairing and cone},\\
G_T &= E_s\,\mathcal N_s(T),                 &&\text{pairing and polytope},\\
\mathcal N_s(T) &= m_\mu\,K_{\mathcal V_s},  &&\text{polytope and cone}.
\end{aligned}
~~~

The geometric term in the first line is `UnionCorr.corrRestrK`.
It divides the chart value of `kTC` by that of `kTS`. The last
line uses `Cone.Presentation.coneK` in the new coordinates.

The three fields can be used together under the umbrella import.

~~~lean
import StanleyConj

open MacdonaldFlow UnionCorr SymFun

example {μ ν lam : YoungDiagram}
    (hm : 0 < μ.size) (hn : 0 < ν.size) (h : Supported μ ν lam) :
    ∃ A : Cone.Presentation μ ν lam, ∀ P : YoungDiagram → SymFun QQt,
      IsMacdonaldP macQ macT P →
        macPair macQ macT P μ ν lam = macClaimKFactor μ ν lam * corrRestrK μ ν lam ∧
        macPair macQ macT P μ ν lam =
          prefactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam ∧
        clearedNumerator P μ ν lam = coneMonomial μ * A.coneK := by
  obtain ⟨A, hA⟩ := Cone.triangle_exists hm hn h
  refine ⟨A, ?_⟩
  intro P hP
  have t := hA P hP
  exact ⟨t.pairing_cone, t.pairing_flow, t.flow_cone⟩
~~~

## Two sums over the same polytope

Each projected integral flow is counted once. A feasible return table
certifies membership. The number of such tables contributes no factor.

* With `signedPieriWeight` the sum equals $G_{T}$ for every triple
  by `macPair_eq_pieri_latticeSum`. Combining this with Claim K gives
  `pieri_latticeSum_eq_claimKFactor_mul_corrRestrK`. In mismatched
  degrees both the pairing and the restriction are zero.
* With `physicalSummand` the sum is `clearedNumerator`, denoted by
  $\mathcal N_s(T)$. The weight is the signed edge and block coefficient
  times the physical node monomial of the margins. For positive k,
  matching sizes and $\nu\subseteq\lambda$,
  `macPair_eq_prefactor_mul_latticeSum` proves the second
  equality without word hypotheses. For all triples
  `macPair_eq_flowPairing` includes the empty input by orthogonality
  and gives zero at failed size or containment tests.

## From edges to shifts

The proof uses `fd31fdf:notes/bdd_kernel_flows.md`, §§1–2, and
`f8eca6e:notes/bdd_triple_kernel.md`, §3. Fix the word, the sink
degrees r and the source alphabet X. The alphabet is regular if
the shifted letters stay distinct and nonzero as required by
`Kernel.Regular`. The physical alphabet always qualifies.

1. [Kernel.source_eq](../../../StanleyConj/MacdonaldFlowKernelSource.lean)
   expands the source product in partial fractions. `Kernel.source_coeff`
   extracts the coefficient for one intermediate position. A position
   of positive throughput contributes the full operator minus its
   constant term. Within a block, `Kernel.source_erase` removes the
   selected letter so it cannot be selected twice. Between blocks,
   `Kernel.source_shift` replaces that letter by its shifted value.
   For a block of d positions, the binomial average over active
   subsets with `blockWeight` gives one elementary shift by a subset
   of d letters. This is [Kernel.marked_shift](../../../StanleyConj/MacdonaldFlowKernelBlock.lean).
2. `Kernel.prefixSum_transfer` eliminates one vertex with a fixed
   incoming demand. `Kernel.prefixSum_word` iterates the elimination
   over the actual graph. At this stage the return table has yet to
   be imposed. The terminal function is the product of the indicated
   sink coefficients.
3. Fix a set B of sources and scale just its letters by one
   parameter. At sink i at most $s|B^c|$ slots come from unscaled
   sources. For every shift path the order of vanishing at zero
   is at least the sum of the remaining deficits. Writing c for
   the source degrees, the resulting bound is

~~~math
\sum_{j\in B}c_j \ \ge\ \sum_i \max(0,r_i-s|B^c|).
~~~

   `Kernel.cuts_iff_forced` identifies these inequalities with the
   return-table cuts. Interpolation shows that the sum of the terms
   of each smaller degree is zero. The identity still holds for
   every regular alphabet after a cut is imposed. Thus the same
   argument applies to the next cut.
   [Kernel.restrict_cuts](../../../StanleyConj/MacdonaldFlowKernelCuts.lean)
   imposes all cuts without assuming the individual discarded
   weights vanish.

4. `Kernel.lattice_by_sink` changes from integer lattice points to
   natural degrees at fixed r. Each sink degree is at most ns.
   Evaluating each finite sink polynomial and using linearity of
   the difference word proves
   [Kernel.lattice_word](../../../StanleyConj/MacdonaldFlowKernelClearing.lean)
   for arbitrary sink letters. The word must fit the graph in size
   and length. No containment or support test enters this comparison.

The [wall formulas](../../../StanleyConj/MacdonaldFlowLatticeWalls.lean)
now apply directly. `Wall.latticeSum_factorization` allows arbitrary
word coefficients on either wall. At physical nodes,
`Wall.clearedNumerator_div_windowProduct` gives the residual walk
sum without dividing by the endpoint factor.
`Wall.macPair_factorization_of_nested` restores that factor at
matching sizes and nested endpoints for positive k.
`Wall.coneK_factorization` gives the same window and residual
product for the monomial times the K-polynomial in a prescribed
presentation on Schur support.

## The strip shift and the cone

The [strip theorem](../../../StanleyConj/MacdonaldFlowStripShift.lean)
proves `stripShiftIdentity` for $\nu\subseteq\lambda$, size
difference k and any word index $\kappa$ with $|\kappa|\le k$.
It allows every overlap. We use `e8b6749:notes/bdd_shifts.md`,
§§1–2, and `f8eca6e:notes/bdd_triple_kernel.md`, §5, with the
physical columns in their original orientation.

Keep the increasing list c of growing columns fixed throughout
the computation. Write $p_i$ for the height in column $c_i$ of an
intermediate diagram $\rho$. For $\beta:=q/t$ define

~~~math
\begin{aligned}
b(a,l)&:=\frac{1-q^a t^{l+1}}{1-q^{a+1}t^l},\\
H_c(\rho)&:=\prod_i\prod_{x\in\rho\text{ in column }c_i}
  b(\mathrm{arm}(x),\mathrm{leg}(x)),\\
P_c(\rho)&:=\prod_{i < j}\frac{\beta^{p_j}}
  {\prod_{l=0}^{p_i-p_j-1}b(c_j-c_i,l)},\\
D_c(\rho)&:=P_c(\rho)/H_c(\rho).
\end{aligned}
~~~

Here $D_c$ denotes `Strip.boundary`. With $c_\nu$ and $c'_\lambda$
the lower and upper hook products, `Strip.endpoint_ratio` gives

~~~math
\frac{B}{A}=(-1)^k c_\nu\,c'_\lambda\,\frac{D_c(\nu)}{D_c(\lambda)}.
~~~

The shift vector a represents $\rho$ when $a_i+p_i=L_i$ at each
growing column and $\nu\subseteq\rho\subseteq\lambda$.

1. For a horizontal step from $\sigma$ to $\rho$,
   `Strip.Step.shiftCoeff_eq` computes the backward shift coefficient
   as the horizontal Pieri coefficient times
   $D_c(\rho)/D_c(\sigma)$. The factors on each unchanged column
   telescope by `MacDual.hstrip_unchanged_column`. An increase of the
   proposed heights at adjacent columns forces a zero cross factor.
   `Strip.State.before` constructs the previous diagram when the
   shift coefficient is nonzero.
2. For a vertical strip $\rho/\nu$, `Strip.State.stripProduct`
   computes the terminal weight as the vertical Pieri coefficient
   times $D_c(\rho)/D_c(\nu)$. We use Macdonald, *Symmetric
   Functions and Hall Polynomials*, 2nd ed. (1995), VI (6.23), p. 340,
   in [the general cell formula](../../../StanleyConj/MacVerticalPieriCell.lean).
   The original `UnionCorr.Hook21Mac` names and `Hook21MacBox`
   import still work. Reflecting the shift levels gives the rows of
   the residual strip. A repeated row makes a numerator zero.
   `Strip.exists_vertical_state` also excludes overshoots.
3. `Strip.horizontal_indicator` and `Strip.vertical_indicator` sum
   the local identities using the indicator of a shift vector
   multiplied by $D_c(\rho)/D_c(\nu)$. The horizontal generators
   commute, so reading the word from the other end gives the same
   pairing. All intermediate boundary quotients cancel.
4. `path_cancellation` replaces the terminal strip by the cleared
   product without dividing by a possibly vanishing box factor.
   [The sum over input words](../../../StanleyConj/MacdonaldFlowShiftCone.lean)
   defines `shiftNumerator`. Write $a_{\mu,\kappa}$ for
   `inputCoeff`, $C_s$ for `clearedProduct` and $S_\kappa$ for
   `pathSum` starting at zero with word $\kappa$.

~~~math
N^{\mathrm{shift}}_s(T):=\sum_\kappa
  a_{\mu,\kappa}\,S_\kappa(C_s),\qquad
G_T=E_s\,N^{\mathrm{shift}}_s(T).
~~~

`macPair_eq_prefactor_mul_shiftNumerator` proves the identity for
positive k, matching sizes and nested endpoints, including excess
overlap. `prefactor_mul_shiftNumerator_eq` identifies the product
with $D_{T}$ times $K_{V_T}$ using Claim K. For a prescribed graded
presentation on Schur support, `Cone.Presentation.shiftNumerator_eq`
and `Cone.Presentation.triangle_iff_numerators` give

~~~math
N^{\mathrm{shift}}_s(T)=m_\mu\,K_{\mathcal V_s},\qquad
\text{Triangle}\ \Longleftrightarrow\
\mathcal N_s(T)=N^{\mathrm{shift}}_s(T).
~~~

The shift sum uses subsets selected by the difference operators.
The physical flow numerator uses the individual edge and block
weights. `clearedNumerator_eq_shiftNumerator` identifies the two
sums for arbitrary diagrams and arbitrary input coefficients.

## When can we divide by the endpoint factor?

For a contained skew diagram write $V_i$ and $L_i$ for the heights
of column i in $\nu$ and $\lambda$, starting at column zero.
`prefactor_eq_zero_iff` gives the exact obstruction

~~~math
E_s=0 \quad\Longleftrightarrow\quad
  \exists i,\quad L_{i+1} > V_i+s.
~~~

The reversed hooks and the pair interactions are nonzero. A zero of
the remaining numerator forces the source column to be immediately
to the right of the sink column, at level $L_{i+1}-V_i-1$.
This level belongs to the uncancelled numerator precisely when the
two columns overlap in more than s rows.

On Schur support, `Supported.macPair_ne_zero` uses the value of
the pairing at $q=t=0$. An excess overlap forces the Pieri sum to
vanish, so `Supported.not_excessOverlap` rules it out for positive k.
Thus `Supported.prefactor_ne_zero` justifies division independently
of the physical weights and of any new embedding.

For any candidate numerator x, `Supported.eq_claimKFactor_mul_corrRestrK_div_iff`
now gives

~~~math
G_T=E_s\,x \quad\Longleftrightarrow\quad
x=\frac{D_T}{E_s}\,K_{V_T}.
~~~

`clearedNumerator_eq_corrRestrK_ratio` proves the formula for
$x=\mathcal N_s(T)$ at matching nested endpoints with positive k
and no excess overlap, even outside Schur support. For all triples
`corrRestrK_eq_flowPairing_div` divides the full pairing formula
by the nonzero signed monomial $D_{T}$.

## Constructing the presentation

[MacdonaldFlowPresentation](../../../StanleyConj/MacdonaldFlowPresentation.lean)
proves `Cone.nonempty_presentation_of_onUnion`. It suffices that both
inputs are nonempty, the sizes match, $\nu\subseteq\lambda$ and the
monomial point belongs to the union. This proof uses no admissions.
The construction uses the following lemmas in `Cone.Generators`.

1. For each plane weight d, `number` is the dimension of the span
   of the corresponding coordinate classes in the cone ring. For a
   plane-homogeneous ideal, a functional on this span gives a
   tangent direction supported on the coordinates of weight d.
   It kills the linear parts of all equations. Thus, to bound
   `number`, it suffices to find coordinates that detect every
   such direction. This is `number_le_of_detect`.
2. Add a frame for $W:=I_\nu/I_\lambda$. Use the chart and lowest
   forms of the algebraic window germ note, `window_germ_algebraic.tex`,
   build of 8 December 2026, Proposition 2.4 and Corollary 4.5.
   The comparison uses `UnionCorr.WGA.chartTC` and `UnionCorr.WGA.lowFormsA`.
   The inclusion `UnionCorr.WGA.aIdeal_le_piIdeal` suffices. Additional
   equations can only decrease the generator count.
3. Keep the variation of the first input ideal, all entries of the
   variation of multiplication by y, and selected entries for x.
   To check injectivity, set the first two variations to zero.
   Let B denote multiplication by y on W and let a be the remaining
   variation of multiplication by x. Differentiating commutation
   and the equation of $xy^s$ minus its universal remainder gives

   ~~~math
   aB=Ba,\qquad aB^s=0.
   ~~~

   The remainder equation is `second_equation` and the cutoff is
   `variation_cutoff`. A y-linear map is determined by the image of
   the first cell of each vertical chain. Only the last s cells of a
   target chain can occur in that image. The distance from the last
   target cell gives the direct level. The lemmas `chain_zero`,
   `label_injective` and `label_weight` give distinct direct slots
   with the required weights even if several weights coincide.
4. Let D denote the endomorphism character of W, L the free chart
   character `smoothChar`, $T_\mu$ the first Hilbert tangent character,
   $D_s$ the direct slots and M the mixed hook character. Write C
   for the character counted by `number`, $u:=t^{-1}$ and $\beta:=qu$.
   The bound `framed_bound` and the multiset identity `balance` give

   ~~~math
   \begin{aligned}
   C+D &\le T_\mu+uD+D_s+L,\\
   V_T+D_s+\beta D+D &= T_\mu+uD+D_s+L+M+qD.
   \end{aligned}
   ~~~

   The inequality is coefficient by coefficient. The second line
   uses `mixed_char`, proved by telescoping row and column changes.
   Cancelling the frame D now gives `ambient_bound`,

   ~~~math
   C+M+qD\le V_T+D_s+\beta D.
   ~~~

5. It follows that subtraction in `Cone.ambientWeights` is exact.
   The result has $2N+k+n^2s$ entries, where n counts the growing
   columns. Choose a basis in each degree-one weight space, assign
   it to ambient coordinates and send the unused coordinates to zero.
   The map from the new polynomial ring onto the original cone ring
   has homogeneous kernel. The resulting quotient isomorphism and its
   inverse preserve the two plane weights and ordinary degree.
   This is `presentation_of_bound`. All these steps use the
   lowest-form ideal with its scheme structure.

On Schur support, specialization at the Schur point gives a nonzero
Macdonald pairing. Claim K then places the monomial point on the
union by `on_union`. This proves `Cone.nonempty_presentation`.
The argument does not require an identification of the individual
summands of the transverse slice in (6).

## What changes with the embedding

Let $`\mathsf e(V):=\prod_{w\in V}(1-w)`$ with weights counted
with multiplicity. For any presentation, `Cone.Presentation.kPoly_eq`
writes the new K-polynomial as the ambient difference operators
applied to the original Hilbert function. The graded isomorphism
retains ordinary degree. Consequently two such presentations have
identical refined K-polynomials, by `Cone.Presentation.kPoly_eq_of_presentation`.

The difference operators commute. Applying those for both coordinate
systems to this common Hilbert function gives
`Cone.Presentation.changeAmbient_refined`. Specializing, using the
chart tangent formula and cancelling the nonzero chart factor gives
`Cone.Presentation.changeAmbient` at matching sizes,

~~~math
\mathsf e(\mathcal V_s)\,K_{V_T}
  = \mathsf e(V_T)\,K_{\mathcal V_s}.
~~~

The weights of $V_{T}$ are nontrivial. Some direct slots can have
weight one, so their Euler product cannot be cancelled in general.
`Cone.ambientWeights` subtracts multisets before specialization.
`Cone.HasAmbientWeights.weights_eq` certifies that the subtraction
is exact when the proposed character is realized.

Cross multiplying (8) gives the scalar identity
`Cone.EndpointIdentity`,

~~~math
D_T\,\mathsf e(V_T)
   = E_s\,m_\mu\,\mathsf e(\mathcal V_s).
~~~

Multiplying the change of ambient space by $E_s m_\mu$ and using
this identity gives $G_{T}=E_s m_\mu K_{\mathcal V_s}$. Conversely,
on Schur support the original cone restriction is nonzero. Cancelling
it recovers the scalar identity. These two implications explain
`Cone.triangle_iff`. Given a presentation and Schur support, the three
equalities hold exactly when the physical sum gives the pairing with
factor $E_s$ and the scalar identity holds.

## Proof of the endpoint identity

`Cone.Character.character_identity` sums (9)–(11) against any
function on the two weight exponents with values in an additive
commutative group. In each row the successive changes in arm
length telescope. In each pair of columns, taking the difference
between the two twists of the endomorphism character leaves only
the chain endpoints. The diagonal terms cancel. The two orientations
of a strict pair contribute the interaction plus a character minus
its dual.

The [Euler calculation](../../../StanleyConj/MacdonaldFlowEuler.lean)
records a product as an integer counting its zero factors and a
unit giving the product of all its nonzero factors. This permits
cancellation of the same trivial slots on both sides. For a nontrivial
weight w the ratio of the factor for w and that for its inverse
is $-w$. Applying this to the antisymmetric part leaves the
determinant. The sign of each reversed initial hook cancels the
sign from its inversion. The remaining sign is $(-1)^N$.

Write $h_i:=L_i-V_i$ and $\tau(k):=k(k+1)/2$. The
[determinant proof](../../../StanleyConj/MacdonaldFlowDeterminant.lean)
uses

~~~math
\tau(k)=\sum_i\tau(h_i)+\sum_{i < j}h_i h_j.
~~~

The first sum comes from the mixed hooks and the second from the
strict pairs. `Cone.Character.virtual_endpoint` gives (8) at the
level of these additive data under containment, matching sizes
and no excess overlap. `Cone.HasAmbientWeights.endpointIdentity`
uses the weight balance to recover the specialized Euler products
on Schur support with positive k. These proofs have no admissions.

## Transfer across first inputs

Fix $\nu,\lambda$. Write $U_s$ for the new level of direct slots
when the capacity increases from s to $s+1$. Its Euler product is

~~~math
\mathsf e(U_s)=\prod_{i,j}(1-u^s Z_i X_j),\qquad u:=t^{-1},
~~~

where $Z_i$ and $X_j$ are the sink and source nodes.
`Cone.directWeight_eval` identifies each slot with the corresponding
node monomial. Below the source height the factor occurs in the
numerator of the old correction. From that height onwards it is
nonzero and occurs in the denominator of the new correction. Hence
`Cone.prefactor_succ` gives $E_s=E_{s+1}\mathsf e(U_s)$ even
when a new slot has weight one.

Take another input $\kappa$ of size k and set $r:=\kappa'_2$.
Write $T'=(\kappa,\nu;\lambda)$ and $\mathcal V'_r$ for its
second ambient space. Subtracting the two character equations
cancels the mixed hook and endomorphism terms. Iterating the level
identity gives `Cone.prefactor_mul_planeEuler_eq`,

~~~math
E_s\,\mathsf e(\mathcal V_s)\,\mathsf e(V_{T'})
  = E_r\,\mathsf e(\mathcal V'_r)\,\mathsf e(V_T).
~~~

The arm contribution of the first input cancels in $D_{T}/m_\mu$.
Thus `Cone.endpointIdentity_iff_of_same_skew` transfers (8) in
either direction. It needs just the two `Cone.HasAmbientWeights`
equalities and equal input sizes. `Cone.Triangle.of_same_skew`
transfers a proved triangle on Schur support when the target has
a presentation, a nonempty first input and the word comparisons.

## Scope and proof dependencies

`Cone.ambientSpaceTheorem_holds` proves (4) for nonempty inputs
and every positive ordinary LR multiplicity.
`Cone.triangle_exists_of_onUnion` also works outside Schur support
when the monomial triple is on the union, the sizes match, both
inputs are nonempty, the second diagram is nested and there is
no excess overlap. For a supplied presentation,
`Cone.Presentation.triangle_of_not_excessOverlap` only needs a
nonempty first input, matching sizes, nested second diagram and
no excess overlap.

The edge sum, its comparison with the pairing, the construction
from a point of the union, the change of ambient space and the
endpoint identity have no transitive admissions. The geometric
comparison and the proof of point membership from Schur support
use [Claim K](../../grojnowski_union/k_theoretic_union_theorem.md#from-the-theorem-to-claim-k). Their only transitive
admissions are two cited inputs from Haiman,
`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat` and
`UnionCorr.haiman2001_theorem_2_monomial_fibre`. The
[progress record](progress.md#the-ambient-theorem) lists the
verification commands and code revision.

The separate `Cone.FlowResolutionConjecture` asks for a free
resolution with a labelling that realizes individual flow weights
in the prescribed groups. The three equalities constrain the
alternating character. They do not produce the differentials
or the labelling.
