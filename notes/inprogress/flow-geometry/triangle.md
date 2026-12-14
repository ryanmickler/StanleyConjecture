# The pairing, the cone and the flow numerator in Lean

**13 December 2026.** The [triangle module](../../../StanleyConj/MacdonaldFlowTriangle.lean)
proves the change of ambient space for a given presentation of the
union tangent cone. It reduces the [three equalities](guide.md#1-what-each-side-computes)
to a comparison of lattice weights and an identity of rational functions.
The [endpoint proof](../../../StanleyConj/MacdonaldFlowEndpointIdentity.lean)
establishes the scalar identity on Schur support from the prescribed
weights alone. It needs neither a choice of equations nor a comparison
of lattice weights.

We use [the ambient calculation](../../macdonald_flow_tangent_cone.md),
`879bab1:notes/macdonald_flow_tangent_cone.md`, §§1–4, (1)–(8).
The Lean results below are in `MacdonaldFlow` or its namespace `Cone`.

## The three equalities

For $T=(\mu,\nu;\lambda)$ write $k:=|\mu|$, $N:=|\lambda|$ and
$s:=\mu'_2$. Take $N=k+|\nu|$ and positive ordinary LR coefficient.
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
  `macPair_eq_prefactor_mul_clearedNumerator` proves the second
  equality under `FittingWordComparisons`. The theorem
  `fittingWordComparisons_iff` reduces this condition to
  `FittingClearedWords`. Only the clearing of nonempty words with
  nonzero coefficient whose blocks fit the alphabet is required,
  and only in the absence of excess overlap.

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
weights. The equality of these two sums is the remaining
combinatorial claim.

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

With the fitting-word comparisons, `Supported.clearedNumerator_eq`
proves this formula for $x=\mathcal N_s(T)$.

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

## What remains open

`Cone.Presentation.triangle` combines the graded presentation
and `FittingWordComparisons` on Schur support with positive k.
`Cone.Presentation.triangle_of_clearedWords` needs only the clearing
part of this comparison.
`Cone.ambientSpaceTheorem_iff` proves that on supported triples
with nonempty inputs the global theorem is equivalent to existence
of a presentation and the physical pairing formula. The scalar
identity and the strip comparison are proved. The general construction
of the presentation and the constant term proof for the edge and block
weights in `fd31fdf:notes/bdd_kernel_flows.md`, §§1–2, remain to be
formalized.

The change of ambient space and the scalar transfer have no transitive
admissions. Results using [Claim K](../../fk_to_claim_k.md) depend
on two cited Haiman inputs,
`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat` and
`UnionCorr.haiman2001_theorem_2_monomial_fibre`. The
[progress record](progress.md#the-three-equalities) lists the
verification commands and code revision.
