# The equivariant Macdonald Littlewood–Richardson coefficient

**Lean, 16 December 2026.** For every triple the integral
Macdonald pairing is a specialization of a finite torus
character defined by the tangent cone. The geometric Weyl
group fixes the character coefficient by coefficient.
Repeated coordinate characters are allowed.

## 1. The class and its normalization

Let $T=(\mu,\nu;\lambda)$ and $N=|\lambda|$. Write $V_T$ for the
tangent space of the product of Hilbert schemes at the monomial
triple and $X_T:=\mathrm{TC}_T$ for the scheme-theoretic tangent
cone of the union correspondence inside it. Let G be the linear
stabilizer of its ideal. Choose a torus S in G acting diagonally
in the chosen coordinates. The grading must recover plane weights
and ordinary degree by restriction.

For the inclusion $i:X_T\to V_T$ and origin $o:\mathrm{pt}\to V_T$,
the geometric interpretation of the numerator is

```math
 \mathcal K_T^G:=L o^*i_*[\mathcal O_{X_T}]
 =\sum_j(-1)^j [\mathrm{Tor}^{ℂ[V_T]}_j(ℂ[X_T],ℂ)] .
```

The derived restriction records the equations of the embedding.
We use weights of polynomial coordinates, so an equation
setting a coordinate of weight w to zero contributes $1-w$.

Lean uses the restriction to S in Hilbert numerator form.
For the coordinate weights $w_i$ this is

```math
 \mathcal K_T^S(\zeta):=
 \left(\prod_i(1-\zeta^{w_i})\right)
 \sum_\gamma \dim ℂ[X_T]_\gamma\,\zeta^\gamma .
```

See Knutson and Miller,
[*Gröbner geometry of Schubert polynomials*, Ann. of Math. 161 (2005),
Definition 1.2.2 and the following paragraph, p. 1257](https://annals.math.princeton.edu/wp-content/uploads/annals-v161-n3-p04.pdf#page=13).
The implementation uses `Geo.kPoly`. Ordinary degree makes
the grading positive, and `Geo.kPoly_support_finite` proves
the numerator is finite. An identification in a formal
representation ring of G via derived functors is outside
these Lean results.

For matching sizes put $n(\eta):=\sum_{i\ge1}(i-1)\eta_i$ and define

```math
 \boxed{G_T(q,t,\zeta):=
 (-1)^N q^{n(\mu')+n(\nu')}t^{n(\lambda)+N}\,
             \mathcal K_T^S(\zeta).}
```

The two parameters of the signed monomial are independent
of ζ until evaluation. For unequal sizes define the character
to be zero. Off the correspondence its vanishing follows
from the unit ideal in the chart.

In [UnionMacEquivariant.lean](../../StanleyConj/UnionMacEquivariant.lean)
the namespace is `UnionCorr`. For a lattice with basis L,
`geometricKCharacter` is a finitely supported integer function
on `L →₀ ℤ`. The definition `equivariantMacPair` has coefficients
in `QQt`, the field of rational functions in q and t.
Theorem `equivariantMacPair_apply` identifies each coefficient
at matching sizes with the signed monomial times an integer.
Theorems `equivariantMacPair_eq_zero_of_size_ne` and
`equivariantMacPair_eq_zero_of_not_onUnion` hold before evaluation.

## 2. From the chart to the tangent space

[UnionMacEquivariantCone.lean](../../StanleyConj/UnionMacEquivariantCone.lean)
constructs the ambient comparison in `UnionCorr.TangentCoordinates`.

* `nonempty` combines three presentations of the tangent
  spaces of the Hilbert scheme charts. It works for any
  partitions, including the empty partition.
* `coneIdeal` is the image of the chart tangent cone ideal
  in this polynomial ring. The chart tangent-space equations
  already vanish on the cone. Theorem `cone_equiv` gives an
  equivariant isomorphism on coordinate rings and `hilb_eq`
  gives equality of Hilbert functions. The argument uses
  the scheme ideal without taking its radical.
* `weights_le` gives the inclusion of the multiset of tangent
  weights in that of chart weights. Its proof uses divisibility
  of products of linear forms and the ordinary degree one
  of each coordinate.

Let E be the Euler product over the difference multiset
`normalWeights`. Theorems `kTC_eq` and `kTS_eq` prove,
before evaluation,

```math
 K_{\mathrm{chart}}(X_T)=E\,K_{V_T}(X_T),\qquad
 K_{\mathrm{chart}}(V_T)=E.
```

Theorem `kEval_eq_corrRestrK` cancels the common nonzero factor
at the physical parameters. This proves the comparison with
[the chart denominator in Claim K](../grojnowski_union/k_theoretic_union_theorem.md#4-the-ambient-denominator-in-lean)
without assuming a comparison to any other model of the cone.

## 3. Weyl invariance

The group in [GenGeometricWeylK.lean](../../StanleyConj/GenGeometricWeylK.lean)
is the normalizer quotient from [GenGeometricWeyl.lean](../../StanleyConj/GenGeometricWeyl.lean),

$$ W_G:=N_G(S)/Z_G(S). $$

These results apply to any diagonal subgroup with the indicated
character lattice. No classification of the stabilizer or
maximality proof is required. In `UnionCorr.MonSymm`,
`DiagonalLattice` embeds the lattice into characters of the
subgroup and matches the coordinate characters. The structure
`WeylGrading` includes the action by inverse conjugation.
When the coordinate weights generate the lattice,
`DiagonalLattice.weylGrading` constructs this action.

A representative g with nonzero entry in row i and column j
sends the character of j to that of i. Invertibility gives a
nonzero term in the determinant, so the two lists of weights
agree as multisets. Conjugation therefore preserves the group
generated by these characters. On graded pieces use the
whole linear substitution by g, which preserves the ideal.
The permutation chosen from the determinant need not preserve
the ideal. This distinction allows weight multiplicities.

Theorem `WeylGrading.kPoly_invariant` proves invariance of the
integral numerator. In `UnionCorr` the corresponding results
for the pairing are `equivariantMacPair_weyl` and
`equivariantMacPair_weyl_of_generators`. They imply

$$ G_T(q,t,w\zeta)=G_T(q,t,\zeta). $$

For a lattice substitution ζ, `evalEquivariantMacPair_weyl`
uses the action by precomposition with the inverse. The optional
condition `ConeGrading.IsRelative` fixes the plane exponents of
every Weyl-invariant character at their physical values.
The physical substitution satisfies this condition and
`ConeGrading.IsRelative.weyl` proves its stability.

## 4. Physical specialization

A `UnionCorr.ConeGrading` gives weights making the actual
cone ideal homogeneous and a restriction of lattices that
recovers the physical plane weights together with total
degree on each coordinate. Every tangent presentation
admits `TangentCoordinates.planeGrading`. Computing a larger
torus or a basis diagonalizing it for a particular triple
is a separate group calculation.

Theorem `ConeGrading.physical_kPoly` sums the coefficients over
the fibers of the restriction. Then `geometricKCharacter_physical`
forgets ordinary degree and evaluates a plane weight $(a,b)$
as $q^a t^{-b}$. By §2, `evalEquivariantMacPair_physical_eq_corrRestrK`
identifies the result after multiplying by the signed monomial
with the same monomial times `corrRestrK`. This calculation is
independent of Claim K.

Write $\rho_T$ for the physical torus map. For any Macdonald
family satisfying `SymFun.IsMacdonaldP`,

```math
 G_T(q,t,\rho_T(q,t^{-1}))=\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}.
```

Theorem `evalEquivariantMacPair_physical_of_unionMacAll` uses
Claim K explicitly. Theorem `evalEquivariantMacPair_physical`
supplies `UnionCorr.unionMacAll`. Neither theorem assumes
matching sizes, containment or Schur support. At unequal sizes
the scalar product vanishes by homogeneity. Finally,
`evalEquivariantMacPair_weyl_physical` gives the same value
on the entire Weyl orbit of the physical substitution.

## 5. Verification and dependencies

On 16 December 2026 `lake build` passed. Kernel replay with
`scripts/Replay.lean` passed on all three new modules.
`tools/check_layers.sh` reported no forbidden imports and the
strict admission report found no unclassified declarations.

Checks with `#print axioms` and `#sorry_deps` found no admissions
in the definition, geometric comparisons, Weyl invariance or
specialization with Claim K as a hypothesis. The two results
supplying the library proof of Claim K depend transitively on
the following [published inputs](../grojnowski_union/k_theoretic_union_theorem.md#published-inputs).

* `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`
  is the ordered-chart flatness input from Haiman's Theorem 1.
* `UnionCorr.haiman2001_theorem_2_monomial_fibre` is the monomial
  fiber character input from Haiman's Theorem 2.
