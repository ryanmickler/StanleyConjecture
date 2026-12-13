# Statement F_K and the union correspondence

**Statement F_K** says that convolution along the union correspondence becomes
multiplication of symmetric functions. Write $\star$ for `corrProdK` and
$\iota$ for `toSymK`. For any Macdonald family and finitely supported classes
$a,b$ on Young diagrams, Lean proves

```math
\iota(a\star b)=\iota(a)\,\iota(b).
```

The proof uses [two published inputs](#published-inputs). The target is
`union_correspondence_note.tex`, Appendix F, Theorem F.2 (commit `a0b4982`,
9 December 2026). The [definitions](../../StanleyConj/UnionFK.lean) follow
Appendix C, equation (C.4) and Proposition C.2. For the full argument, see
[the affine calculations and finite jets](affine_calculations.md).

```lean
import StanleyConj.UnionFKTheorem

#check UnionCorr.coefK_eq_shiftedLR
#check UnionCorr.unionMacAll
#check UnionCorr.union_correspondence_k_product_eq_macdonald_j_product_holds
```

Read [From F_K to Claim K](union_product_theorem.md) for the tangent-cone formula
and a worked example with three boxes. The [proof map](#proof-map-for-statement-f_k)
below explains how to prove multiplicativity itself.

## The fixed-point reduction

A Young diagram $\rho$ labels the monomial ideal $I_\rho$ whose quotient
has the boxes of $\rho$ as a monomial basis. The union correspondence
is the closure of the graph taking two disjoint subschemes to their
union. Fix the triple $T=(\mu,\nu;\lambda)$ of monomial points with
$N=|\mu|+|\nu|=|\lambda|$. The two numbers below lie in $\mathbb Q(q,t)$.

**Geometric coefficient.** Write $E_\rho$ for the cotangent Euler factor
at $I_\rho$ and $A(\rho)$ for the sum of the arm lengths of $\rho$.
The fixed class $\delta_\rho$ has value $E_\rho$ at $\rho$ and zero
elsewhere. Its image is $`\iota(\delta_\rho)=n_\rho\,J_\rho`$, where
$n_\rho=(-1)^{|\rho|}q^{-A(\rho)}t^{-|\rho|}$ is `normK`.

In $\delta_\mu\star\delta_\nu$ the two input values cancel the two input
Euler factors in (C.4). Expanding in fixed classes divides by $E_\lambda$.
Passing to the $J$ basis contributes $n_\lambda/(n_\mu n_\nu)$.
Write $K^\vee_{T}$ for the K-polynomial of the union tangent cone divided
by that of the ambient tangent space, both in the same chart coordinates
at $(q,t^{-1})$. Thus [`FKProofs.coefK`](../../StanleyConj/UnionFKProofs.lean) is

$$ q^{A(\mu)+A(\nu)-A(\lambda)} \left(\frac{t}{q}\right)^N \frac{K^\vee_{T}}{E_\lambda}. $$

**Shifted product coefficient.** For the shifted integral Macdonald basis
$`J^\#_\rho`$, define $`d^\rho_{\mu\nu}`$ by

```math
J^\#_\mu J^\#_\nu = \sum_{|\rho|\le N} d^\rho_{\mu\nu}\,J^\#_\rho.
```

Taking degree $N$ gives the product of the ordinary integral forms.
Consequently $d^\lambda_{\mu\nu}$ is the coefficient of $J_\lambda$ in
$J_\mu J_\nu$. See [the top-degree argument](../../StanleyConj/UnionFKNested.lean).

The [coefficient theorem](../../StanleyConj/UnionFKTheorem.lean#L46) equates
these numbers for every matching triple. It makes no assertion about
lower degrees of the shifted product.

## From F_K to Claim K

Let $`G_{T}:=\langle J_\mu\,J_\nu,J_\lambda\rangle_{q,t}`$ and write
$L(\lambda)$ for the sum of the leg lengths. Apply F_K to the two fixed
classes, then pair the product with $J_\lambda$. The squared norm of
$J_\lambda$ cancels the norm in $E_\lambda$, giving

$$ G_{T}=(-1)^N q^{A(\mu)+A(\nu)}t^{L(\lambda)+N}K^\vee_{T}. $$

The [step-by-step derivation](union_product_theorem.md) follows Proposition C.2
from (i) to (iii). The proof below runs in the other direction. Lean
first proves Claim K at every matching triple from the coefficient
comparison, then uses (iii) ⇒ (i) to deduce F_K.

## Proof map for Statement F_K

For two nonempty inputs, the two calculations below evaluate the same
alternating trace on the homology of the ordered complex. One calculation
uses the tangent cone and the other uses the Hall pairing.

```mermaid
flowchart TD
    R["Ordered resolution of the local union ring"] --> T["Alternating Tor character"]
    T --> J["Finite differences of jet traces"]
    J --> K["Union numerator divided by ambient numerator"]
    T --> H["Permutation average and Hall pairing"]
    F["Haiman's monomial fibre formula"] --> H
    H --> M["Normalized Macdonald pairing"]
    K --> C["Geometric coefficient equals top-degree shifted coefficient"]
    M --> C
    U["Empty input gives the unit"] --> C
    C --> A["Claim K at every matching triple"]
    A --> P["Statement F_K by Proposition C.2"]
```

### From the affine calculations to Statement F_K

1. **Resolve the union locally.** Flatness gives a common free chart for the
   ordered input and output algebras. The cycle height bound gives
   acyclicity. The stronger bound at collisions rules out additional
   associated primes there. This gives a [projective resolution](../../StanleyConj/UnionFKLocalRestriction.lean).
   Its zeroth homology has the [union ideal as its annihilator](../../StanleyConj/UnionKernelUnion.lean).
   This is an equality of ideals on the regular principal free open, including
   collisions. The [details](affine_calculations.md#scheme-theoretic-comparison-and-projective-resolution)
   explain why equality after taking radicals alone would be insufficient.
2. **Compute the geometric trace.** Let $V_{T}$ be the tangent space to the
   product of the three Hilbert schemes, and let $C_{T}$ be the tangent cone
   to the union correspondence. Write $K$ for the chart K-polynomial at
   $(q,t^{-1})$ and $`\mathrm{Tr}_{\mathrm{Tor}}`$ for the alternating
   trace on the derived fibre. Applying the same [finite differences](affine_calculations.md#finite-jets)
   to the local resolution and to both cone characters gives
   $`\mathrm{Tr}_{\mathrm{Tor}}\,K(V_T)=K(C_T)`$.

   [Cancelling the nonzero ambient factor](../../StanleyConj/UnionFKJetComparison.lean)
   gives $`\mathrm{Tr}_{\mathrm{Tor}}=K^\vee_{T}`$ even at a collision.
3. **Compute the character by the Hall pairing.** The [fixed complex](../../StanleyConj/UnionFixedKernelCharacter.lean)
   has the same alternating trace on terms and homology. Averaging over
   permutations of the two input blocks gives the fibre Frobenius series.
   Duality evaluates the inputs at $(q^{-1},t)$ and the output at
   $(q,t^{-1})$. The [Hall calculation](../../StanleyConj/UnionFKHallComparison.lean)
   supplies the normalization relating that trace to the Macdonald pairing.
4. **Compare at one triple.** [`coefK_eq_shiftedLR_of_tor_restriction`](../../StanleyConj/UnionFKDerivedRestriction.lean)
   turns the trace identity into the coefficient equality. If either input
   is empty, [the diagonal calculation](../../StanleyConj/UnionFKDiagonal.lean)
   gives the same Kronecker delta on both sides. No resolution chart is
   required in those cases.

### Off the union

Outside the union, some [defining equation](../../StanleyConj/UnionFKProofs.lean)
has nonzero constant term. Its lowest homogeneous part is a unit, so the
tangent cone is empty. The equation itself is a unit in the
ambient local ring, so the local union ring and all its derived fibre groups
are zero. Applying the same pointwise comparison proves
[`offUnionVanish`](../../StanleyConj/UnionFKOffUnion.lean), the vanishing assertion
of Corollary F.3. This proof uses the two inputs below through the ordered
resolution and Hall pairing. The vanishing of the derived fibre replaces the
finite-jet calculation in this case.

## Published inputs

These are the two transitive `sorry` dependencies of the product and
coefficient theorems. Only flatness enters the geometric trace comparison.
The two jet-to-cone identifications have no admissions.

| Source | Input in Lean |
| --- | --- |
| [Haiman, *Hilbert schemes, polygraphs and the Macdonald positivity conjecture*, v2, Theorem 1 and §5.1, p. 57](https://arxiv.org/pdf/math/0010246v2#page=57) | [Flatness of the ordered cover over a Hilbert chart](../../StanleyConj/UnionProcesiFreeOpen.lean). The total space is reduced before base change. Individual fibres can have nilpotents. |
| [Haiman, v2, §3.9, (53), (55)–(56) and Theorem 2, pp. 22–23](https://arxiv.org/pdf/math/0010246v2#page=22) | [The Frobenius series of the monomial fibre is the modified Macdonald function](../../StanleyConj/UnionFKHaimanCited.lean). The Hall pairing and the coefficient comparison are proved in Lean. |

For the ambient chart, [the proof of Stacks 00TS](../../StanleyConj/WGASmoothAtRegular.lean)
gives a smooth principal neighborhood of each regular closed point. Lean proves
[the implication (1) ⇒ (4)](https://stacks.math.columbia.edu/tag/00TS) for
finite type algebras over any algebraically closed field.

## Interfaces for smoothness

Import `StanleyConj.StanleySmoothS` for
[`UnionCorr.StanleySmooth.onUnion_of_lrCoeff`](../../StanleyConj/StanleySmoothS.lean).
At matching sizes, a nonzero Schur Littlewood–Richardson coefficient
implies membership in the union. The proof uses off-union vanishing and
specialization at zero. At multiplicity one the [proof of Statement (S)](../stanley_8_5/smoothness_and_8_5.md)
uses this membership result. Import [`StanleyConj.SmoothHornFinal`](../../StanleyConj/SmoothHornFinal.lean)
for `UnionCorr.StanleySmooth.statementS_holds` and the resulting proof of
Stanley's Conjecture 8.5.

For the chart results below, import the linked module with prefix
`StanleyConj.` and open `UnionCorr.Isospectral`. All six use only
standard Lean axioms.

| Declaration | Application |
| --- | --- |
| [`chartDistinctPointsDense μ`](../../StanleyConj/UnionChartDensity.lean) | For a chart function, vanishing at all complex points with an injective ordered spectrum implies vanishing at every complex point. |
| [`ker_genericConfigurationChart_eq_nilradical μ`](../../StanleyConj/UnionChartComponent.lean) | The kernel of generic evaluation is the nilradical of the chart ring. This alone gives equality only after reduction. |
| [`isUnit_map_pairChartDet_iff e f`](../../StanleyConj/UnionDisjointChart.lean) | Over any commutative ring the determinant is invertible exactly when the input ideals are comaximal and their intersection has the output monomial basis. |
| [`disjointUnionChart_etale`](../../StanleyConj/UnionDisjointEtale.lean) | The map from the output chart ring to the determinant localization of the pair chart is étale. |
| [`mem_unionZeroLocus_iff_eq_inf_of_disjoint e h₁ h₂ h hc`](../../StanleyConj/UnionFibreIncidence.lean) | For three complex chart points with comaximal inputs, membership in the zero locus of the union ideal is equivalent to the output ideal being the intersection. |
| [`unionIdeal_le_ker_of_disjoint_family`](../../StanleyConj/UnionDisjointEquations.lean) | The graph equations imply all union equations over an affine complex base when the inputs are comaximal and factor through the reduced charts. |

Here `e : Cell lam ≃ Cell μ ⊕ Cell ν` specifies the splitting. The definitions
`IsChartPoint`, `pointIdeal`, `evalPair` and `cellMono` now allow an arbitrary
commutative coefficient ring. Use `cellMono (R := ℂ)` when the expected
type no longer determines the coefficient ring.
