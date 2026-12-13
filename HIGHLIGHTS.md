# Highlights

This page records which results are proved, what they depend on, and which are only stated.
[`scripts/Highlights.lean`](scripts/Highlights.lean) reports the axioms, transitive `sorry`
dependencies, and selected explicit hypotheses for the main declarations. CI compares that
output with [`scripts/highlights.expected`](scripts/highlights.expected); the explanations here
are maintained separately. [`scripts/sorry_report.py`](scripts/sorry_report.py) lists declarations
that themselves contain `sorry`.

**Reading the status**

* **Proved**: the declaration has no `sorry` dependencies and uses only standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
* **Proved, up to cited results**: the proof depends on cited results left as `sorry`, including
  results whose form in this library is ours.
* **Conditional**: the theorem takes a named proposition as an explicit hypothesis. Any additional
  `sorry` dependencies are listed separately.
* **Stated**: a proposition with no proof in this library. Defining it does not add an axiom.

**Reading the figures**

The Young diagrams use French notation, with the longest row at the bottom.
Blue U and green L denote upper and lower hooks. When two diagrams appear above a
line and one below, the letters show the states used in the hook ratio. Multiplying
by the output norm replaces every denominator hook with its opposite hook in the
integral pairing. See [`StanleyDiagram.value`](StanleyConj/StanleyDiagram.lean#L81).

## Stanley's conjectures

### Conjecture 8.3 for `ν = (2, 1^k)`

**Proved without admissions.** For every `μ`, `λ` and `k ≥ 0`, the integral pairing
`⟨J_μ J_{(2,1^k)}, J_λ⟩_α` is a polynomial in `α` with coefficients in `ℕ`.
The [theorem](StanleyConj/Hook21Combined.lean)
`stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_of_bdd_and_pieri`
uses only the higher-multiplicity part of the [Macdonald proof](#macdonald-nonnegativity-for-the-hook-family).
For a vertical strip occupying at least three columns, its expansion lies in
$\mathbb N[\alpha,\gamma]$. Setting $\gamma=0$ gives the integral Jack pairing
by [`SymFun.jack_nonneg_of_bdd`](StanleyConj/BddJackSpecialization.lean).
In the other four cases the Jack double Pieri calculation suffices.
The [comparison guide](notes/bdd_hook_comparison.md) gives the normalization and examples.

The [independent Jack theorem](StanleyConj/Hook21Target.lean)
`stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_holds` uses the same
case split and a geometric proof for the first case.

1. The double Pieri rule writes the pairing as `g_T = c_μ c_ν c'_λ g^P_T`, with
   `g^P_T = Σ_ρ ψ'_{ρ/μ} ψ'_{λ/ρ} − c_k [λ/μ vertical] ψ'_{λ/μ}` (`Hook21.jackPair_hook21`).
2. The shape of `λ/μ` determines which argument applies.
   * For a vertical strip in at least three columns, the [Jack link](StanleyConj/ZetaTarget.lean)
     expresses the window factor as a signed multidegree. In a monomial
     degeneration the top-dimensional components contribute products of
     linear hooks with positive multiplicities.
   * For a two-column vertical strip, `Hook21.natPoly_twoCol` cancels
     the Pieri denominators against hooks. For a horizontal domino with
     one box in each of `k` other rows, `Hook21.natPoly_domino` uses a
     Stanley diagram with switches. Both proofs have no admissions.
   * For a one-column vertical strip and all remaining shapes, the
     Pieri expression `g^P_T` vanishes, also without admissions.

All five admissions of this second proof occur in the geometric case. None assumes a case of Conjecture 8.3.

**Two are external results.** Knutson and Miller prove additivity and positivity of
[multidegrees](StanleyConj/GeoExternal.lean) in
[Theorems 1.7.1 and D](https://arxiv.org/pdf/math/0110058v3#page=17).
The [commutative algebra of the charts](#commutative-algebra-of-the-charts) is proved in Lean.

**Three include arguments from our notes.**

* [Nested pairs in two charts](StanleyConj/WGANested.lean). Gangopadhyay, Rasul and Sebastian
  [prove irreducibility for a smooth projective surface](https://arxiv.org/pdf/2209.09003v2#page=8)
  in Theorem 3.8. The window germ note, Proposition 5.2, restricts to pairs supported in the
  affine plane. [Haiman's Proposition 2.1](https://math.berkeley.edu/~mhaiman/ftp/hilb-qtcat/discrete-math.pdf#page=6)
  supplies the charts for the passage to primeness of the vanishing ideal.
* [Product of stratum classes](StanleyConj/UnionJackTheorem.lean). Costello and Grojnowski
  [state the Fock space product](https://arxiv.org/pdf/math/0310189v1#page=18) in Theorems 6.1.1–6.1.2.
  Mozgovoy uses its equivariant form on Nakajima monomials in the
  [proof of Theorem 1.4](https://arxiv.org/pdf/2612.06115v1#page=8). The union note, Theorem A.2,
  proves the binomial formula for stratum closures. Lean admits its fixed-point restrictions.
* [Jack fixed-point formula](StanleyConj/UnionJackTheorem.lean).
  Nakajima gives the monic and integral forms in [Theorem 3.18 and the discussion after
  Corollary 3.20](https://arxiv.org/pdf/1401.6782v1#page=21). Proposition A.5 and Theorem A.6
  of the union note identify his map with `Ψ ∘ ς` after exchanging the coordinate weights.

#### Five skew shapes

Fix $\mu=\nu=(2,1)$, so $k=1$. Each diagram shows a possible output $\lambda$.
The three plus signs mark $\lambda/\mu$, and $c$ denotes the Schur coefficient.

![Single-column, two-column and three-column strips, a domino with one more box, and a row of three boxes](docs/hook-cases.svg)

In the first three diagrams the skew cells form a vertical strip. Each occupied
column gives one choice for the last box in the double Pieri rule. Subtracting
the vertical-strip term leaves $c=0,1,2$, respectively. The fourth diagram
allows only the right end of the domino as the last box. In the fifth, deleting
one box still leaves two in the same row. These counts explain the case split
in [`Hook21Target.lean`](StanleyConj/Hook21Target.lean). The third shape is the
[Petersen example](#micklers-26-term-petersen-sum).

These counts follow Mickler's $L$ rule in *Macdonald Littlewood–Richardson coefficients
via congruences* (`wall_factorization_2.tex`, 7 December 2026, Lemma 2.3,
pp. 1–2). Proposition 2.5 gives the double Pieri formula.

#### Macdonald nonnegativity for the hook family

**Proved, up to five cited results.** For every $\mu$, $\lambda$ and
$k\ge 0$, the normalized Macdonald pairing with input $\nu=(2,1^k)$
is a polynomial with nonnegative integer coefficients in $\alpha$ and
$\gamma$. Ben Dali and D’Adderio, [*Macdonald characters from a new
formula for Macdonald polynomials*, arXiv:2404.03904v2, (35)–(36)
and Conjecture 3, pp. 18–19](https://arxiv.org/pdf/2404.03904v2#page=19),
divide each integral form by one factor of $1-t$ per box and set
$q=1+\alpha\gamma$, $t=1+\gamma$.

The [family theorem](StanleyConj/Hook21BddTarget.lean#L77) and its
[input exchange](StanleyConj/Hook21BddTarget.lean#L83) cover all outputs.
The [Schur count](StanleyConj/Hook21Schur.lean) separates two cases.
The [comparison by shape](notes/bdd_hook_comparison.md#one-case-split-two-proofs)
places each one alongside its Jack proof.

* At multiplicity zero or one, [vanishing or a single Stanley diagram](StanleyConj/BddSmallMultiplicity.lean)
  gives the result. This uses the same [five cited inputs as Conjecture 8.5](#stanleys-conjecture-85).
* At higher multiplicity the skew shape is a vertical strip in at least
  three columns. This [case](StanleyConj/Hook21BddTarget.lean#L60) uses
  only the standard Lean axioms. The [double Pieri calculation](notes/bdd_hook.md)
  reduces the pairing to a window factor. The [path calculation](notes/bdd_hook_fan.md#lean-proof-map)
  assigns each lattice point to a unique cone, including points on a
  shared face. This avoids the [intersection terms](notes/bdd_hook_comparison.md#what-changes-in-the-full-numerator)
  that can affect higher powers of $\gamma$. For $m+1$ active
  columns every full cone has $m$ labels of each sign. Reversing the
  negative labels cancels the common sign and gives nonnegative powers
  of both parameters in each numerator. The remaining normalized hook
  factors have nonnegative coefficients in $\alpha,\gamma$.

### Stanley's Conjecture 8.5

**Proved, up to five cited results.** For any triple of Schur multiplicity one, the
integral Jack pairing factors into one hook per box of the three diagrams. Exactly
`λ.size` hooks are upper and `λ.size` are lower. The [final theorems](StanleyConj/SmoothHornFinal.lean)
also give a single weight-zero diagram for the Jack and Macdonald pairings.

[Statement (S)](notes/smoothness_horn_resolvent.md#reading-the-lean-proof) says that
the union correspondence is smooth at every such monomial point. The proof reduces
smoothness to the vanishing of the trace pairing on the tangent space.
With two nonempty inputs, a tight Horn inequality rules out relative translation
in at least one coordinate direction. If two tangent vectors had nonzero pairing,
a polynomial vector field would give another such pair at a point whose support
splits into two groups. The [induction](notes/smoothness_horn_resolvent.md#4-smoothness-and-stanleys-product)
shows that both smaller coefficients are one and both smaller pairings vanish.
Since the pairings add, this is a contradiction. An empty input gives a diagonal.

The [smooth-point comparison](StanleyConj/StanleySmoothFinal.lean) gives the
Macdonald diagram. The [Jack limit](StanleyConj/MacStanleyC1.lean#L257) then gives
the hook product and both counts.

The five final declarations use the two cited inputs of [Statement F_K](#statement-f_k)
and three more published statements. Their Lean formulations appear in the linked files.

| Published input | Use in the proof |
| --- | --- |
| [Fulton, v3, Theorems 11–12 and (18)](https://arxiv.org/pdf/math/9908012v3#page=14) | The [Horn criterion](StanleyConj/SmoothHornSupport.lean) gives Schur positivity and the two allowed perturbations. |
| [Belkale, v1, Definition 2.4 and §3.5](https://arxiv.org/pdf/math/0511664v1#page=6) | The [flag sections](StanleyConj/SmoothHornSections.lean) detect transversality and give a space of dimension equal to the coefficient. |
| [Knutson, Tao and Woodward, v2, §6.1](https://arxiv.org/pdf/math/0107011v2#page=26) | [Stretching](StanleyConj/SmoothHornDilation.lean) preserves multiplicity one. |

#### The power-sum presentation over a field of characteristic zero

For the Jack and Macdonald functions we use $\text{SymFun}(F) := F[p_1,p_2,\ldots]$,
with $F=\mathbb Q(\alpha)$ or $F=\mathbb Q(q,t)$. [Axiom Math](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L4810-L4814)
defines $\Lambda_{F}$ as the ring of bounded-degree symmetric series in the variables $x_i$.
For every field $F$ of characteristic zero,
[`SymFun.seriesEquiv F`](StanleyConj/SymFunComparison.lean) is the $F$-algebra isomorphism

$$ \Phi_{F}: F[p_1,p_2,\ldots]\longrightarrow\Lambda_{F},\qquad p_k\longmapsto\sum_{i\geq 0}x_i^k. $$

It preserves the Hall scalar product and sends the Jacobi–Trudi determinant
to the Schur function defined by semistandard tableaux. For a partition $\rho$
with $m_k$ parts of size $k$, put $p_\rho:=\prod_k p_k^{m_k}$ and
$z_\rho:=\prod_k k^{m_k}m_k!$. The inverse is determined by
[`SymFun.coeff_seriesEquiv_symm`](StanleyConj/SymFunComparison.lean).

```math
[p_\rho]\,\Phi_{F}^{-1}(f)=\frac{\langle\Phi_{F}(p_\rho),f\rangle_{\text{Hall}}}{z_\rho}.
```

#### Classical Littlewood–Richardson coefficients

The definition [`lrCoeff μ ν lam`](StanleyConj/Schur.lean) is
[`EnumerativeCombinatorics.lrCoeff lam μ ν`](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/Definitions.lean#L5228).
We put the two inputs first. Over ℚ, [`lrCoeff_eq_hallForm`](StanleyConj/SchurComparison.lean)
recovers the pairing used for the Jack and Macdonald specializations.

```math
c^\lambda_{\mu\nu}=\langle s_\mu s_\nu,s_\lambda\rangle=\#\{\text{LR tableaux of shape }\lambda/\mu\text{ and content }\nu\}.
```

The [tableau count](StanleyConj/SchurLittlewoodRichardson.lean#L39) uses Stanley,
*Enumerative Combinatorics*, Vol. 2 (1999), Theorem A1.3.3, p. 432.
The Hall isometry sending each Schur function to the one indexed by its
conjugate proves [simultaneous conjugation](StanleyConj/SchurLittlewoodRichardson.lean#L55).
For two positive triples, fix a Berenstein–Zelevinsky pattern of the second.
Addition of this pattern [injects](StanleyConj/SchurLittlewoodRichardson.lean#L139)
the patterns of the first into those of the componentwise row sum
(Stanley, Theorem A1.3.11, p. 437). Conjugating gives the
[row-union inequality](StanleyConj/SmoothHornInduction.lean) used in the induction.
These results have no admissions.

#### Six hooks and the Jack limit

Take $T=((1),(2);(2,1))$ as in R. Mickler, *Macdonald Littlewood–Richardson
coefficients via congruences* (`wall_factorization_2.tex`, 7 December 2026,
Definition 2.6, p. 3, and Example 8.1, pp. 50–51). In the hook ratio the inputs have
states U and UL. The output has UU in its bottom row and L above. The diagram
has weight zero because each side of the ratio has one L.

For the integral pairing, reverse the output states. The picture shows the
**factors after this reversal**. Each arrow gives the Jack limit of one
Macdonald hook divided by $1-t$.

![Six factors in French notation. The two inputs give U, U, L and the output gives L, L, U.](docs/six-hooks.svg)

For a box with arm $a$ and leg $\ell$, the upper Macdonald hook is
$1-q^{a+1}t^\ell$ and the lower one is $1-q^a t^{\ell+1}$.
For example, the bottom-left output cell has $a=\ell=1$. Its lower hook
is $1-qt^2$. Multiplication over all six cells gives the integral pairing

$$ G_{T}(q,t) := \langle J_{(1)}\cdot J_{(2)},J_{(2,1)}\rangle_{q,t} = (1-q)^2(1-t)^2(1-q^2)(1-qt^2). $$

Use [Ben Dali and D'Adderio, v2, equations (35)–(36) and Conjecture 3](https://arxiv.org/html/2404.03904v2#S5.SS2)
with $q=1+\alpha\gamma$ and $t=1+\gamma$. Cancelling one factor of $1-t$
per cell gives

$$ \frac{G_{T}(1+\alpha\gamma,1+\gamma)}{\gamma^6} = \alpha^3(2+\alpha\gamma)\bigl(\alpha+2+(1+2\alpha)\gamma+\alpha\gamma^2\bigr). $$

The constant term in $\gamma$ is the Jack pairing $2\alpha^3(\alpha+2)$.
The [coefficient table](notes/bdd_hook_comparison.md#six-hooks-and-four-coefficients)
shows the other three powers of $\gamma$ required for BDD in this example.
[Simultaneous inversion](notes/bdd_hook_comparison.md#what-the-jack-term-determines)
recovers the linear coefficient from the Jack pairing and the three shapes.
The quadratic coefficient needs additional information in general.
[Polynomiality and specialization](#polynomiality-for-all-triples) hold for
all triples. The library leaves general nonnegativity open.

### The canonical Stanley diagram

**Proved, up to the [five cited inputs of 8.5](#stanleys-conjecture-85).**
Let $T=(\mu,\nu;\lambda)$ have Schur coefficient $c^\lambda_{\mu\nu}=1$.
The [honeycomb formula](StanleyConj/HoneycombProduct.lean#L162) defines a
weight-zero Stanley diagram $D_{T}$ from the three partitions alone.
For the integral Jack and Macdonald forms, respectively, it gives

$$ \langle J_\mu J_\nu,J_\lambda\rangle_\alpha=[D_{T}]_\alpha,\qquad \langle J_\mu J_\nu,J_\lambda\rangle_{q,t}=[D_{T}]_{q,t}. $$

To evaluate the brackets, interchange L and U on the output $\lambda$
and multiply one factor per box. Here $a$ counts boxes to the right and
$\ell$ counts boxes above.

| Letter in the product | Jack | Macdonald |
| --- | --- | --- |
| L | $a\alpha+\ell+1$ | $1-q^a t^{\ell+1}$ |
| U | $(a+1)\alpha+\ell$ | $1-q^{a+1}t^\ell$ |

#### How to draw the canonical Stanley diagram

Fix $(a,\ell)$. Number rows from the bottom, starting at zero, and extend
each list of row lengths by zeros. Let $E_{T}(a,\ell)$ have a basis over
$\mathbb Q$ consisting of one vector $e_{\rho,i}$ for each shape $\rho$
and row $0\le i < \lvert\lambda\rvert$ with $\rho_i-\rho_{i+\ell}\le a$.
Keep the three lists separate even when two shapes coincide.
The [boundary cuts](notes/stanley_honeycomb_formula.md)
define a subspace $H_{T}(a,\ell)$ of row relations.

##### Recursion for the row relations

Form $T$ from the triples $\bigl((1),\varnothing;(1)\bigr)$ and
$\bigl(\varnothing,(1);(1)\bigr)$ by componentwise addition of row lengths and
simultaneous transposition. [Such a decomposition exists](StanleyConj/HoneycombCuts.lean#L60)
for every nonempty triple of multiplicity one. Use the same padding at every
node and set omitted coordinates to zero.

**Leaf.** At $(0,0)$ impose the single equation that the bottom coordinates
of the nonempty input and the output sum to zero. For other pairs and
for the empty triple, take $H=E$.

**Sum.** If $T=A+B$, form the intersections in the common row coordinates.

```math
H_{T}(a,\ell)=\sum_{b=0}^{a}\bigl(H_{A}(b,\ell)\cap H_{B}(a-b,\ell)\bigr).
```

**Transpose.** If $T=V^t$, let $M$ be the block diagonal matrix of the three
shapes of $T$, with rows and columns indexed as in their diagrams.
A box of arm at least $a$ and leg at least $\ell$ gives an entry $+1$
on either input and $-1$ on the output. All other entries are zero.

```math
H_{T}(a,\ell)=\lbrace u\in E_{T}(a,\ell):u^{\mathsf T}M v=0\text{ for all }v\in H_{V}(\ell,a)\rbrace.
```

##### Assigning the hook letters

Read the boxes of arm $a$ and leg $\ell$ in $\mu$, then $\nu$, then
$\lambda$, from the bottom up in each shape. A box in row $i$ of $\rho$
contributes L if the image of $e_{\rho,i}$ in $E_{T}/H_{T}$ lies outside
the span of the preceding images, and U otherwise. These images
[span the quotient](StanleyConj/HoneycombBasis.lean#L240), so the number
of lower hooks in this class is

$$ n_L(a,\ell)=\dim_{\mathbb Q}E_{T}(a,\ell)-\dim_{\mathbb Q}H_{T}(a,\ell). $$

Reverse the output letters to obtain $D_{T}$. The [labelled diagram](StanleyConj/HoneycombCuts.lean#L136)
is independent of the cuts and padding. Permuting the product letters
within each arm and leg class gives [all common diagrams](StanleyConj/HoneycombCuts.lean#L158).
The rule requires no further Littlewood–Richardson coefficients.

**[Example](notes/stanley_honeycomb_examples.md#3-two-equal-rows).**
Let $T=((2,1),(2,1);(3,3))$. Each shape has one box of arm 1 and leg 1,
in its bottom row. With $x_0,y_0,z_0$ the three bottom row coordinates,
the [recursion](notes/stanley_honeycomb_examples.md#compute-the-mixed-class-by-hand)
gives the two defining equations of $H_{T}(1,1)$.

$$ x_0+z_0=0,\qquad y_0+z_0=0. $$

Thus the two input vectors form a basis of the quotient and the output
vector is their sum. These three boxes contribute L, L, U to the product,
or $(\alpha+2)^2(2\alpha+1)$ in the Jack case. All three are labelled L
in $D_{T}$.

![The twelve arm and leg pairs above the product letters and the Stanley diagram obtained by reversing the output.](notes/figures/honeycomb/diagram.svg)

$$ \langle J_{(2,1)}^2,J_{(3,3)}\rangle_\alpha=12\alpha^4(\alpha+2)^2(2\alpha+1)(3\alpha+1). $$

**Proof dependencies.** The [independent count formula](notes/stanley_arm_leg_counts.md) uses the
Macdonald pairing to prove necessity without admissions
([`armLegCount_eq_of_macPair_eq_value`](StanleyConj/SmoothArmLeg.lean#L220)).
[`canonical_arm_leg_counts`](StanleyConj/SmoothArmLeg.lean#L268) also gives
existence and sufficiency using the five cited inputs. The uniqueness of the
counts concerns common diagrams. The Jack identity alone is a separate question.

[Five worked examples](notes/stanley_honeycomb_examples.md) ·
[Offline explorer](notes/stanley_honeycomb_explorer.html) ·
[Proof and scope of the Lean formalization](notes/stanley_honeycomb_proof.md)

### Jack Stanley sums

[The specialization at one](StanleyConj/StanleySumJackAtOne.lean)
proves `UnionCorr.StanleySum.jackAtOne_holds` without `sorry`. The
norm-cleared Jack pairing at α = 1 equals the Littlewood–Richardson
coefficient times the three hook products. Supplying this proof of
`JackAtOne` leaves `StanleyDegeneration` as the remaining hypothesis
in the Stanley sum theorems. The two admissions for `unionJack` include
the local arguments in Theorems A.2 and A.6 of the merged union note.

For Mickler's [Conjecture 1.7](https://arxiv.org/abs/2401.01582v3),
[`StanleySumCor.lean`](StanleyConj/StanleySumCor.lean) gives a Stanley-diagram expansion with
integer coefficients for every size-matched triple. For triples containing boxes with arm and
leg lengths `(1, 0)`, `(0, 1)` and `(0, 0)`, the coefficients also satisfy `Σ_D c_D wt(D) = 0`.
Both conclusions assume `StanleyDegeneration` and `JackAtOne` and use the two admissions
for `unionJack`, the product of stratum classes and the translated Jack fixed-point formula.

## Macdonald Laurent and pivot congruences

Lean proves the results in this section without `sorry`.

**Background: Laurentness.** The normalized shifted Macdonald coefficients
`g^λ_{μν}(q,t) = j_λ d^λ_{μν}(q,t)` lie in `R = ℚ[q^±, t^±]`, where `d` is the multiplication
coefficient in the shifted integral basis and `j_λ` is the squared norm of `J_λ`.

**Mickler's pivot congruences** ([Theorem 2](https://arxiv.org/abs/2606.17822v3)).
Write `n(σ) = Σ_{i≥1} (i−1)σ_i` and `N(μ,ν,λ) = n(μ) + n(ν) + n(λ)`.
A pivot moves one box from row `a` of the changed partition `σ` to row `b > a`, producing
`σ'`. The shared hook is `h_σ = 1 − q^{σ_a−σ_b−1} t^{b−a}`. With the other two partitions fixed,
the three congruences in `R` are:

```math
\begin{aligned} t^{-N(\mu,\nu,\lambda)}g^\lambda_{\mu\nu} &\equiv t^{-N(\mu,\nu,\lambda')}g^{\lambda'}_{\mu\nu} &&\pmod{h_\lambda},\\ t^{-N(\mu,\nu,\lambda)}g^\lambda_{\mu\nu} &\equiv t^{-N(\mu',\nu,\lambda)}g^\lambda_{\mu'\nu} &&\pmod{h_\mu},\\ t^{-N(\mu,\nu,\lambda)}g^\lambda_{\mu\nu} &\equiv t^{-N(\mu,\nu',\lambda)}g^\lambda_{\mu\nu'} &&\pmod{h_\nu}. \end{aligned}
```

See [`MacCongruenceMain.lean`](StanleyConj/MacCongruenceMain.lean).

* **Theorem 3:** The shift map preserves the Laurent coefficient lattice in both directions
  ([`MacShiftLaurentMain.lean`](StanleyConj/MacShiftLaurentMain.lean)).

The supporting results are the output and input congruences (Propositions 5 and 7), the skew
Laurent property (Proposition 6), and the dual-Laurent skew-sum lemma (Lemma 8); see
[`MacCongruenceMain.lean`](StanleyConj/MacCongruenceMain.lean) and
[`MacSkewDualityMain.lean`](StanleyConj/MacSkewDualityMain.lean).

### A pivot at the Petersen triple

Keep $\mu=\nu=(2,1)$ and move the last box of the bottom row of $(3,2,1)$
to a new fourth row. The outlined bottom-left box stays in place. Its arm decreases by
one and its leg increases by one, so its old lower hook equals its new upper
hook.

![The amber box moves to the top. At the outlined bottom-left box, arm and leg change from (2,2) to (1,3).](docs/pivot.svg)

Write $G_\lambda$ and $g_\lambda$ for the integral Macdonald and Jack pairings
with these fixed inputs. We abbreviate $(3,2,1)$ to `321` and $(2,2,1,1)$ to
`2211`. The output statistics $n(\lambda)$ are 4 and 7. In [Mickler, *Congruences
of shifted Jack Littlewood–Richardson coefficients*, v3, §3.4, Example 5](https://arxiv.org/html/2606.17822v3#S3.SS4),
cancelling the common input powers of $t$ gives

$$ t^{-4}G_{321}\equiv t^{-7}G_{2211}\pmod{1-q^2t^3}. $$

Lean derives the [ordinary pairing congruence](StanleyConj/UnionMacWalls.lean#L108)
from the shifted theorem in matching degree. For Jack, [Mickler, *Hidden Structure*,
v1, equations (2)–(3)](https://arxiv.org/pdf/2605.10608v1#page=1) gives

$$ g_{321}-g_{2211}=2\alpha^4(1+2\alpha)(3+2\alpha)(\alpha^2+6\alpha-4). $$

At $\alpha=-3/2$ the shared Jack hook vanishes and both values are $1215/4$.
The move changes the Schur coefficient from two to one. The
[diagram for `2211`, equation (106)](https://arxiv.org/pdf/2605.10608v1#page=36)
has U everywhere in the ratio, so the pairing uses six upper input hooks and
six lower output hooks.

## Mickler's 26-term Petersen sum

Lean verifies Mickler's formula for the triple `((2, 1), (2, 1); (3, 2, 1))`, which has Schur
Littlewood–Richardson coefficient 2. The formula is given in
[*The Stanley conjecture revisited*, arXiv:2401.01582v3, Eq. (48)](https://arxiv.org/pdf/2401.01582v3#page=20).
Lean uses the equivalent form in [*Hidden Structure of Jack Littlewood–Richardson Coefficients*,
arXiv:2605.10608v1, Observation 1.9, Eq. (15)](https://arxiv.org/pdf/2605.10608v1#page=4):

```math
\left\langle J_{(2,1)}J_{(2,1)}, J_{(3,2,1)}\right\rangle_\alpha = 7[D_{\varnothing}]_\alpha - 2\sum_{b\in B}[D_{\{b\}}]_\alpha + \sum_{\{b,c\}\in E(\Theta)}[D_{\{b,c\}}]_\alpha.
```

The ten flip labels form the vertex set $B$ of the Petersen graph $\Theta$.
For $F\subseteq B$, apply the flips in $F$ to the
[reference diagram](StanleyConj/S6DirectStanleySum.lean) to obtain $D_{F}$.
Its Jack hook product $[D_{F}]_\alpha$ uses the displayed letters on the
inputs and the opposite letters on the output. The
[fifteen edges](StanleyConj/S6StanleySumsData.lean#L384) select the double flips.

![The Petersen graph and the reference diagram with b₃, c₁ and c₆ outlined](docs/petersen.svg)

Mickler groups three cells into one vertex in [*Hidden Structure*, v1, equations
(12)–(16), pp. 4–5](https://arxiv.org/pdf/2605.10608v1#page=4).
For instance, flipping $\tilde b_3$ changes `b₃` and `c₁` from U to L and `c₆`
from L to U. That term has multiplier $-2$. The edge from $\tilde b_3$ to
$c_2$ flips those same three cells and `c₂`, with multiplier $+1$.
Thus the graph specifies $1+10+15=26$ diagrams. The multipliers sum to
$7-20+15=2$, the Schur coefficient. The Jack sum gives the polynomial
in [Mickler, *The Stanley conjecture revisited*, v3, Example 1.2](https://arxiv.org/pdf/2401.01582v3#page=2).

$$ g_{21,21;321} = 6\alpha^4(2+\alpha)(1+2\alpha)(2+11\alpha+2\alpha^2). $$

| Result at the base triple | Lean declaration | Status |
|---|---|---|
| The 26 terms evaluate to the integral Jack pairing. | [`jackPair_eq_petersenJackValue`](StanleyConj/S6DirectStanleySum.lean) | Proved by double Pieri and an exact polynomial identity. |
| The same sum in Mickler's hook-ratio convention gives the coefficient of `J_λ` in `J_μ J_ν`. | [`micklerWindow_zero`](StanleyConj/S6MicklerWindows.lean) | Proved at zero parameters in both window families, with division by the Jack norm of `λ`. |
| The same 26 diagrams give a Macdonald Stanley sum with Laurent coefficients and the diagram-weight factor. | [`phiPetersen_represents`](StanleyConj/S6DirectStanleySum.lean) | Proved by double Pieri and an exact polynomial identity after `t = s² q`. |

These evaluations use no `sorry` and need no chamber certificate. The 27-term direct sum is a
separate presentation of both pairings at the same triple (`jackPair_eq_directJackValue` and
`c2PaperSum_holds`). Mickler's seven-parameter identity
([*Hidden Structure*, Conjecture 1.7, Eq. (11)](https://arxiv.org/pdf/2605.10608v1#page=4))
remains open in Lean for arbitrary parameters.

### A window with 13 output boxes

Mickler's *Macdonald Littlewood–Richardson coefficients via congruences*
(`wall_factorization_2.tex`, 7 December 2026, Example 2.20 and Figure 1,
pp. 8–9) gives a larger triple with the same Schur coefficient two.

$$ E_3 := \bigl((3,2,2,1),(2,1,1,1);(4,3,3,1,1,1)\bigr). $$

![The twelve white cells of the 13-box example match the staircase cells. The fourteen exterior cells have upper or lower states.](docs/staircase-window.svg)

Read rows from the bottom and columns from the left, starting at one. Delete
row 4 and column 2 of the first input and output. Factoring off the extra
row of the middle strip component and removing a common row of the second
input and output leaves the staircase triple. The letters identify the
twelve cells in the original diagrams that correspond to the core.

The fourteen colored cells give the exterior factor. For example, the
second box in the bottom row of the output has arm and leg both equal
to two. Its state is L, so in the integral pairing it contributes the
upper Macdonald hook $1-q^3t^2$, with Jack limit $3\alpha+2$ after
division by $1-t$.

For the Jack window formula, apply the 26 flip sets to the white cells.
Compute each hook **in the larger partition**. For instance, the upper
hook at `c₄` is $4\alpha+5$ in the output, compared with $3\alpha+2$ in
the staircase. Multiply each core product by the same fourteen exterior
hooks, reversing output states throughout, and sum with the Petersen
multipliers to obtain the predicted integral pairing.

**Exact computation.** In [`S6MicklerWindows.lean`](StanleyConj/S6MicklerWindows.lean)
this is the row family with `(m₁,m₂,m₃,n₁,n₂,r₁,r₂) = (1,0,1,1,0,1,0)`.
The [Sage check](checks/stanley_examples.py) reads the diagrams and states
from Lean. For this tuple and the all-zero tuple the predicted pairing
agrees with both double Pieri and an independent calculation using Jack
orthogonality. The check uses exact polynomial identities in $\alpha$.
Of these two cases, the all-zero case also has a Lean proof here.

Run `lake build StanleyConj.S6MicklerWindows` followed by
`sage -python -B checks/stanley_examples.py` from the repository root.
This also checks the five Schur coefficients, the six-hook specialization,
the pivot and the [rectangular window](#a-two-column-window).

### The extra-row Petersen window family

![An example from the extra-row family in French notation, with the longest rows at the bottom](docs/petersen-extra-row.svg)

The example sets `m₁, m₂, m₃, n₁, n₂, r₁, r₂` to `1`. Amber shows the added rows.
Teal marks the cells with flip labels. The single Petersen vertex `b3~` flips
`b3`, `c1`, and `c6` together.

For arbitrary nonnegative parameters, set `w = n₁ + n₂ + 2` and `d = n₁ + 2`.
In the table, `x^h` means `h` rows of width `x`, listed from bottom to top as drawn.

| Partition | Row blocks, bottom to top |
|---|---|
| `μ` | `w^(r₂+1), d^m₂, (d−1)^(r₁+1), 1^m₁` |
| `ν` | `2, 1^(r₂+r₁+1+m₃)` |
| `λ` | `(w+1)^(r₂+1), d^(m₂+r₁+1), 1^(m₁+m₃+1)` |

See [`windowShape` and `windowMarks`](StanleyConj/S6MicklerWindows.lean) for the shapes and the
locations of the marked cells at arbitrary parameters.

## Jack pairings with rectangular output

**Proved.** Let $\lambda = (r^s)$ have width $r$ and height $s$. The integral pairing
of the product $`J_\mu\,J_\nu`$ with $J_\lambda$ is nonzero exactly when $\nu$ fits inside $\lambda$ and
$\mu$ is the diagram obtained by rotating the remaining cells through 180°.
For these inputs the pairing factors into four hook products.

```math
g_{\mu\nu;\lambda} := \langle J_\mu\,J_\nu, J_\lambda\rangle = c_\mu(\alpha)\,c'_\nu(\alpha)\,h_1^\lambda(\mu)\,h_2^\lambda(\nu)
```

Here $c_\mu$ and $c'_\nu$ are the lower and upper hook products. With rows and
columns numbered from zero, the factor of $h_1^\lambda(\mu)$ at cell $(i,j)$ is
the leg in $\mu$ plus $`\left(r-j\right)\,\alpha`$. The factor of $h_2^\lambda(\nu)$ is $`s-i+j\,\alpha`$.

W. Cai and N. Jing, *Jack vertex operators and realization of Jack functions*,
[arXiv:1108.2007v2](https://arxiv.org/pdf/1108.2007v2#page=13), Theorem 4.7,
pp. 13–14, use a horizontal Pieri expansion. The Lean proof uses vertical
Pieri and induction on columns. See
[`cai_jing_1108_2007v2_thm_4_7_rectangular_pairing`](StanleyConj/CaiJingRectangle.lean).

**Two explicit Stanley diagrams.** P. Alexandersson and R. Mickler,
*New cases of the Strong Stanley Conjecture*,
[arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=4), Theorem 1.6,
equations (5)–(6), p. 4, specify the hooks for this pairing. The
[Lean construction](StanleyConj/AlexanderssonMicklerRectangle.lean) proves that
both assignments have weight zero and give the same integral pairing.

| Diagram | State on $\mu$ | State on $\nu$ | Output cells $(i,j)$ in state L |
|---|---|---|---|
| `rectangularDiagram` | L | U | Those with $(s-1-i,j)\in\mu$ |
| `swappedRectangularDiagram` | U | L | Those with $(s-1-i,j)\in\nu$ |

Every other output cell has state U. The pairing uses the opposite hook at
each output cell. Dividing by the squared norm $j_\lambda$ leaves the stored
output hooks in the denominator. Write $D_\rho$ for their product when
$\rho$ determines the reflection. Lean proves both expressions from
[Corollary 2.8 and equation (21), pp. 14–15](https://arxiv.org/pdf/2309.13870v3#page=14).

```math
g^\lambda_{\mu\nu} = \frac{g_{\mu\nu;\lambda}}{j_\lambda} = \frac{c_\mu(\alpha)\,c'_\nu(\alpha)}{D_\mu} = \frac{c'_\mu(\alpha)\,c_\nu(\alpha)}{D_\nu}
```

## Union with a rectangle

**Proved.** Let $R = (r^s)$ and let $\mu$ be any partition. Put
$\lambda := \mu \cup R$ and $\sigma := \mu \cap R$. Write $\bar\sigma$ for
the rotation of $R\setminus\sigma$ through 180°. Lean proves that the
integral pairing with output $\lambda$ is nonzero exactly when the second
input is $\bar\sigma$.

The [rectangular union proof](StanleyConj/AlexanderssonMicklerUnion.lean)
uses P. Alexandersson and R. Mickler, *New cases of the Strong Stanley
Conjecture*, [arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=22),
Corollary 3.6 and Figure 26, pp. 22–23. Let $K$ be the smallest rectangle
containing the skew shape. Translate $K$ and $\mu\cap K$ to the origin to
obtain $(k^\ell)$ and $\mu_2$. The Jack coefficient satisfies

```math
g^{\lambda}_{\mu\bar\sigma} = F\,g^{(k^\ell)}_{\mu_2\bar\sigma}
```

The factor $F$ uses lower hooks to the left of $K$ and upper hooks below
it, with the hooks of $\mu$ in the numerator and those of $\lambda$ in the
denominator. All other exterior hooks cancel. If $R$ is already contained in
$\mu$, the window is empty and $F=1$.

Following R. Mickler, *The Stanley conjecture revisited*,
[arXiv:2401.01582v3](https://arxiv.org/pdf/2401.01582v3#page=11), Corollary 2.11,
p. 11, we first apply [locality](StanleyConj/JackWindow.lean), proved here by
vertical Pieri induction for common initial rows and columns. We then apply
Cai–Jing inside $K$. [Extending the two diagrams](StanleyConj/JackWindowDiagram.lean)
gives two explicit weight-zero assignments for the same integral pairing,
proving [Alexandersson–Mickler Theorem 1.7, p. 4](https://arxiv.org/pdf/2309.13870v3#page=4).

### A two-column window

Take $\mu=(4,2,2,1,1)$ and $R=(3^4)$. The union $\lambda=(4,3,3,3,1)$
adds the four cells marked +. Rotating them by 180° gives $\nu=(2,1,1)$.
This is [Mickler, *The Stanley conjecture revisited*, v3, Example 1.16,
p. 7](https://arxiv.org/pdf/2401.01582v3#page=7).

![The outlined two-by-three window contains two cells of μ and the four added cells. The dotted cells cancel.](docs/rectangular-union.svg)

The smallest window $K$ has two columns and three rows. Translating its
intersection with $\mu$ to the origin gives $\mu_2=(1,1)$. In the exterior
ratio $F$, take the three L hooks on the left and the two U hooks below
from each diagram. The dotted cells have identical hooks and cancel.
The first fraction comes from the three hooks to the left of the window.
The second comes from the two hooks below it.

```math
F = \frac{2(\alpha+4)(\alpha+3)}{(2\alpha+4)(2\alpha+3)(2\alpha+2)}\,\frac{2\alpha(3\alpha+2)}{(3\alpha+3)(2\alpha+3)}.
```

The resulting identity is for the **coefficient** in the integral Jack basis.

```math
g^{(4,3,3,3,1)}_{(4,2,2,1,1),(2,1,1)} = F\,g^{(2,2,2)}_{(1,1),(2,1,1)}.
```

## Polynomiality for all triples

For arbitrary partitions `μ, ν, λ`, Lean proves that the integral Macdonald pairing
`G(q,t) = ⟨J_μ J_ν, J_λ⟩` belongs to `ℚ[q,t]`. The product `J_μ J_ν` has Laurent
coefficients and `J_λ` belongs to the dual Laurent lattice. Their pairing is therefore
Laurent. Regularity at `(0,0)` rules out negative powers of either variable.
See [`macPair_is_polynomial`](StanleyConj/MacPairPolynomial.lean).

With `q = 1 + αγ`, `t = 1 + γ` and `N = |λ| = |μ| + |ν|`, the normalized pairing is
`G(1 + αγ, 1 + γ) / γ^(2N)`. The Jack limit gives vanishing of every coefficient below
degree `2N` in `γ`. Division thus takes place in `ℚ[α,γ]`, and the constant coefficient
in `γ` is the integral Jack pairing in `ℚ[α]`. All three pairings vanish in mismatched
degree. The joint theorem is
[`bddPair_polynomial_with_jack_specialization`](StanleyConj/BddPairPolynomial.lean).

Lean also proves `G(q,t) ∈ ℤ[q,t]`. The hook factors and their reciprocals have
integer numerators and denominators with denominator constant term one. Removing
the last column and using vertical Pieri in both factors gives the same property
for the pairing. A rational polynomial with such a denominator has integer
coefficients by induction on total degree. Extracting the coefficient of
`γ^(2N)` gives `jackPair_integral` for every triple. Applying the same argument
to ordinary monomial coefficients gives Lapointe–Vinet's Theorem 2. Both Lean
proofs are independent of the tableau formula.
[MacPairIntegral.lean](StanleyConj/MacPairIntegral.lean),
[JackIntegrality.lean](StanleyConj/JackIntegrality.lean).

The integer-coefficient statements also have a classical derivation. Macdonald expands
`J_λ[X/(1-t)]` in Schur functions, and Sahi proves its coefficients lie in `ℤ[q,t]`.
The Hall pairing of this function with `(J_μ J_ν)[X(1-q)]` is exactly `G(q,t)` and
has integer coefficients. Macdonald gives the implication from Kostka integrality
to the ordinary pairing in VI §8, Example 11(b), and passes to the Jack limit in
VI §10, Example 2(d). Substitution and division by `γ^(2N)` also preserve integrality
in the Ben Dali–D'Adderio variables.
[Macdonald, VI §8, Example 11(b)](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=378),
[VI §10, Example 2(d)](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=395),
[Sahi, Theorem 1.2](https://ow3.math.rutgers.edu/~sahi/Reprints/96imrn-interpolation.pdf#page=2).

For the Jack pairing, Macdonald also gave a direct deduction in 1995. The augmented
monomials form a `ℤ`-basis of `ℤ[p₁,p₂,…]`, and the Jack scalar product on power sums
has diagonal entries `z_ρ α^ℓ(ρ)`. Thus integrality of the augmented-monomial coefficients
of each `J_λ` implies `⟨J_μ J_ν, J_λ⟩_α ∈ ℤ[α]` for every triple. Lapointe–Vinet proved
integrality for ordinary monomial coefficients in 1995. Knop–Sahi proved Macdonald's
augmented-monomial conjecture in their 1996 preprint, Theorem 1.1.
[Macdonald, VI (10.26), (10.33)](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=393),
[Lapointe–Vinet, Theorem 2](https://arxiv.org/pdf/q-alg/9509002#page=6),
[Knop–Sahi, Theorem 1.1](https://arxiv.org/pdf/q-alg/9610016#page=2).

The Lean proof of Macdonald's lattice inclusion writes `u_μ m_μ` as a sum over
ordered tuples of distinct variables. Multiplication by a power sum adds one variable,
and subtracting the terms with repeated indices gives an integral recurrence. The
lattice inclusion and the resulting implication in Remark (10.33) have no `sorry`
dependencies. [AugmentedMonomial.lean](StanleyConj/AugmentedMonomial.lean).

Lean proves both parts of [Knop–Sahi, Theorem 5.1](https://arxiv.org/pdf/q-alg/9610016#page=13)
for every composition. The 0-admissible sum gives the nonsymmetric polynomial
`F`. The ordinary sum gives the integral Jack polynomial `J` indexed by the
decreasing rearrangement of the same rows. Both sums use the twisted hooks
of the original diagram. Theorem 5.1 and the resulting augmented-monomial
positivity theorem have no `sorry` dependencies.

* [Lemmas 5.2](StanleyConj/JackTableauRecursion.lean) and
  [5.3](StanleyConj/JackTableauRotation.lean) prove the transposition and
  rotation identities on fillings. These identify the generating function
  with [the recursively defined F](StanleyConj/JackNonsymmetric.lean).
* The proof of [Theorem 4.10](https://arxiv.org/pdf/q-alg/9610016#page=11)
  uses the symmetric line in the orbit space. Lean constructs this space
  using [Knop's interpolation polynomials](https://arxiv.org/abs/q-alg/9603028)
  and the library's [Jack limit](StanleyConj/JackOrbitLimit.lean).
  The [monic limit](StanleyConj/JackOrbitMinimum.lean) gives `F` divided
  by the product of its twisted hooks. The [dimension bound](StanleyConj/JackOrbitBasis.lean)
  follows by specializing determinants of coefficient matrices.
* The [hook comparison](StanleyConj/JackOrbitHooks.lean) for the increasing
  rearrangement and the [squarefree count](StanleyConj/JackOrbitSquarefree.lean)
  give the coefficient `d!` in degree `d` ([Corollary 4.9](StanleyConj/JackOrbitNormalization.lean)).
  In Lean this fixes the scalar for the ordinary tableau sum in `d` variables.
  Stability gives the [symmetric identity](StanleyConj/JackCompositionTableau.lean)
  in any finite alphabet. Restricting the labels in the nonsymmetric sum then
  gives [Theorem 4.10 in coefficient form](StanleyConj/JackTailSpecialization.lean).
* For [Theorem 1.1](StanleyConj/JackIntegrality.lean), relabeling by
  permutations preserving the content gives [orbits](StanleyConj/JackTableau.lean)
  of size `u_μ` and preserves every critical cell. Summing one weight per
  orbit gives the polynomial in `ℕ[α]` after division by `u_μ`. The
  [vertical Pieri criterion](StanleyConj/JackTableauPieri.lean) now also
  gives the recurrence for the normalized tableau sums.

Lapointe–Vinet's Theorem 2 also has a proof from their Rodrigues identity (Theorem 1,
equation (14)). Lean constructs their creation operators over `ℤ[α]` and proves that
evaluating at the Jack parameter commutes with their ordered product. The theorem
`monomial_integral_of_rodrigues` takes equation (14) as an explicit hypothesis for
the given partition. [JackRodrigues.lean](StanleyConj/JackRodrigues.lean).

Coefficientwise nonnegativity of the pairing is the additional claim in Stanley's
Conjecture 8.3. The Ben Dali–D'Adderio conjecture asks for nonnegative integer
coefficients of the normalized Macdonald pairing. For arbitrary inputs Lean proves
polynomiality over `ℚ`. For [the hook family](#macdonald-nonnegativity-for-the-hook-family)
Lean also proves the nonnegative integer coefficients.
[Stanley, Conjecture 8.3](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=35),
[Ben Dali–D'Adderio, Conjecture 3](https://arxiv.org/html/2404.03904v2#S5.SS2).

## Shifted Jack products

Let `J#_μ` denote the integral shifted Jack function. Write `G#` for the
coefficient of `J#_λ` in `J#_μ J#_ν` multiplied by the output norm `j_λ`.
For **every triple**, `G#` is an integer Laurent polynomial in α. If both
inputs are nonempty, the size defect $d:=|\mu|+|\nu|-|\lambda|$ gives

```math
\alpha^{d-2} G^\# \in \mathbb Z[\alpha].
```

This strengthens [Alexandersson–Féray, v1, Proposition 2, p. 4](https://arxiv.org/pdf/1912.05203v1#page=4)
from rational to integer coefficients. Coefficientwise positivity in their
Conjecture 1 remains open. For empty inputs the Laurent assertion still applies.

[The projections](StanleyConj/ShiftedJack.lean) remove the contributions of
smaller diagrams in order of size, following [Mickler, *Congruences*, v3,
§§2.1–2.3](https://arxiv.org/html/2606.17822v3#S2.SS1). Lean verifies the
product expansion and agreement with the ordinary Jack pairing in top degree.

**Proved, up to cited results.** The two [Laurent integrality proofs](StanleyConj/ShiftedJackMain.lean)
have disjoint [published inputs admitted in Lean](StanleyConj/ShiftedJackCited.lean).

* [Interpolation](StanleyConj/ShiftedJackInterpolation.lean) uses
  [Lassalle, §3, Theorem and Proposition 2](https://arxiv.org/pdf/math/0703487v2#page=7)
  and [Naqvi–Sahi–Sergel, Proposition 3.5 and Theorem C](https://arxiv.org/pdf/2104.08598v1#page=9).
  Subtracting the lift of the top component preserves the ordinary monomial lattice.
  The [intersection argument](StanleyConj/ShiftedJackBound.lean) obtains the stronger
  exponent bound assuming Alexandersson–Féray's rational polynomiality.
* [Jack characters](StanleyConj/ShiftedJackCharacters.lean) use
  [Ben Dali, v2, Corollary 3.6](https://arxiv.org/pdf/2402.14668v2#page=14).
  Each nonempty input contributes at least one power of α after clearing its
  denominator. This proves the stronger exponent bound directly.

### The shifted strong Stanley conjecture

**Proved up to seven cited results.** [Alexandersson–Mickler, v3,
Conjecture 4.1, p. 23](https://arxiv.org/pdf/2309.13870v3#page=23)
asks for a hook product when the monic shifted Schur coefficient is one.
The [Lean theorem](StanleyConj/ShiftedStrongStanley.lean) gives one factor
per cell, exactly $|\lambda|$ upper hooks and $|\mu|+|\nu|$ lower hooks.
[Monic multiplication](StanleyConj/ShiftedNormalization.lean) gives the
denominator $H_\mu H_\nu$ in the change of basis. Repeating $H_\mu$ as
printed would give a false test, already for the triple ((2),(1),(2)).

The [barred-tableau argument](StanleyConj/ShiftedMolev.lean) forces the
size defect to be zero or one. In defect zero the ordinary theorem applies.
In defect one the three shapes have a unique common removable box, and
[deleting it](StanleyConj/ShiftedSchurCut.lean) gives an ordinary
multiplicity-one triple. The converse holds as well.

The [Jack deletion identity](StanleyConj/ShiftedJackCut.lean) works at
arbitrary multiplicity with a common corner in defect one. A finite
difference and vertical Pieri give the hook ratios along its row and column.
[Simultaneous prescription](StanleyConj/ShiftedAssignment.lean) puts all
denominator factors into one ordinary diagram. Restore the corner with
two lower input hooks and one upper output hook.

The [proof note](notes/shifted_strong_stanley.md) gives the identity and
the incidence calculation. The [seven admissions](notes/progress/shifted_strong_stanley.md#published-inputs)
are Molev’s double Schur rule, Lassalle’s shift and the five inputs of
ordinary Stanley 8.5. The shift alone now suffices for the degree bound,
the integral-basis expansion and agreement in top degree. The interpolation
proof of Laurent integrality still uses Naqvi–Sahi–Sergel.

## Jack and Macdonald polynomials

All proved, with no `sorry`:

* existence and uniqueness of the Jack family (`macdonald1995_vi_sec_10_jack_exists_unique`) and of
  the Macdonald family (`macdonald1995_vi_eq_4_7_exists_unique`);
* for Macdonald polynomials: the eigen-equation (VI (4.15)), the vertical and horizontal Pieri rules
  (VI (6.24)(iv) and (i)) and the norm formula (VI (6.19));
* for Jack polynomials: the vertical Pieri rule of Knop–Sahi (Theorem 6.3), the norm formula
  (`jackForm_jackJ_self`), and Stanley's Theorem 6.1 (one-row Pieri rule) and Corollary 3.5
  (duality).

The Jack results are obtained as residues at the Jack limit of the Macdonald ones
(`JackLimit*.lean`), and also directly over `ℚ(α)` for Stanley's two.

## Matveev–Wei, and the weight of a Stanley diagram

* The Matveev–Wei rule for triples with Kostka number 1 (`mw_rule_holds`) and their Theorem 1.4 as
  printed (`matveev_wei_2301_06500v1_thm_1_4_as_printed`) are proved.
* If the integral Macdonald pairing is the value of a Stanley diagram `D`, then `D` has weight `0`.
  Lean proves this for every triple. [`weight_eq_zero_of_macPair_eq_value`](StanleyConj/WeightZero.lean#L283)
* The Jack analogue is false by an exact [Sage computation](checks/jack_weight_counterexample.sage),
  not a Lean proof. At `T = ((2), (2); (2, 2))`, the coefficient of `J_(2,2)` in `J_(2)²` is
  `2α²/((2α+1)(α+1))`. Multiplying by the squared norm of `J_(2,2)` gives the integral pairing
  `8α⁴(α+1)(α+2)`. A weight-`−1` diagram gives the former as a hook quotient and the latter as
  a hook product. The same triple also has weight-zero diagrams, so this does not contradict 8.5.

## The geometry: the union correspondence

Let `T = (μ, ν; λ)` with `N = |λ| = |μ| + |ν|`, and let `H_n` be the Hilbert scheme of `n`
points in `ℂ²`. The **union correspondence** `𝔏` is the closure, in
`H_{|μ|} × H_{|ν|} × H_N`, of the triples `(Z₁, Z₂, Z₁ ⊔ Z₂)` where `Z₁` and `Z₂` have disjoint
supports. The triple of monomial ideals `(I_μ, I_ν, I_λ)` is a torus-fixed point `I_T` in this
product.

**What is `TC_T`?** It is the scheme-theoretic tangent cone to `𝔏` at `I_T`, inside the
tangent space `V_T` of the ambient product. In Haiman's chart centered at `I_T`, its ideal is
generated by the lowest-degree homogeneous parts of all polynomials vanishing on `𝔏` in that
chart. If `I_T` is off the correspondence, this ideal contains `1` and the cone is empty.
See [`UnionChart.lean`](StanleyConj/UnionChart.lean).

**Jack tangent-cone formula.** Let `g_T = ⟨J_μ J_ν, J_λ⟩_α` be the integral Jack pairing and
let `[TC_T]_{V_T}` be the torus-equivariant multidegree of the cone in `V_T`. For every
size-matched triple,

```math
g_T = (-1)^N\,[TC_T]_{V_T}\big|_{\epsilon_1=\alpha,\ \epsilon_2=-1}.
```

The identity (`UnionCorr.unionJack`) uses [two admissions](StanleyConj/UnionJackTheorem.lean).
The union note proves the product of stratum classes in Theorem A.2 and translates Nakajima's
fixed-point theorem in Theorem A.6. The identity reduces the geometric case of the `(2, 1^k)`
proof to multidegree positivity.

**Macdonald tangent-cone formula (Claim K).** Let `G_T = ⟨J_μ J_ν, J_λ⟩_{q,t}` be the integral
Macdonald pairing and let `𝒦_{V_T}(TC_T)` be the cone's torus-equivariant `K`-polynomial in
`V_T`. At a fixed point on `𝔏`,

```math
G_{T} = (-1)^N \left(\prod_{s\in\mu} q^{a_\mu(s)}\right) \left(\prod_{s\in\nu} q^{a_\nu(s)}\right) \left(\prod_{s\in\lambda} t^{\ell_\lambda(s)+1}\right) \mathcal{K}_{V_T}(TC_T)\big|_{u=q,\,v=t^{-1}},
```

where `a_σ(s)` and `ℓ_σ(s)` are the arm and leg lengths of the box `s` in `σ`, and `u, v` are
the two torus characters. The companion vanishing statement is `G_T = 0` off the
correspondence. Lean proves without `sorry` that Claim K and this vanishing **together** are
equivalent to the K-theoretic product identity `F_K`
([`TangentSpaceProof.lean`](StanleyConj/TangentSpaceProof.lean)).
[From F_K to Claim K](notes/fk_to_claim_k.md) derives the sign and the
two powers from the fixed classes and the output norm. The
[examples for outputs (2) and (3)](notes/fk_to_claim_k.md#example-with-a-positive-sign)
compute both tangent spaces and the resulting hook products. The proof of
[`UnionCorr.offUnionVanish`](StanleyConj/UnionFKOffUnion.lean) is independent of the
jet comparison. Outside the union, an equation becomes invertible near the point.
The resolved module vanishes there, so the whole derived fibre is zero.

In the [Lean statements](StanleyConj/UnionConjectures.lean), the cone invariants are computed
in the ambient chart coordinate space rather than in `V_T`. The Jack pairing side therefore
includes the multidegree of `V_T` in that space, and the Macdonald pairing side includes its
`K`-polynomial.

| Result | Lean name | Status |
|---|---|---|
| At a smooth, size-matched point of the correspondence, the tangent cone is Lagrangian of dimension `2 * λ.size` | `UnionCorr.StanleySmooth.tangentCone_lagrangian` | Proved |
| At a size-matched point on the correspondence, the local dimension is at least `2 * λ.size` | `UnionCorr.StanleySmooth.unionDimLowerBound` | Proved |

### Statement F_K

**Proved, up to two cited results.** For any Macdonald family and any two
finitely supported fixed-point classes, the normalized map `toSymK` sends
`corrProdK` to multiplication of symmetric functions. At matching sizes the
normalized geometric coefficient is the top-degree coefficient in the shifted
integral Macdonald product. This includes empty inputs and points off the union.

| Result | Lean declaration | Cited inputs |
| --- | --- | --- |
| Tor character equals the normalized geometric restriction | [`UnionCorr.UnionResolutionChart.torEuler_eq_corrRestrK`](StanleyConj/UnionFKJetComparison.lean) | Haiman, Theorem 1 |
| Equality of the two coefficients in top degree | [`UnionCorr.coefK_eq_shiftedLR`](StanleyConj/UnionFKTheorem.lean) | Haiman, Theorems 1 and 2 |
| Claim K at every matching triple | [`UnionCorr.unionMacAll`](StanleyConj/UnionFKTheorem.lean) | Haiman, Theorems 1 and 2 |
| Multiplicativity | [`UnionCorr.union_correspondence_k_product_eq_macdonald_j_product_holds`](StanleyConj/UnionFKTheorem.lean) | Haiman, Theorems 1 and 2 |

For two nonempty inputs the [ordered complex](StanleyConj/UnionFKLocalRestriction.lean)
resolves the local union ring, including at collisions. Finite differences of
jet traces identify its alternating Tor character with the relative cone
restriction. The Hall pairing computes the same character from Macdonald
functions. [Comparing the two values](StanleyConj/UnionFKDerivedRestriction.lean)
gives the coefficient identity. Multiplying by the output norm gives Claim K,
and Proposition C.2 of the union correspondence note gives multiplicativity.
The [proof map](notes/haiman_isospectral_product.md#proof-map-for-statement-f_k)
and [technical reference](notes/haiman_isospectral_details.md) include the unit
and off-union arguments.

Both transitive admissions are results of Haiman.

1. [Haiman, *Hilbert schemes, polygraphs and the Macdonald positivity conjecture*, Theorem 1 and §5.1](https://arxiv.org/pdf/math/0010246v2#page=57)
   gives flatness of the ordered cover. [Lean statement](StanleyConj/UnionProcesiFreeOpen.lean).
2. [Haiman, §3.9, equations (53), (55)–(56) and Theorem 2](https://arxiv.org/pdf/math/0010246v2#page=22)
   gives the Frobenius character of the monomial fibre. [Lean statement](StanleyConj/UnionFKHaimanCited.lean).

### Commutative algebra of the charts

We use [Axiom Math’s Stacks](https://github.com/AxiomMath/Stacks/tree/012108f61d7f92a6ffc35ec3f263b6da5d438125) for the local algebra of the window germ.
All of the applications below have Lean proofs without admissions.

* For [Lemma 4.1](StanleyConj/WGADimLowerBound.lean), the lower bound on
  the local dimension comes from an affine domain over $\mathbb C$.
  Each maximal ideal has height equal to the transcendence degree of the
  domain ([00OS](https://stacks.math.columbia.edu/tag/00OS) and
  [00P0](https://stacks.math.columbia.edu/tag/00P0)). The number of
  generators of the maximal ideal of the local ring gives an upper bound
  by [00KQ](https://stacks.math.columbia.edu/tag/00KQ).
* In a regular local ring, a regular system of parameters is a regular
  sequence. The quotient by its first $c$ elements is a regular local
  domain of dimension $d-c$, where $d$ is the original dimension
  ([00NQ](https://stacks.math.columbia.edu/tag/00NQ) and
  [00NP](https://stacks.math.columbia.edu/tag/00NP)).
  Our [proof](StanleyConj/WGARegularLocal.lean) identifies the ideal of
  each initial segment of the ordered list with the span of the
  corresponding indexed parameters.
* For a flat local map of Noetherian local rings, a sequence regular on the
  closed fibre cuts out a flat quotient ([00MG](https://stacks.math.columbia.edu/tag/00MG)).
  [Lemma 4.2(iii)](StanleyConj/WGAFlatT1.lean) uses this flatness to transfer
  the nonzerodivisor condition.
* At a closed point of a finite type algebra over an algebraically closed
  field, regularity gives a [smooth principal neighbourhood](StanleyConj/WGASmoothAtRegular.lean)
  by [00TS, (1) ⇒ (4)](https://stacks.math.columbia.edu/tag/00TS).

For a finitely presented $R$-algebra $S$ and a maximal ideal $\mathfrak p$
of $R$, the isomorphism $R/\mathfrak p \simeq \kappa(\mathfrak p)$ identifies the
two presentations of the closed fibre used in
[the smoothness criterion](StanleyConj/WGAFlatStacks.lean).

$$ S/\mathfrak p S \simeq \kappa(\mathfrak p) \otimes_R S. $$

At a prime of $S$ over $\mathfrak p$, flatness over $R$ and smoothness
of the fibre at the corresponding point give smoothness over $R$
by [00TF](https://stacks.math.columbia.edu/tag/00TF). A smooth algebra
over a reduced ring is reduced ([033B](https://stacks.math.columbia.edu/tag/033B)),
which gives [Lemma 4.2(ii)](StanleyConj/WGAFlatT2.lean).

### Three-column symmetry

The geometric class `classP 3` is invariant under the `S₆ × ℤ₂`
substitutions on its six weight generators. For `ν = (2, 1^k)` and vertical strips in three
columns, the factor `P_C` of the Jack formula agrees for triples whose weights are related by
those substitutions. Both are proved without `sorry`; neither asserts invariance of the full
Jack coefficient ([`S6WeylInvariance.lean`](StanleyConj/S6WeylInvariance.lean)).

## Geometric symmetries

The **geometric symmetry group (GSG)** is the linear stabilizer of the cone ideal. For a
chosen diagonal subgroup, the **geometric Weyl group (GWG)** is its normalizer modulo its
centralizer in the GSG. [`GenGeometricWeyl.lean`](StanleyConj/GenGeometricWeyl.lean) proves that
when the subgroup separates the coordinate lines, every normalizer element is monomial.
The induced action by inverse conjugation on characters permutes the coordinate characters
by the coordinate-line permutation. For the full separating diagonal subgroup, the GWG is
isomorphic to the group of permutations realized by monomial symmetries. The **Weyl symmetry
group (WSG)** of a frame is then the subgroup preserving its unordered coordinate pairs
([`frameSymmEquiv`](StanleyConj/GenStanleyChambers.lean)). With a compatible action on the
weight lattice, Lean proves invariance of the specialized multidegree
(`specialize_mdeg_invariant`) without any partition-shape assumption.

| Model | Proved in Lean | Not proved in Lean |
|---|---|---|
| Hook family, `C = 2` | The exterior cube of `GL₆` and signed Plücker duality preserve the cone. The exterior-cube kernel consists of scalar cube roots of unity. Both the full diagonal subgroup and the exterior-cube diagonal torus give GWG `S_6 × Z_2`. The frame WSG is the full group, and the character action gives the zeta substitution. See [`S6GeometricWeyl.lean`](StanleyConj/S6GeometricWeyl.lean), [`S6ExteriorTorus.lean`](StanleyConj/S6ExteriorTorus.lean) and [`frameSymmC2`](StanleyConj/S6StanleySums.lean). | Classification of the full linear stabilizer (`PluckerLinearClassification`). |
| Hook family, `C > 2`, `n = C + 1` | [`stripGSGEquivOfCoeff`](StanleyConj/ZetaStripGSG.lean) identifies the full GSG of the matrix cone over ℂ. The group formula appears below. For the matrix cone the GWG relative to the full diagonal subgroup and the WSG of the lattice frame both equal `(S_n × S_n) ⋊ Z_2`. The involution exchanges the two permutation factors. The graph has the same monomial permutations. The class of the pivot product ab is nonzero and has square zero. See [`ZetaStripWeyl.lean`](StanleyConj/ZetaStripWeyl.lean) and [`ZetaStripQuadrics.lean`](StanleyConj/ZetaStripQuadrics.lean). The action preserves the specialized cone factor, and an admissible transformed zeta determines unique gap counts for the partition family. | The identification with the matrix cone for a general triple uses the written germ comparison. The family theorem does not assert that every Weyl transform is admissible. |
| CASE2, `((3, 2, 1), (2, 2); (4, 3, 2, 1))` | The GWG and WSG of the **explicit quadratic model** are the type `D_6` group of order 23,040. Its action on even-subset labels gives the zeta substitution and preserves the specialized cone class. The proposed zeta weights determine the six family parameters. See [`Case2GeometricWeyl.lean`](StanleyConj/Case2GeometricWeyl.lean) and [`frameSymmCase2`](StanleyConj/Case2StanleySums.lean). | Identification of this model with the reduced tangent cone modulo its vertex space, and realization of the proposed weights by the partition family. |

### The hook matrix cone for C ≥ 3

Let n = C + 1 and let P(n,n) denote the quotient of two copies of GLₙ by their
common scalar matrices. Write d for the dimension of the shear parameter space.
The group of complex linear symmetries of the scheme tangent cone of Y at zero is

$$ (\mathbb C^d,+)\rtimes\left((P(n,n)\times(\mathbb C^\times)^2)\rtimes C_2\right),\qquad d=2n^2+\binom{n}{2}^2. $$

[`mem_linSymm_iff_normalForm`](StanleyConj/ZetaStripClassification.lean) tests membership in
this group. After removing changes of bases and simultaneous transposition, the map is

$$ (a,A,B,b)\longmapsto(va+\ell(A), A, vwB+R(A)+bN, wb). $$

The scalars v and w are nonzero, ℓ is any linear functional, N is any constant
matrix and R is the trace gradient of a linear combination of the 2 × 2 minors
of A. The [shear isomorphism](StanleyConj/ZetaStripParameters.lean) gives independent
additive coordinates on these three parameters. [Transposition](StanleyConj/ZetaStripGSG.lean)
interchanges the two basis changes and takes their inverse transposes. The proof
uses the nonzero class of ab and works directly with the scheme ideal.
[`tcYNoLinear` and `vertSet_eq_zero`](StanleyConj/ZetaStripVertex.lean)
show that for n ≥ 3 the matrix cone spans the ambient space and has zero vertex. The
[written proof](notes/strip_gsg.md) also discusses the geometric reduction and
the separate question of generators for the ideal.

### Weyl invariance in K-theory

[`GenGeometricWeyl.lean`](StanleyConj/GenGeometricWeyl.lean) proves that a monomial symmetry
with a compatible weight-lattice automorphism fixes the `K`-polynomial coefficient by
coefficient under reindexing. Consequently the evaluated `K`-polynomial is invariant under
the induced action on character specializations. Neither result uses `sorry`.

[`UnionMacWeyl.lean`](StanleyConj/UnionMacWeyl.lean) identifies `normalizedMacPair` (the integral
Macdonald pairing divided by the signed monomial of Claim K) with `corrRestrK` (the
specialized cone numerator divided by the chart tangent-space numerator). If two size-matched
triples have relative cone `K`-polynomials given by the same model at Weyl-related
specializations, their normalized pairings agree. There is no hook or chamber hypothesis.
The model comparisons and `UnionMacAll` are explicit hypotheses. The library's proof of
`UnionMacAll` uses [Statement F_K](#statement-f_k) with its two cited inputs.

## Jack to Macdonald

These statements do not restrict the shape of the input partitions.

| Result | Lean status |
|---|---|
| Common-grading chamber evaluation and WSG transport | [`GenStanleyChambers.lean`](StanleyConj/GenStanleyChambers.lean) proves that the full frame `K`-polynomial is reindexed under the WSG and gives the same `K`-polynomial in the common grading at every chamber. [`UnionMacWeyl.lean`](StanleyConj/UnionMacWeyl.lean) identifies that evaluation with the normalized Macdonald pairing under Claim K and the comparison with the relative cone. No Stanley expansion is needed. |
| Schur normalization of Stanley sums (Mickler, Proposition 2.13 of `wall_factorization_2.tex`) | [`MacStanleySchur.lean`](StanleyConj/MacStanleySchur.lean) sets `t = s² q` and takes the constant term in `q`. The two weight-shifted Laurent sums of an inversion-symmetric representing sum both equal the Schur LR coefficient. Differentiation at `s = 1` gives the weight-zero clause in the existence conjecture. |
| Window factors | [`WindowMac.lean`](StanleyConj/WindowMac.lean) proves the exterior Euler-factor ratio for the relative cone, including the row-shift character after deletion of empty rows. The common factors are cancelled in the total-degree refinement before evaluation. The remaining denominator must have no trivial two-torus character. The theorem assumes `WindowGermTC` and Claim K. The proof of `WGA.windowGermTCw` uses one admission for [nested pairs in charts](StanleyConj/WGANested.lean). The proof of Claim K uses Statement `F_K`. [`WindowDEval.lean`](StanleyConj/WindowDEval.lean) also gives the multiplicative evaluations of (D), the connected case and Proposition 65.2. |
| Pivot congruences | [`UnionMacWalls.lean`](StanleyConj/UnionMacWalls.lean) derives the ordinary integral-pairing congruences from the shifted congruences by taking top homogeneous parts. It gives the corresponding normalized cone congruences under Claim K. The geometric route instead assumes that the actual cone classes are the restrictions on the pivot projective line. The specialization and determinant correction are proved. The higher cyclotomic transfer assumes the geometric fixed-component congruence. The hook lattice walls KW1–KW4 are separate cone-model identities in `GeoKWallsLattice`, `GeoKWallsPivot` and `GeoKWallsReverse`. |
| Obstruction for a frame-torus expansion | [`MacStanleySums.lean`](StanleyConj/MacStanleySums.lean) proves that any one-hook-per-box expansion has two consecutive possible exponents in each box character, after a monomial shift. Three distinct exponents, or two at distance at least two, rule out that expansion. Exact computations find obstructions in the five stored `C = 2` edge representatives and the 250 CASE2 walk representatives. The exponent computations are not Lean proofs about those initial ideals. |

The Jack dimension criterion `FrameSums.degeneration_nonneg_of_dim_eq` has no partition-shape
hypothesis. It requires a positively graded homogeneous prime ideal, a chamber and equality
of the sum of the two section dimensions with the dimension of the cone. This is a multidegree
result and uses the cited multidegree positivity theorem. The chamber `K`-polynomial includes
intersection data absent from the top-dimensional cycle, so this argument gives no general
Macdonald positivity theorem. The support obstruction concerns the finer frame torus. It does
not rule out Macdonald hook identities at the characters of an individual triple.

## Stanley sums of chambers

For a fixed frame, a chamber is a class of generic weights with the same initial ideal.
The [WSG](#geometric-symmetries) acts on chambers and sends any unsigned multiplicity expansion
to an expansion of the transformed chamber. It sends the set of diagrams of largest multiplicity
to the corresponding set of the transformed chamber. An attracting diagram is a unique maximizer.
A chamber with tied maxima does not have one.

| Result | Status |
|---|---|
| WSG action on chambers and equivariance of maximal diagrams | Proved in [`GenStanleyChambers.lean`](StanleyConj/GenStanleyChambers.lean). Uniqueness of Stanley expansions is proved. Geometric existence for arbitrary triples is a hypothesis in Lean. |
| Chamber-wall congruence | [`GenStanleyChamberWalls.lean`](StanleyConj/GenStanleyChamberWalls.lean) proves that two refinements of a common wall ideal have the same restricted `K`-polynomial. The difference in the full frame grading is divisible by `1 - e^χ` when restriction kills exactly the multiples of `χ`. The WSG transports the congruence by acting on both chambers and the character. The weight-refinement identity is proved in [`GenInitialRefinement.lean`](StanleyConj/GenInitialRefinement.lean). These results do not require a Stanley expansion or Claim K. |
| Jack evaluation in each chamber of a triple | `TripleFrame.evalJack_chamberClass` proves the sign-adjusted evaluation from existence, compatibility with the triple, and `unionJack`. The WSG transport theorem does not require these geometric hypotheses or the physical hook labels. |
| Hook family, `C > 2` | An exact check at `n = 4` computes three sample cycles of degree 287, with 151, 152 and 161 diagrams, each with a unique maximizer. |
| Hook family, `C = 2` | Lean verifies the attracting diagrams of the six stored tables. An exact check matches all six initial-ideal cycles and verifies that their translates give 912 distinct sums. Exhaustion of the chambers is not proved in Lean. |
| [Petersen sum](#micklers-26-term-petersen-sum) and 27-term alternate | In [`S6DirectStanleySum.lean`](StanleyConj/S6DirectStanleySum.lean), the unsigned tables match a no-edge and a one-edge representative, respectively, after explicit permutations. The chamber realization theorems assume initial-ideal certificates. |
| Petersen-to-one-edge wall | [`S6StanleyChamberWall.lean`](StanleyConj/S6StanleyChamberWall.lean) verifies the primitive wall character, the signs of the two perturbations, the common attracting diagram, and the four-box formula for the difference of the 26- and 27-term tables. The application in Lean assumes the wall homogeneity and the two initial-ideal identifications. The exact Sage check verifies those conditions for the Plücker model, the common facet, both cycles, and equality of the restricted `K`-polynomials despite distinct full frame `K`-polynomials. |
| Mickler's seven-parameter window conjecture | [`S6MicklerWindows.lean`](StanleyConj/S6MicklerWindows.lean) states the conjecture with the marked cells and exterior hook factors of both families in the paper. Lean proves the all-zero case in the paper's coefficient convention and reduces the extra-row family to an explicit double Pieri identity. The general identities remain open in Lean. |
| CASE2 | Exact checks match the 250 stored cycles of the explicit quadratic model and reproduce two ties among 30 sampled generic weights. The chamber walk is not exhaustive. |

The exact checks are in [`checks/stanley_chambers.py`](checks/stanley_chambers.py). They include
a recomputation of the 27-term cycle at the direct weight, but do not certify completeness of
a chamber fan. The optional `--kpoly` flag recomputes exponent support by refining the weight
initial ideal to monomials and computing the multigraded numerator. This was rerun for the six
stored `C = 2` representatives and the first stored CASE2 representative. The 250 CASE2 support
counts are from the separate recorded computations, not a new full recomputation. In Lean,
`OneEdgeExpansion` is the remaining geometric hypothesis for chamber realization of the 27-term
sum and its cone-class formula. The corresponding chamber statement for
the Petersen sum assumes an initial-ideal certificate at the no-edge weight. The one-edge
cone-class formula gives a conditional Jack formula in zeta characters for L-shaped hook triples
with `C = 2`, using `jackLink`. Independently, [`checks/mickler_windows.py`](checks/mickler_windows.py)
tests the 26-term window identity over the rational function field in the Jack parameter. It
reads the Lean definitions and checks 21 row-branch and 30 column-branch instances with gaps in
`{0,1}` and output size at most 9 against Sage's integral Jack basis.

## What remains open or unformalized

* The general form of Stanley's Conjecture 8.3, Mickler's general structure conjecture
  (Conjecture 1.7) and the general form of [Ben Dali–D'Adderio's Conjecture 3](https://arxiv.org/abs/2404.03904v2)
  remain open.
* Statement (W) and `StanleyDegeneration` remain explicit hypotheses in the results using them.
* Mickler's maximal-filling theorem (Theorem 1.11, Stanley's Proposition 8.6) is stated but not
  fully formalized. The hook cancellation and the diagram weight are proved
  (`MaxFill.maxFill_cancellation`, `weight_maxFillDiagram`); the assembly with the Pieri rules
  and Jack limit remains.

## What is left as `sorry`

Of the 17 declarations, 14 are external results and three include arguments from our notes.
These three concern [nested pairs in charts](StanleyConj/WGANested.lean), the
[product of stratum classes and the Jack fixed-point formula](StanleyConj/UnionJackTheorem.lean).
The report classifies every admission. None is wholly our own.
CI publishes the generated `sorry-report/SORRIES.md` and
`sorry-report/sorries.json`, with the statements and sources, as the `sorry-report` artifact.
