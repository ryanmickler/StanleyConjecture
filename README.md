# Stanley's conjectures in Lean 4

[![CI](https://github.com/ryanmickler/StanleyConjecture/actions/workflows/ci.yml/badge.svg)](https://github.com/ryanmickler/StanleyConjecture/actions/workflows/ci.yml)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](LICENSE)

[Results catalog](RESULTS.md) · [Proof highlights](HIGHLIGHTS.md)

## Main results

### Conjecture 8.5 at Schur multiplicity one

We prove [Stanley’s Conjecture 8.5](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=36)
in both its Jack and Macdonald forms. For every triple $T=(\mu,\nu;\lambda)$
with Schur coefficient $c_{T}=c^\lambda_{\mu\nu}=1$, our
[honeycomb rule](HIGHLIGHTS.md#how-to-draw-the-canonical-stanley-diagram)
selects a canonical Stanley diagram $D_{T}$ from the three partitions.
Its hook products are the integral Macdonald and Jack pairings.

$$ G_{T}=[D_{T}]=\langle J_\mu J_\nu,J_\lambda\rangle_{q,t},\qquad g_{\mu\nu;\lambda}=[D_{T}]_\alpha=\langle J_\mu J_\nu,J_\lambda\rangle_\alpha. $$

The product uses one hook per box of the three shapes, with equally many
upper and lower hooks. The Lean proof uses [five cited inputs](HIGHLIGHTS.md#stanleys-conjecture-85)
left as `sorry`.

[Jack theorem](StanleyConj/SmoothHornFinal.lean#L45) ·
[Common diagram theorem](StanleyConj/SmoothHornFinal.lean#L51) ·
[Canonical diagram theorem](StanleyConj/HoneycombProduct.lean#L162) ·
[Worked examples](notes/stanley_honeycomb_examples.md)

We also prove [Alexandersson–Mickler’s shifted analogue of Conjecture 8.5](https://arxiv.org/pdf/2309.13870v3#page=23)
(Conjecture 4.1). At [monic shifted Schur multiplicity one](notes/shifted_strong_stanley.md),
the [Lean proof](StanleyConj/ShiftedStrongStanley.lean) uses
[seven cited inputs](notes/progress/shifted_strong_stanley.md#published-inputs)
and gives exactly $|\lambda|$ upper hooks and $|\mu|+|\nu|$ lower hooks.

### Conjecture 8.3 for $\nu=(2,1^k)$

We prove [Stanley’s Conjecture 8.3](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=35)
for every $k\ge 0$ and all partitions $\mu$ and $\lambda$. The integral Jack
pairing has nonnegative integer coefficients.

$$ g_{\mu,(2,1^k);\lambda}=\langle J_\mu J_{(2,1^k)},J_\lambda\rangle_\alpha\in\mathbb N[\alpha]. $$

The [proof in Lean](StanleyConj/Hook21Combined.lean) **uses no admissions**.
For a vertical strip occupying at least three columns, take the constant
term of the normalized Macdonald expansion. Jack double Pieri handles
the other shapes. The [independent geometric proof](HIGHLIGHTS.md#conjecture-83-for-ν--2-1k)
uses five admissions.

For the same family we also prove [Ben Dali and D’Adderio’s Conjecture 3](https://arxiv.org/pdf/2404.03904v2#page=19).
Divide each integral Macdonald form by $1-t$ per box, then set
$q=1+\alpha\gamma$ and $t=1+\gamma$. The resulting pairing has
nonnegative integer coefficients in both variables. Its constant term
in $\gamma$ is exactly the Jack pairing above. [Compare the two proofs
and work through six hooks](notes/bdd_hook_comparison.md).

The [Macdonald theorem](StanleyConj/Hook21BddTarget.lean#L77) uses the
[five cited inputs of the multiplicity-one proof](HIGHLIGHTS.md#stanleys-conjecture-85)
for the cases of Schur multiplicity at most one. The
[proof for higher multiplicities](notes/bdd_hook_fan.md#lean-proof-map)
has no `sorry` dependencies.

[Jack theorem](StanleyConj/Hook21Combined.lean) ·
[Macdonald proof](HIGHLIGHTS.md#macdonald-nonnegativity-for-the-hook-family) ·
[Proof by skew shape](HIGHLIGHTS.md#five-skew-shapes) ·
[Mickler’s 26-term Petersen sum](HIGHLIGHTS.md#micklers-26-term-petersen-sum)

## The geometric approach

Our geometric approach began with a symmetry that Mickler found while
computing Jack Littlewood–Richardson coefficients. Windowing relates
different triples by factoring out hooks outside a smaller diagram.
In the family based on
$T_\star:=((2,1),(2,1);(3,2,1))$, the ten free hooks correspond to the
ten vertices of the [Petersen graph](HIGHLIGHTS.md#micklers-26-term-petersen-sum).
The graph has symmetry group $S_5$. Yet Mickler
([*Hidden Structure*, §5.4, Lemma 5.12](https://arxiv.org/pdf/2605.10608v1#page=33))
proved that the degree-ten polynomial in the window is invariant under
the larger group $S_6\times\mathbb Z_2$.

Where did the extra symmetries come from? We looked for a variety whose
equivariant class gives the polynomial and whose symmetries induce the
substitutions Mickler found.

### One tangent cone for each triple

The construction works for every triple $T=(\mu,\nu;\lambda)$ with
$N=|\mu|+|\nu|=|\lambda|$. Write $H_n$ for the Hilbert scheme of $n$
points in $\mathbb C^2$. Two subschemes with disjoint supports determine
a third by taking their union. The closure of the graph of this map
includes limits in which the points collide. We call this closure the
[union correspondence](HIGHLIGHTS.md#the-geometry-the-union-correspondence).

$$ \mathfrak L\subset H_{|\mu|}\times H_{|\nu|}\times H_N. $$

Each partition specifies a monomial ideal. Together the three ideals give
a fixed point $I_{T}$ of the torus scaling the two coordinates of the plane.
Let $V_{T}$ be the tangent space of the ambient product at $I_{T}$. Our
central object is the **tangent cone** $`\mathrm{TC}_{T}`$ of $\mathfrak L$
at $I_{T}$, defined by the lowest-degree terms of all local equations
of $\mathfrak L$. If the point lies off the correspondence, the cone is
empty and both pairings vanish.

Why take unions? Under the [fixed-point correspondence](HIGHLIGHTS.md#statement-f_k),
convolution along $\mathfrak L$ becomes multiplication of symmetric
functions. We can therefore compute the pairing of a product with a
third integral form from the cone at the corresponding triple.

The [Macdonald pairing](StanleyConj/UnionFKTheorem.lean#L57) is given by the
cone’s equivariant $K$-polynomial in $V_{T}$. Write $\rho'$ for the transpose of
$\rho$ and set $n(\rho):=\sum_{i\ge 1}(i-1)\rho_i$.

$$ G_{T}(q,t)=(-1)^N q^{n(\mu')+n(\nu')}t^{n(\lambda)+N}\mathcal K_{V_{T}}(\mathrm{TC}_{T})(q,t^{-1}). $$

In the Jack limit, the equivariant multidegree of the same cone at weights
$\alpha$ and $-1$ gives the [Jack pairing](StanleyConj/TangentSpaceProof.lean#L546)
$g_{T}:=g_{\mu\nu;\lambda}$ with the same sign.

$$ g_{T}(\alpha)=(-1)^N [\mathrm{TC}_{T}]_{V_{T}}(\alpha,-1). $$

The [normalization calculation](notes/fk_to_claim_k.md) explains the sign
and the powers of $q$ and $t$. The Macdonald comparison
uses two cited results. The independent [Jack comparison](StanleyConj/UnionJackTheorem.lean)
uses two admissions that include arguments from our notes.

### Where the extra symmetries come from

Return to the family of $T_\star$. When $\nu=(2,1^k)$ and $\lambda/\mu$
is a vertical strip in exactly three columns, the
[window reduction](StanleyConj/ZetaTarget.lean#L122) separates the exterior
hook product $F^{J}_{T}$ and the observer hook product $O^{J}$ from a
polynomial in the window weights $\zeta$.

$$ g_{T}=F^{J}_{T}\cdot O^{J}\cdot P_2(\zeta). $$

In our [hook convention](StanleyConj/ZetaLink.lean#L153), $P_2(\zeta)$
is minus the multidegree of the affine cone over the Grassmannian
$\mathrm{Gr}(3,6)$. The cone has dimension ten in a space of dimension
twenty. Its codimension explains the degree of the polynomial.

The 20 Plücker coordinates are indexed by the three-element subsets of
a six-element set. Permuting the six labels gives $S_6$. Duality exchanges
each subset with its complement, giving the extra $\mathbb Z_2$.
The action of this [geometric Weyl group](StanleyConj/S6GeometricWeyl.lean#L354)
on the weights recovers Mickler’s substitutions. It
[fixes the window polynomial](StanleyConj/S6WeylInvariance.lean#L181).
The exterior and observer factors can change.

### From the cone to Stanley’s conjectures

- **Conjecture 8.5.** At Schur multiplicity one we
  [prove smoothness](StanleyConj/SmoothHornFinal.lean#L29) of the union
  correspondence at $I_{T}$. The cone is then a linear space. Its normal
  weights select one hook per box, giving the same diagram for the
  Macdonald pairing and its Jack limit.
- **Conjecture 8.3.** For $\nu=(2,1^k)$ at higher multiplicity, the window
  reduction gives a matrix cone. In a
  [monomial degeneration](StanleyConj/GeoTheorem1.lean#L172), each
  top-dimensional component contributes a product of hooks with positive
  multiplicity. This gives nonnegative coefficients in the Jack pairing.
  The [Macdonald proof](notes/bdd_hook_comparison.md#how-the-macdonald-proof-controls-the-higher-coefficients)
  controls every power of $\gamma$ by counting lattice points in disjoint
  parts of a cone subdivision.

## Research program

Since 2021, Ryan Mickler’s work on Stanley’s conjectures has developed
from the spectral theory of Jack functions and explicit hook products to
questions about windowing, symmetry, and congruences. The papers below
appear in order of first arXiv posting.

* Ryan Mickler and Alexander Moll (2022).
  [Spectral Theory of the Nazarov–Sklyanin Lax Operator](https://arxiv.org/abs/2211.01586).
  Develops the Jack spectral theory used in the later work on Littlewood–Richardson coefficients.
  Published in *SIGMA* in 2023.
* Ryan Mickler (2023).
  [Jack Littlewood–Richardson Coefficients and the Nazarov–Sklyanin Lax Operator](https://arxiv.org/abs/2306.11115).
  Uses Lax eigenfunctions to derive identities constraining Jack Littlewood–Richardson coefficients.
* Per Alexandersson and Ryan Mickler (2023).
  [New cases of the Strong Stanley Conjecture](https://arxiv.org/abs/2309.13870).
  Proves the hook-product formula in the rectangular-union case and proposes a shifted Jack analogue.
* Ryan Mickler (2024).
  [The Stanley Conjecture Revisited](https://arxiv.org/abs/2401.01582v3).
  Builds on the rectangular-union result to propose the Jack windowing and factorization conjectures,
  and formulates the general structure conjecture.
* Ryan Mickler (2026).
  [Hidden Structure of Jack Littlewood–Richardson Coefficients](https://arxiv.org/abs/2605.10608).
  Finds hidden symmetry in the `(21, 21; 321)` example and conjectures congruences between
  coefficients indexed by adjacent triples.
* Ryan Mickler (2026).
  [Congruences of shifted Jack Littlewood–Richardson coefficients](https://arxiv.org/abs/2606.17822v3).
  Proves the Jack pivot congruences and a shifted Macdonald analogue, and interprets both geometrically
  on Hilbert schemes of points.
* Ryan Mickler (2026).
  [On the Nazarov–Sklyanin Lax operator for Macdonald functions](https://arxiv.org/abs/2610.12326).
  Extends the Lax-operator approach and the Jack box-sum identity to Macdonald coefficients.

## The statements

The ordinary conjectures are stated in [`StanleyConj/Conjectures.lean`](StanleyConj/Conjectures.lean)
and the shifted conjecture in [`StanleyConj/ShiftedStrongStanley.lean`](StanleyConj/ShiftedStrongStanley.lean). Each
is a `def … : Prop`, quantified over families satisfying the Jack or Macdonald characterization.
The library proves that each family exists and is unique, so this quantification describes the
usual polynomials without assuming their existence.

| Lean name | Statement | Source |
|---|---|---|
| `stanley1989_conj_8_3_nonnegativity` | `⟨J_μ J_ν, J_λ⟩_α` is a polynomial in `α` with nonnegative integer coefficients | Stanley (1989), Conjecture 8.3 |
| `stanley1989_conj_8_5_c1_hook_product` | if the Schur coefficient `c^λ_{μν}` is `1`, then `⟨J_μ J_ν, J_λ⟩_α` factors as a product of one hook per cell, with equally many upper and lower hooks | Stanley (1989), Conjecture 8.5 |
| `mickler_2401_01582v3_conj_1_5_c1_diagram_exists` | the same, phrased with Stanley diagrams of weight `0`; proved equivalent to the previous one | Mickler, arXiv:2401.01582 v3, Conjecture 1.5 |
| `stanley_conj_8_5_macdonald_c1_common_diagram_exists` | if `c^λ_{μν} = 1`, a single weight-zero Stanley diagram evaluates to the integral pairing in both the Jack and Macdonald cases | Macdonald version of 8.5, `wall_factorization_2.tex`, Conjectures 2.7 and 2.8 |
| `ShiftedJack.alexandersson_mickler_2309_13870v3_conj_4_1_shifted_strong_stanley` | At monic shifted Schur multiplicity one the shifted pairing has one hook per cell and exactly as many upper hooks as output cells. | Alexandersson–Mickler, arXiv:2309.13870v3, Conjecture 4.1 |
| `bendali_daddario_2404_03904v2_conj_3_nonnegativity` | the normalized Macdonald pairings `⟨𝔍_λ 𝔍_μ, 𝔍_ν⟩_{q,t}` are polynomials in `α = (1-q)/(1-t)` and `γ = t-1` with nonnegative integer coefficients | Ben Dali–D'Adderio, arXiv:2404.03904 v2, Conjecture 3 |
| `mickler_2401_01582v3_conj_1_7_general_structure_jack` | the general structure conjecture, Jack case | Mickler, arXiv:2401.01582 v3, Conjecture 1.7 |

For arbitrary triples, Lean proves without `sorry` that the
[Jack pairing](StanleyConj/JackIntegrality.lean#L132) lies in $\mathbb Z[\alpha]$
and the [normalized Macdonald pairing](StanleyConj/BddPairPolynomial.lean#L201)
lies in $\mathbb Q[\alpha,\gamma]$, where $\alpha=(1-q)/(1-t)$ and $\gamma=t-1$.
Nonnegativity for arbitrary triples remains open.

Ben Dali–D'Adderio normalize the integral Macdonald form `J_λ` by setting
`𝔍_λ = J_λ / (1-t)^{|λ|}`. The Macdonald tangent-cone formula uses `J_λ`.
[Union correspondence](HIGHLIGHTS.md#the-geometry-the-union-correspondence)

For the canonical choice $D_{T}$, import [`StanleyConj.HoneycombCuts`](StanleyConj/HoneycombCuts.lean).
The theorem [`honeycomb_formula`](StanleyConj/HoneycombProduct.lean#L162) proves that
`stanleyDiagram T h` realizes both pairings when `h` witnesses Schur multiplicity one.
[Proof of smoothness](notes/smoothness_horn_resolvent.md#reading-the-lean-proof) ·
[Diagram formula](notes/stanley_honeycomb_formula.md) · [Proof](notes/stanley_honeycomb_proof.md) ·
[Interactive examples](notes/stanley_honeycomb_explorer.html)

For the definitions behind these statements, start with [`SymFun.lean`](StanleyConj/SymFun.lean),
where the power sums are the generators of the symmetric-function ring, then see
[`Jack.lean`](StanleyConj/Jack.lean), [`Macdonald.lean`](StanleyConj/Macdonald.lean), and
[`StanleyDiagram.lean`](StanleyConj/StanleyDiagram.lean). The Sage scripts in [`checks/`](checks)
check the conventions against exact computations independently of Lean.

## What `sorry` means here

A `sorry` stands in for a missing proof. Results that use the theorem inherit that dependency.
The theorem's docstring identifies the source of the admitted statement.

* A **cited** result gives the published source of the statement.
* A **published result with our part** identifies the published input and the library's translation
  or deduction.
* An **admitted result of our own** cites Ryan's decision to admit it and the proof or notes when
  available.

An open claim can be defined as a `Prop` and used as an explicit hypothesis. A theorem using it
establishes its conclusion under that hypothesis.

[`scripts/sorry_report.py`](scripts/sorry_report.py) generates the list of all declarations with
`sorry` from the compiler's warnings. CI publishes the report, which includes the sources and
Lean statements, as `sorry-report/SORRIES.md` and `sorry-report/sorries.json`.
[`scripts/audit.sh`](scripts/audit.sh) prints the number of `sorry` per file, fails if the library
declares an `axiom`, and lists the uses of `native_decide`. [`tools/SorryDeps.lean`](tools/SorryDeps.lean)
adds `#sorry_deps c`, which lists the declarations that a given constant depends on that contain
a literal `sorry`, since `#print axioms` alone only shows that `sorryAx` is reachable.

## Building

Install Lean 4 with `elan` and `lake`. We use Lean `v4.34.0-rc2` and the [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/16edf57de7933555826307a3d81b4391a3657a09)
pinned by [Axiom Math’s Stacks](https://github.com/AxiomMath/Stacks/tree/012108f61d7f92a6ffc35ec3f263b6da5d438125).
We import individual Stacks modules for the [commutative algebra of the charts](HIGHLIGHTS.md#commutative-algebra-of-the-charts).
These imports include the full `StacksCore` library. The first build compiles it locally.
We use [Axiom Math’s EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics/tree/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa)
for [classical Schur coefficients and LR tableaux](HIGHLIGHTS.md#classical-littlewoodrichardson-coefficients).
Our [power-sum presentation](HIGHLIGHTS.md#the-power-sum-presentation-over-a-field-of-characteristic-zero)
is isomorphic to Axiom Math’s ring of symmetric series over both parameter fields.
Lake builds the imported modules with the same Lean and Mathlib versions.

[Lean installation](https://leanprover-community.github.io/get_started.html) ·
[Toolchain pin](lean-toolchain) · [Mathlib pin](lakefile.toml) ·
[Dependency revisions](lake-manifest.json)

```bash
lake exe cache get
lake build
```

If the Mathlib cache is not available for the pinned revision, `lake build` compiles Mathlib from
source, which takes a long time.

After building, you can compare the main results' proof dependencies with the checked-in
expectations:

```bash
lake env lean scripts/Highlights.lean | diff -u scripts/highlights.expected -
```

## Layout

* [`StanleyConj/`](StanleyConj) contains the Lean modules, and
  [`StanleyConj.lean`](StanleyConj.lean) is the umbrella import.
* [`tools/`](tools) has the dependency-graph generator `DepGraph.lean`, the `#sorry_deps` command,
  and `check_layers.sh`, which checks the import boundary between general modules and the modules
  specific to the family `ν = (2, 1^k)` or to CASE2.
* [`blueprint/`](blueprint) is a [leanblueprint](https://github.com/PatrickMassot/leanblueprint)
  source whose content is generated from the library by `tools/DepGraph.lean`.
* [`checks/`](checks) has Sage and Python scripts for exact calculations. Some read data or
  definitions from the Lean source. These scripts run separately from the Lean build.
* [`scripts/`](scripts) has the source audit, the proof dependency snapshot, and the `sorry` report
  generator.

CI runs the source audit and import-layer check, builds and kernel-checks the library, and
compares the proof-dependency snapshot. Pull requests to `main` require **CI passed**. The API
documentation workflow runs separately on pushes to `main` and on manual dispatch.
[Contributor guide](AGENTS.md) · [CI workflow](.github/workflows/ci.yml) ·
[API documentation workflow](.github/workflows/docs.yml)

## References

* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77 (1989).
* Ben Dali and D'Adderio, [arXiv:2404.03904 v2](https://arxiv.org/abs/2404.03904v2).
* R. Mickler, *Unpublished notes*, 2026. Comments in the library cite these notes as
  `[Mickler, Unpublished notes 2026]`.

Results of other published papers that are used as hypotheses of the library are cited at the
place where they are stated.

## Acknowledgments

Ryan Mickler thanks Alex Moll for introducing him to Stanley's conjectures and Per Alexandersson
for helpful collaboration and conversations over the years.

## AI Use Statement

The ideas behind this project go back to 2021. The project has made increasing use of AI since
late 2025, and most of the progress since August 2026 has come through guided use of AI.
Anthropic's Claude Opus (4.6 through 5.5) and OpenAI's GPT models (GPT-5 through GPT-6.3) have been
used for mathematical discussion, writing, and automated formalization in Lean.

## Citing

See [`CITATION.cff`](CITATION.cff).

## License

Apache 2.0, see [`LICENSE`](LICENSE).
