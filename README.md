# Stanley's conjectures in Lean 4

[![CI](https://github.com/ryanmickler/StanleyConjecture/actions/workflows/ci.yml/badge.svg)](https://github.com/ryanmickler/StanleyConjecture/actions/workflows/ci.yml)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](LICENSE)

This Lean 4 project studies Stanley's Conjectures 8.3 and 8.5 on Jack Littlewood–Richardson
coefficients, Ben Dali and D'Adderio's Macdonald analogue of the positivity conjecture, and the
Macdonald hook-product version of 8.5. The library develops the symmetric functions, Pieri rules,
and Hilbert-scheme geometry used in the proofs. [Stanley (1989)](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf) ·
[Ben Dali and D'Adderio, v2, Conjecture 3](https://arxiv.org/html/2404.03904v2#S5.SS2) ·
[Mathlib](https://github.com/leanprover-community/mathlib4)

**[Browse the results catalog](RESULTS.md).** Find the headline results by topic, with their
scope, proof status, citations, and links to the exact Lean declarations.

## Status

* **Stanley's Conjecture 8.3 (Jack).** For `ν = (2, 1^k)`, Lean proves that the integral
  Jack pairing is a polynomial in `α` with nonnegative integer coefficients, up to nine
  cited inputs left as `sorry`. For general triples, Lean proves polynomiality over `ℤ`
  without `sorry`. Nonnegativity for general triples remains open.
  [Hook-family proof](StanleyConj/Hook21Target.lean) · [Cited inputs](HIGHLIGHTS.md#conjecture-83-for-ν--2-1k) ·
  [General polynomiality](StanleyConj/JackIntegrality.lean#L132)
* **Ben Dali–D'Adderio's Conjecture 3 (Macdonald analogue of 8.3).** Lean proves polynomiality
  of the normalized Macdonald pairing in `α = (1 − q)/(1 − t)` and `γ = t − 1` over `ℚ`,
  without `sorry`. The remaining Lean goal is the conjecture's nonnegative integer coefficient statement.
  [Conjecture](https://arxiv.org/html/2404.03904v2#S5.SS2) · [Lean polynomiality proof](StanleyConj/BddPairPolynomial.lean#L201)
* **Stanley's Conjecture 8.5 (Jack).** At every triple of Schur Littlewood–Richardson
  multiplicity one, the integral Jack pairing is a product of one hook per box across all three
  diagrams, with equally many upper and lower hooks. Lean proves this up to eight cited inputs
  left as `sorry`.
  [Lean proof](StanleyConj/SmoothHornFinal.lean#L45) · [Cited inputs](HIGHLIGHTS.md#stanleys-conjecture-85) ·
  [Guide to the smoothness proof](notes/smoothness_horn_resolvent.md#reading-the-lean-proof)
* **Macdonald version of Conjecture 8.5.** At every such triple, one weight-zero Stanley
  diagram gives both the Jack and Macdonald integral pairings. Lean proves this up to the
  same eight cited inputs.
  [Lean proof](StanleyConj/SmoothHornFinal.lean#L51) · [Cited inputs](HIGHLIGHTS.md#stanleys-conjecture-85)
  [Five worked examples](notes/stanley_honeycomb_examples.md) ·
  [Offline explorer](notes/stanley_honeycomb_explorer.html) · [Proof of the rule](notes/stanley_honeycomb_proof.md)

## One diagram for both versions of 8.5

For the inputs $(1)$ and $(2)$ and output $(2,1)$, the Schur coefficient is one.
Each box gives one factor of the integral pairing. Read the Macdonald factors at the
tops of the boxes, then the Jack factors at the bottoms.

![Three upper and three lower hooks for the two inputs and their output in French notation](docs/six-hooks.svg)

Multiplying gives $(1-q)^2(1-t)^2(1-q^2)(1-qt^2)$ for Macdonald and
$2\alpha^3(\alpha+2)$ for Jack. The [worked example](HIGHLIGHTS.md#six-hooks-and-the-jack-limit)
shows how the Ben Dali–D'Adderio normalization turns the first product into the second at $\gamma=0$.

## Mickler's 26-term Petersen sum

With both inputs $(2,1)$ and output $(3,2,1)$, the Schur coefficient is two.
[Mickler's formula](HIGHLIGHTS.md#micklers-26-term-petersen-sum) uses one reference
diagram, ten single flips and fifteen double flips. Lean verifies the sum without `sorry`.

![The Petersen graph beside the reference diagram. The outlined cells b₃, c₁ and c₆ flip together.](docs/petersen.svg)

Let $B$ be the vertex set of the graph $\Theta$. Each vertex specifies which
cells to flip. For $F\subseteq B$, write $D_{F}$ for the diagram after those
flips and $[D_{F}]_\alpha$ for its Jack hook product. Use the displayed states
on the inputs and the opposite states on the output.

$$ \left\langle J_{(2,1)}J_{(2,1)}, J_{(3,2,1)}\right\rangle_\alpha = 7[D_{\varnothing}]_\alpha - 2\sum_{b\in B}[D_{\{b\}}]_\alpha + \sum_{\{b,c\}\in E(\Theta)}[D_{\{b,c\}}]_\alpha. $$

The single flips have negative multipliers, yet the sum has nonnegative coefficients.
Mickler gives its value in [*The Stanley conjecture revisited*, v3, Example 1.2](https://arxiv.org/pdf/2401.01582v3#page=2).

$$ \left\langle J_{(2,1)}^2,J_{(3,2,1)}\right\rangle_\alpha = 6\alpha^4(2+\alpha)(1+2\alpha)(2+11\alpha+2\alpha^2). $$

## Research program

This formalization builds on Ryan Mickler's research on Stanley's conjectures since 2021. The work
developed from the spectral theory of Jack functions and explicit hook-product formulas to conjectures
about windowing, symmetry, and congruences. The library also develops a geometric approach to
nonnegativity.

The papers below trace the development of the program, in order of first arXiv posting:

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

The headline statements are in [`StanleyConj/Conjectures.lean`](StanleyConj/Conjectures.lean). Each
is a `def … : Prop`, quantified over families satisfying the Jack or Macdonald characterization.
The library proves that each family exists and is unique, so this quantification describes the
usual polynomials without assuming their existence.

| Lean name | Statement | Source |
|---|---|---|
| `stanley1989_conj_8_3_nonnegativity` | `⟨J_μ J_ν, J_λ⟩_α` is a polynomial in `α` with nonnegative integer coefficients | Stanley (1989), Conjecture 8.3 |
| `stanley1989_conj_8_5_c1_hook_product` | if the Schur coefficient `c^λ_{μν}` is `1`, then `⟨J_μ J_ν, J_λ⟩_α` factors as a product of one hook per cell, with equally many upper and lower hooks | Stanley (1989), Conjecture 8.5 |
| `mickler_2401_01582v3_conj_1_5_c1_diagram_exists` | the same, phrased with Stanley diagrams of weight `0`; proved equivalent to the previous one | Mickler, arXiv:2401.01582 v3, Conjecture 1.5 |
| `stanley_conj_8_5_macdonald_c1_common_diagram_exists` | if `c^λ_{μν} = 1`, a single weight-zero Stanley diagram evaluates to the integral pairing in both the Jack and Macdonald cases | Macdonald version of 8.5, `wall_factorization_2.tex`, Conjectures 2.7 and 2.8 |
| `bendali_daddario_2404_03904v2_conj_3_nonnegativity` | the normalized Macdonald pairings `⟨𝔍_λ 𝔍_μ, 𝔍_ν⟩_{q,t}` are polynomials in `α = (1-q)/(1-t)` and `γ = t-1` with nonnegative integer coefficients | Ben Dali–D'Adderio, arXiv:2404.03904 v2, Conjecture 3 |
| `mickler_2401_01582v3_conj_1_7_general_structure_jack` | the general structure conjecture, Jack case | Mickler, arXiv:2401.01582 v3, Conjecture 1.7 |

Ben Dali–D'Adderio normalize the integral Macdonald form `J_λ` by setting
`𝔍_λ = J_λ / (1-t)^{|λ|}`. The Macdonald tangent-cone formula uses `J_λ`.
[Union correspondence](HIGHLIGHTS.md#the-geometry-the-union-correspondence)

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

Install Lean 4 with `elan` and `lake`. The checkout pins Lean and Mathlib to `v4.33.1` in
`lean-toolchain` and `lakefile.toml`. `lake-manifest.json` records the exact dependency revisions.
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
