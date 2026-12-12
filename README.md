# Stanley's conjectures in Lean 4

[![CI](https://github.com/ryanmickler/StanleyConjecture/actions/workflows/ci.yml/badge.svg)](https://github.com/ryanmickler/StanleyConjecture/actions/workflows/ci.yml)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](LICENSE)

A Lean 4 and [Mathlib](https://github.com/leanprover-community/mathlib4) formalization of

* Stanley's conjectures on the Littlewood–Richardson coefficients of Jack symmetric functions
  (Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77 (1989),
  Conjectures 8.3 and 8.5), and
* the Macdonald generalization of Ben Dali and D'Adderio
  ([arXiv:2404.03904](https://arxiv.org/abs/2404.03904), §5.2.2, Conjecture 3),

together with the library of symmetric functions, Pieri rules, and Hilbert-scheme geometry used in
the proofs.

**[Browse the results catalog](RESULTS.md).** Find the headline results by topic, with their
scope, proof status, citations, and links to the exact Lean declarations.

## Status

* **Conjecture 8.3 for `ν = (2, 1^k)`**, for every `μ`, `λ` and `k`: the integral Jack pairing
  `⟨J_μ J_ν, J_λ⟩_α` is a polynomial in `α` with coefficients in `ℕ`. The proof in
  [`Hook21Target.lean`](StanleyConj/Hook21Target.lean) rests on
  [nine declarations left as `sorry`](HIGHLIGHTS.md#conjecture-83-for-ν--2-1k): seven cited
  results and two published results in the form needed here.
* **Proved without `sorry`:** existence and uniqueness of the Jack and Macdonald families, the
  Pieri rules and norm formulas, Laurentness of the normalized shifted Macdonald coefficients,
  and Mickler's [pivot congruences](https://arxiv.org/abs/2606.17822v3).
* **The K-theoretic product identity [`F_K`](StanleyConj/UnionFKTheorem.lean)** is proved
  up to three cited results. The normalized fixed-point map sends convolution along the
  union correspondence to multiplication of Macdonald integral forms. The
  [proof map](notes/haiman_isospectral_product.md#proof-map-for-statement-f_k) explains
  the treatment of collisions and lists the published inputs.
* **Stanley's Conjecture 8.5.** [Lean proves both conclusions](StanleyConj/SmoothHornFinal.lean)
  up to [eight cited inputs](HIGHLIGHTS.md#stanleys-conjecture-85). For every Schur
  multiplicity-one triple, the integral Jack pairing is a product of one hook per box,
  with equally many upper and lower hooks. The proof establishes smoothness at the
  corresponding union point and gives one diagram for both Jack and Macdonald pairings.
  [Draw the diagram in five worked examples](notes/stanley_honeycomb_examples.md),
  [inspect the boxes interactively](notes/stanley_honeycomb_explorer.html) or
  [follow the proof of the rule](notes/stanley_honeycomb_proof.md).
* **Polynomiality for all triples.** Lean proves that the integral Macdonald pairing belongs to
  `ℤ[q,t]`, the Ben Dali–D'Adderio normalized pairing to `ℚ[α,γ]`, and the integral Jack
  pairing to `ℤ[α]`. These theorems and Lapointe–Vinet's ordinary monomial integrality
  theorem have no `sorry` dependencies.
* **Knop–Sahi's tableau formulas.** Lean proves both identities in
  [Theorem 5.1](StanleyConj/JackTableau.lean) for arbitrary compositions and
  deduces augmented-monomial positivity (Theorem 1.1) without `sorry`.
  [Proofs and references](HIGHLIGHTS.md#polynomiality-for-all-triples).
* **Open problems** include Conjecture 8.3 for general triples, Ben Dali–D'Adderio's Conjecture 3, and
  Mickler's general structure conjecture. Mickler's maximal-filling theorem is stated, but its full
  proof is not yet formalized here.

[`HIGHLIGHTS.md`](HIGHLIGHTS.md) gives the proof outlines and dependencies. CI checks the Lean
dependency inventory for the main results.

## Mickler's 26-term Petersen sum

Lean verifies [Mickler's formula](HIGHLIGHTS.md#micklers-26-term-petersen-sum) for the integral
Jack pairing at a triple of Schur Littlewood–Richardson multiplicity 2, without `sorry`:

$$
\left\langle J_{(2,1)}J_{(2,1)}, J_{(3,2,1)}\right\rangle_\alpha
= 7[D_{\varnothing}]_\alpha
- 2\sum_{b\in B}[D_{\{b\}}]_\alpha
+ \sum_{\{b,c\}\in E(\Theta)}[D_{\{b,c\}}]_\alpha.
$$

Here `[D]_α` is the Jack hook-product value, and `D_F` applies the flips in `F` to the reference
diagram. The ten flip labels form the vertex set `B` of the Petersen graph `Θ`, whose fifteen
edges select the double flips.

## Research program

This repository is the Lean culmination to date of Ryan Mickler's research program on Stanley's
conjectures, whose early ideas go back to 2021. The work developed from the spectral theory of Jack
functions and explicit hook-product formulas to broader conjectures about windowing, symmetry, and
congruences. The formalization brings parts of that work together with the geometric approach to
nonnegativity described here.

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
| `bendali_daddario_2404_03904v2_conj_3_nonnegativity` | the normalized Macdonald pairings `⟨𝔍_λ 𝔍_μ, 𝔍_ν⟩_{q,t}` are polynomials in `α = (1-q)/(1-t)` and `γ = t-1` with nonnegative integer coefficients | Ben Dali–D'Adderio, arXiv:2404.03904 v2, Conjecture 3 |
| `mickler_2401_01582v3_conj_1_7_general_structure_jack` | the general structure conjecture, Jack case | Mickler, arXiv:2401.01582 v3, Conjecture 1.7 |

Ben Dali–D'Adderio use `𝔍_λ = J_λ / (1-t)^{|λ|}` rather than the integral forms `J_λ` used in the
[Macdonald tangent-cone formula](HIGHLIGHTS.md#the-geometry-the-union-correspondence).

For the definitions behind these statements, start with [`SymFun.lean`](StanleyConj/SymFun.lean),
where the power sums are the generators of the symmetric-function ring, then see
[`Jack.lean`](StanleyConj/Jack.lean), [`Macdonald.lean`](StanleyConj/Macdonald.lean), and
[`StanleyDiagram.lean`](StanleyConj/StanleyDiagram.lean). The Sage scripts in [`checks/`](checks)
check the conventions against exact computations independently of Lean.

## What `sorry` means here

A theorem using `sorry` type-checks but is not a complete Lean proof. Any result that uses it
inherits that dependency. The docstrings classify these declarations as:

* **cited**: a published result of other authors, stated in Lean with its source and left as `sorry`;
* **published, with our part**: a published result whose form in this library is ours;
* **ours**: a result of our own, not yet proved in Lean and not published.

An open statement defined as a `Prop` is not a `sorry` or an axiom. A theorem taking it as an
explicit hypothesis proves an implication, not the hypothesis itself.

[`scripts/sorry_report.py`](scripts/sorry_report.py) generates the list of all declarations with
`sorry` from the compiler's own warnings, with their sources and Lean statements, as
`sorry-report/SORRIES.md` and `sorries.json`; CI publishes it as an artifact.
[`scripts/audit.sh`](scripts/audit.sh) prints the number of `sorry` per file, fails if the library
declares an `axiom`, and lists the uses of `native_decide`. [`tools/SorryDeps.lean`](tools/SorryDeps.lean)
adds `#sorry_deps c`, which lists the declarations that a given constant depends on that contain
a literal `sorry`, since `#print axioms` alone only shows that `sorryAx` is reachable.

## Building

You need [Lean 4 with `elan` and `lake`](https://leanprover-community.github.io/get_started.html).
The toolchain is pinned in [`lean-toolchain`](lean-toolchain), and Mathlib in
[`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json).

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
  and `check_layers.sh`, which checks that no file about general triples imports a file about the
  family `ν = (2, 1^k)`.
* [`blueprint/`](blueprint) is a [leanblueprint](https://github.com/PatrickMassot/leanblueprint)
  source whose content is generated from the library by `tools/DepGraph.lean`.
* [`checks/`](checks) has the Sage and Python scripts that verify the conventions and the
  identities used in the statements by exact computation. They are independent of Lean.
* [`scripts/`](scripts) has the source audit, the proof dependency snapshot, and the `sorry` report
  generator.

## References

* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77 (1989).
* Ben Dali and D'Adderio, [arXiv:2404.03904](https://arxiv.org/abs/2404.03904).
* R. Mickler, *Unpublished notes*, 2026. Comments in the library cite these notes as
  `[Mickler, Unpublished notes 2026]`.

Results of other published papers that are used as hypotheses of the library are cited at the
place where they are stated.

## Acknowledgments

Ryan Mickler thanks Alex Moll for introducing him to Stanley's conjectures and Per Alexandersson
for helpful comments.

## AI Use Statement

The ideas behind this project go back to 2021. The project has made increasing use of AI since
late 2025, and most of the progress since August 2026 has come through guided use of AI.
Anthropic's Claude Opus (4.6 through 5.5) and OpenAI's GPT models (GPT-5 through GPT-6.3) have been
used for mathematical discussion, writing, and automated formalization in Lean.

## Citing

See [`CITATION.cff`](CITATION.cff).

## License

Apache 2.0, see [`LICENSE`](LICENSE).
