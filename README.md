# Stanley's conjectures in Lean 4

[![CI](https://github.com/ryanmickler/StanleyConjecture/actions/workflows/ci.yml/badge.svg)](https://github.com/ryanmickler/StanleyConjecture/actions/workflows/ci.yml)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](LICENSE)

In 1989 Stanley made two conjectures about the Littlewood–Richardson coefficients of Jack
symmetric functions, numbered 8.3 and 8.5 in his paper. Ben Dali and D'Adderio later
proposed a Macdonald form of Conjecture 8.3. This repository formalizes in Lean 4 our work
on these conjectures. The [guide](HIGHLIGHTS.md) explains the proofs and how the geometry
behind them was found. It also describes the other results proved along the way, among
them the analogue of Conjecture 8.5 for shifted Jack functions conjectured by Alexandersson
and Mickler.

## What Lean proves

Let $J_\lambda$ be the integral Jack symmetric function with parameter $\alpha$. For
partitions $\mu$, $\nu$ and $\lambda$ with $|\mu|+|\nu|=|\lambda|$, the integral pairing for
the Jack scalar product $\langle\cdot,\cdot\rangle_\alpha$ is

$$ g_{\mu\nu;\lambda}:=\langle J_\mu J_\nu,J_\lambda\rangle_\alpha. $$

The guide [defines the scalar products and the normalizations](HIGHLIGHTS.md#the-conjectures)
used here.

**Stanley's Conjecture 8.3** (*Some combinatorial properties of Jack symmetric functions*,
Adv. Math. 77 (1989), [p. 110](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=35))
says that $g_{\mu\nu;\lambda}$ is a polynomial in $\alpha$ with nonnegative integer
coefficients. Lean proves it when $\nu=(2,1^k)$, for every $k\ge 0$ and all $\mu$ and
$\lambda$, with no admitted results
(`UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_holds`).
This family contains triples with every positive value of the Littlewood–Richardson
coefficient $c^\lambda_{\mu\nu}$ of Schur functions. For example,
$c^\lambda_{\mu\nu}=n-1$ for $\mu=(n-1,\dots,1)$, $\nu=(2,1^{n-2})$ and
$\lambda=(n,\dots,1)$. To our knowledge, it is the first infinite family of triples with
$c^\lambda_{\mu\nu}>1$ for which Conjecture 8.3 has been proved.

**Ben Dali and D'Adderio's Conjecture 3** (*Macdonald characters from a new formula for
Macdonald polynomials*,
[arXiv:2404.03904v2, §5.2.2](https://arxiv.org/pdf/2404.03904v2#page=19)) is a Macdonald
form of Conjecture 8.3. Divide each integral Macdonald polynomial $J_\rho$ by
$(1-t)^{|\rho|}$ and set $q=1+\alpha\gamma$ and $t=1+\gamma$. The conjecture says that the
Macdonald coefficient $\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}$ of the normalized
polynomials, taken with the Macdonald scalar product, is a polynomial in $\alpha$ and
$\gamma$ with nonnegative integer coefficients. Its constant term in $\gamma$ is
$g_{\mu\nu;\lambda}$. Lean proves the conjecture when $\nu=(2,1^k)$, assuming five
published theorems
(`UnionCorr.Zeta.bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_nu_eq_2_1k_holds`).

**Stanley's Conjecture 8.5**
([p. 111](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=36)) concerns the triples
with $c^\lambda_{\mu\nu}=1$. Draw partitions with the longest row at the bottom. A box with
$a$ boxes to its right (its arm) and $\ell$ boxes above it (its leg) has the upper hook
$(a+1)\alpha+\ell$ and the lower hook $a\alpha+\ell+1$. The conjecture says that if
$c^\lambda_{\mu\nu}=1$, then $g_{\mu\nu;\lambda}$ is a product of one hook for each box of
$\mu$, $\nu$ and $\lambda$, with $|\lambda|$ upper and $|\lambda|$ lower hooks. Lean proves
it for all such triples, assuming the same five published theorems
(`UnionCorr.StanleySmooth.stanley1989_conj_8_5_c1_hook_product_holds`). The proof also
constructs the product. From $\mu$, $\nu$ and $\lambda$ alone, a rule built from Knutson–Tao
honeycombs, which the guide calls the
[honeycomb rule](HIGHLIGHTS.md#the-canonical-stanley-diagram), chooses the upper or the
lower hook of each box. Lean proves that the product of the chosen hooks equals
$g_{\mu\nu;\lambda}$. The same hook choices, with the Macdonald upper hook
$1-q^{a+1}t^{\ell}$ and lower hook $1-q^{a}t^{\ell+1}$, give the Macdonald coefficient
$\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}$
(`UnionCorr.StanleySmooth.Honeycomb.honeycomb_formula`). This is stronger than Conjecture
8.5, which asserts only that such a product exists.

The five published theorems are two theorems of Haiman and theorems of Fulton, of Belkale,
and of Knutson, Tao and Woodward. They are stated in Lean and admitted with `sorry`, that is,
assumed without a Lean proof. The guide
[lists every admitted result](HIGHLIGHTS.md#what-is-left-as-sorry) with its source. Apart
from these admissions the proofs use only Lean's standard axioms. The library declares no
axioms of its own.

## Building

Install Lean 4 with [`elan` and
`lake`](https://leanprover-community.github.io/get_started.html). The library uses Lean
`v4.34.0-rc2` and the [Mathlib
revision](https://github.com/leanprover-community/mathlib4/tree/16edf57de7933555826307a3d81b4391a3657a09)
pinned by [Axiom Math's
Stacks](https://github.com/AxiomMath/Stacks/tree/012108f61d7f92a6ffc35ec3f263b6da5d438125).
It imports Stacks modules for the [commutative algebra of the
charts](HIGHLIGHTS.md#commutative-algebra-of-the-charts), and [Axiom Math's
EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics/tree/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa)
for [Schur coefficients and Littlewood–Richardson
tableaux](HIGHLIGHTS.md#classical-littlewoodrichardson-coefficients).
[`lake-manifest.json`](lake-manifest.json) records the exact revisions.

```bash
lake exe cache get
lake build
```

The first build compiles the imported Stacks library. If the Mathlib cache is not available
for the pinned revision, `lake build` also compiles Mathlib, which takes a long time. After
building, compare the dependencies of the main theorems with the checked-in snapshot:

```bash
lake env lean scripts/Highlights.lean | diff -u scripts/highlights.expected -
```

The guide describes [the Lean statements and the layout of the
repository](HIGHLIGHTS.md#using-the-library). See the [contributor guide](AGENTS.md) for
how changes are made.

## Acknowledgments

Ryan Mickler thanks Alex Moll for introducing him to Stanley's conjectures and Per
Alexandersson for helpful collaboration and conversations over the years. He also thanks
Arun Ram for helpful conversations over the years.

The library builds on two public Lean libraries of Axiom Math:
[Stacks](https://github.com/AxiomMath/Stacks), a formalization of the Stacks Project, and
[EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics). We thank
Axiom Math for making them available.

## AI use

The ideas behind this project go back to 2021. "We" in this repository means Ryan Mickler.
The project has made increasing use of AI since late 2025, and most of the progress since
August 2026 has come through guided use of AI. Anthropic's Claude Opus (4.6 through 5.5)
and OpenAI's GPT models (GPT-5 through GPT-6.3) have been used for mathematical discussion,
writing, and automated formalization in Lean. GPT Astra 6.3 has been used extensively since
December 2026.

* GPT Astra 6.2 and Claude Opus 5.5 found the proof of
  [Statement (S)](HIGHLIGHTS.md#how-s-is-proved). The
  [union correspondence](HIGHLIGHTS.md#the-geometry-the-union-correspondence) is the closure of
  the graph of the map that sends two disjoint finite subschemes of the plane to their union.
  Statement (S) says that it is smooth at the torus-fixed point of each triple with
  $c^\lambda_{\mu\nu}=1$, and the proof of Conjecture 8.5 rests on it.
* AI found the proof, given in our notes, of
  [the K-theoretic form of Grojnowski's union theorem](HIGHLIGHTS.md#the-k-theoretic-grojnowski-union-theorem) (Statement F_K),
  which expresses the Macdonald coefficient through a tangent cone. The result is Grojnowski's.
* The explicit product for Conjecture 8.5
  ([the canonical Stanley diagram](HIGHLIGHTS.md#the-canonical-stanley-diagram)) was found
  together with AI, after we suggested Knutson–Tao honeycombs.
* GPT Astra 6.2 found the proof of Ben Dali and D'Adderio's conjecture for $`\nu=(2,1^k)`$,
  building on the work we had done together with AI.

## Citing

See [`CITATION.cff`](CITATION.cff).

## License

Apache 2.0. See [`LICENSE`](LICENSE).
