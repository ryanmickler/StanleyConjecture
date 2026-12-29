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
coefficients. Lean proves it for every hook $\nu=(1+r,1^l)$, with $r,l\ge 0$, and all $\mu$ and
$\lambda$, assuming three published theorems
(`SymFun.HookRibbon.stanley1989_conj_8_3_nonnegativity_for_hook_inputs_holds`).
Hook inputs give triples with every positive value of the Littlewood–Richardson
coefficient $c^\lambda_{\mu\nu}$ of Schur functions. For example,
$c^\lambda_{\mu\nu}=n-1$ for $\mu=(n-1,\dots,1)$, $\nu=(2,1^{n-2})$ and
$\lambda=(n,\dots,1)$. To our knowledge, hook inputs are the first infinite family of triples with
$c^\lambda_{\mu\nu}>1$ for which Conjecture 8.3 has been proved.

**Ben Dali and D'Adderio's Conjecture 3** (*Macdonald characters from a new formula for
Macdonald polynomials*,
[arXiv:2404.03904v2, §5.2.2](https://arxiv.org/pdf/2404.03904v2#page=19)) is a Macdonald
form of Conjecture 8.3. Divide each integral Macdonald polynomial $J_\rho$ by
$(1-t)^{|\rho|}$ and set $q=1+\alpha\gamma$ and $t=1+\gamma$. The conjecture says that the
Macdonald coefficient $\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}$ of the normalized
polynomials, taken with the Macdonald scalar product, is a polynomial in $\alpha$ and
$\gamma$ with nonnegative integer coefficients. Its constant term in $\gamma$ is
$g_{\mu\nu;\lambda}$. Lean proves the conjecture for every hook $\nu$, assuming the same three
theorems
(`SymFun.HookRibbon.bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_hook_inputs_holds`).
For the hooks $\nu=(2,1^k)$ earlier proofs of both conjectures use no admitted results
(`UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_holds` and
`SymFun.HookRibbon.bdd_L_family`).

For hooks Lean proves a stronger statement. The coefficient $\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}$
is a combination of the products $(q-1)^i(t-1)^{2|\lambda|-i}$, for $0\le i\le 2|\lambda|$, whose
coefficients are polynomials in $q$ and $t$ with nonnegative integer coefficients
(`SymFun.HookRibbon.hook_mixedDifference_holds`). An equivariant refinement of the coefficient has
an expansion of the same kind in more variables. The guide
[states both results](HIGHLIGHTS.md#nonnegativity-for-every-hook-input).

**Stanley's Conjecture 8.5**
([p. 111](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=36)). Draw partitions with
the longest row at the bottom. A box with $a$ boxes to its right (its arm) and $\ell$ boxes
above it (its leg) has the upper hook $(a+1)\alpha+\ell$ and the lower hook
$a\alpha+\ell+1$. If $c^\lambda_{\mu\nu}=1$, then

```math
g_{\mu\nu;\lambda}=\prod_{b\in\mu}h_\mu(b)\,\prod_{b\in\nu}h_\nu(b)\,\prod_{b\in\lambda}h_\lambda(b),
```

where each factor is the upper or the lower hook of its box, and $|\lambda|$ of the
$2|\lambda|$ factors are upper hooks. Lean proves this for all $\mu$, $\nu$ and $\lambda$ with
$c^\lambda_{\mu\nu}=1$, assuming five published theorems
(`UnionCorr.StanleySmooth.stanley1989_conj_8_5_c1_hook_product_holds`).

The proof is constructive. The
[honeycomb rule](HIGHLIGHTS.md#the-canonical-stanley-diagram), built from Knutson–Tao
honeycombs, determines from $\mu$, $\nu$ and $\lambda$ which hook to take at each box. This is
stronger than the conjecture, which does not specify the hooks. The same hook choices, with
the Macdonald upper hook $1-q^{a+1}t^{\ell}$ and lower hook $1-q^{a}t^{\ell+1}$, give the
Macdonald coefficient $\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}$
(`UnionCorr.StanleySmooth.Honeycomb.honeycomb_formula`).

The three published theorems used for hooks are two theorems of Haiman and a theorem of
Gangopadhyay, Rasul and Sebastian, which we use in a form translated to charts. The five used for
Conjecture 8.5 are the same two theorems of Haiman and theorems of Fulton, of Belkale, and of
Knutson, Tao and Woodward. All six are stated in Lean and admitted with `sorry`, that is, assumed
without a Lean proof. The guide [lists every admitted result](HIGHLIGHTS.md#what-is-left-as-sorry)
with its source. Apart from these admissions the proofs use only Lean's standard axioms. The library
declares no axioms of its own.

## Dołęga's conjecture on Macdonald cumulants

Let $\widetilde H_\lambda$ be the modified Macdonald functions. For partitions
$\lambda^1,\ldots,\lambda^r$ and a set $B$ of indices, let $\lambda^B$ be the partition whose rows are
the sums of the rows of the $\lambda^i$ with $i\in B$. **Dołęga's Conjecture 1.2** (*Macdonald
cumulants, G-inversion polynomials and G-parking functions*,
[arXiv:1707.02656v2, p. 4](https://arxiv.org/pdf/1707.02656v2#page=4)) says that the Schur coefficients
of the Macdonald cumulant

```math
\frac{1}{(q-1)^{r-1}}\sum_{\pi}(-1)^{|\pi|-1}(|\pi|-1)!\prod_{B\in\pi}\widetilde H_{\lambda^B}
```

are polynomials in $q$ and $t$ with nonnegative integer coefficients. The sum is over all set
partitions $\pi$ of the indices, and the case $r=1$ is Haiman's theorem.

A [preprint contributed by Axel Hu](https://hexagonmath.org/2612.09825v1) gives a proof for every $r$. Our
[note](notes/macdonald_cumulants/schur_positivity.md) gives a geometric proof, which uses the complex of
that preprint. It constructs, from Haiman's isospectral Hilbert schemes, a bigraded representation of
the symmetric group whose character is the cumulant.

**The Lean proof is not complete.** Lean deduces the conjecture, for every $r$, from one explicit
hypothesis, a statement about the bigraded characters of these schemes
(`Dolega.dolega_1707_02656v2_conj_1_2_macdonald_positivity_of_endpoint_gradings`). The note proves the
hypothesis, and Lean does not yet. The deduction also assumes the same two theorems of Haiman as above.

## Building

Install Lean 4 with
[`elan` and `lake`](https://leanprover-community.github.io/get_started.html). The library
uses Lean `v4.34.0-rc2` and the
[Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/16edf57de7933555826307a3d81b4391a3657a09)
pinned by
[Axiom Math's Stacks](https://github.com/AxiomMath/Stacks/tree/012108f61d7f92a6ffc35ec3f263b6da5d438125).
It imports Stacks modules for the
[commutative algebra of the charts](notes/grojnowski_union/affine_calculations.md#commutative-algebra-from-the-stacks-project),
and
[Axiom Math's EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics/tree/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa)
for
[Schur coefficients and Littlewood–Richardson tableaux](HIGHLIGHTS.md#classical-littlewoodrichardson-coefficients).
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
August 2026 has come through guided use of AI. Anthropic's Claude Opus (4.6 through 5.6)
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
* The geometric approach to the coefficients is Mickler's idea. The proof for every hook input
  follows it and was found together with AI. GPT Astra 6.3 found the form of the expansion and the
  partition of the circular complex into intervals.
* The geometric proof of Dołęga's conjecture was found with AI. It uses the complex of the preprint
  contributed by Hu.

## Citing

See [`CITATION.cff`](CITATION.cff).

## License

Apache 2.0. See [`LICENSE`](LICENSE).
