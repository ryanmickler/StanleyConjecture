# Stanley's conjectures in Lean 4

[![CI](https://github.com/ryanmickler/StanleyConjecture/actions/workflows/ci.yml/badge.svg)](https://github.com/ryanmickler/StanleyConjecture/actions/workflows/ci.yml)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](LICENSE)

A Lean 4 and [Mathlib](https://github.com/leanprover-community/mathlib4) formalization of

* Stanley's conjectures on the Littlewood–Richardson coefficients of Jack symmetric functions
  (Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77 (1989),
  Conjectures 8.3 and 8.5), and
* the Macdonald generalization of Ben Dali and D'Adderio
  ([arXiv:2404.03904](https://arxiv.org/abs/2404.03904), §5.2.2, Conjecture 3),

together with the library of Jack and Macdonald symmetric functions, Pieri rules and geometry that it
needs, and **a proof of Stanley's Conjecture 8.3 for `ν = (2, 1^k)`**.

> **Status: work in progress.**
>
> * **Proved in Lean:** Stanley's Conjecture 8.3 for `ν = (2, 1^k)`, for every `μ`, `λ` and `k`. That is,
>   `⟨J_μ J_ν, J_λ⟩_α` is a polynomial in `α` with coefficients in `ℕ`
>   (`stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_holds`). The proof is complete up to nine
>   results from the literature, left as `sorry` and cited with their sources: Knutson–Miller (two
>   results on multidegrees), Gangopadhyay–Rasul–Sebastian (irreducibility of nested Hilbert
>   schemes), four lemmas of the Stacks Project, and two results of Grojnowski and Nakajima, whose
>   form in this library is ours. None is a Jack or Stanley result.
> * **Also proved:** existence and uniqueness of the Jack and Macdonald families, the Pieri rules and
>   norm formulas, the Macdonald results of Mickler's congruences paper
>   ([arXiv:2606.17822v3](https://arxiv.org/abs/2606.17822)), and conditional derivations of
>   Conjecture 8.5, from a smoothness statement (which rests on one result of ours not yet proved in
>   Lean) and from a Macdonald statement.
> * **Only stated, not proved:** Conjecture 8.3 for general triples, Conjecture 8.5, and the
>   Ben Dali–D'Adderio conjecture, with Mickler's Conjectures 1.5 and 1.7 and Theorem 1.11.
>
> [`HIGHLIGHTS.md`](HIGHLIGHTS.md) gives the status of each result, checked by CI. The remaining
> `sorry` declarations are explained in [What `sorry` means here](#what-sorry-means-here).

## The statements

The headline statements are in [`StanleyConj/Conjectures.lean`](StanleyConj/Conjectures.lean). Each
is a `def … : Prop`, quantified over every family of symmetric functions satisfying the
characterization of the Jack (or Macdonald) polynomials, so that it is a statement about those
polynomials themselves. The only case proved here is `ν = (2, 1^k)` for Conjecture 8.3, as above.

| Lean name | Statement | Source |
|---|---|---|
| `stanley1989_conj_8_3_nonnegativity` | `⟨J_μ J_ν, J_λ⟩_α` is a polynomial in `α` with nonnegative integer coefficients | Stanley (1989), Conjecture 8.3 |
| `stanley1989_conj_8_5_c1_hook_product` | if the Schur coefficient `c^λ_{μν}` is `1`, then `⟨J_μ J_ν, J_λ⟩_α` is a product of upper and lower hook lengths | Stanley (1989), Conjecture 8.5 |
| `mickler_2401_01582v3_conj_1_5_c1_diagram_exists` | the same, phrased with Stanley diagrams of weight `0`; proved equivalent to the previous one | Mickler, arXiv:2401.01582 v3, Conjecture 1.5 |
| `stanley_conj_8_5_macdonald_c1_common_diagram_exists` | the Macdonald form of Conjecture 8.5: one diagram gives both the Jack and the Macdonald coefficient | |
| `macdonald_c1_diagram_value_exists` | if `c^λ_{μν} = 1`, the Macdonald coefficient is the value of some Stanley diagram, with no condition on the weight; its docstring says it is equivalent to the previous statement and implies Conjecture 8.5 | this library |
| `bendali_daddario_2404_03904v2_conj_3_nonnegativity` | the Macdonald structure constants are polynomials in `α = (1-q)/(1-t)` and `γ = t-1` with nonnegative integer coefficients | Ben Dali–D'Adderio, arXiv:2404.03904 v2, Conjecture 3 |
| `mickler_2401_01582v3_conj_1_7_general_structure_jack` | the general structure conjecture, Jack case | Mickler, arXiv:2401.01582 v3, Conjecture 1.7 |

[`HIGHLIGHTS.md`](HIGHLIGHTS.md) says which results are proved, which rest on cited results and which
are only stated.

A reader checking that these say what they should needs only `Partition`, `SymFun`, `Jack`,
`Macdonald` and `StanleyDiagram` (definitions) and `Conjectures` (statements). The conventions used
for Jack and Macdonald polynomials are checked against exact computations in [`checks/`](checks).

## What `sorry` means here

Some declarations contain `sorry`. Each one is of one of three kinds, which its docstring says:

* **cited**: a published result of other authors, stated in Lean with its source and left as `sorry`;
* **published, with our part**: a published result whose form in this library is ours;
* **ours**: a result of our own, not yet proved in Lean and not published.

A statement used as a hypothesis of other theorems is a proposition and contains no `sorry`. Everything
else is proved in Lean. The proof of a theorem says whether a `sorry` lies below it.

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

## Layout

* [`StanleyConj/`](StanleyConj) is the library, and [`StanleyConj.lean`](StanleyConj.lean) imports
  all of it.
* [`tools/`](tools) has the dependency-graph generator `DepGraph.lean`, the `#sorry_deps` command,
  and `check_layers.sh`, which checks that no file about general triples imports a file about the
  family `ν = (2, 1^k)`.
* [`blueprint/`](blueprint) is a [leanblueprint](https://github.com/PatrickMassot/leanblueprint)
  source whose content is generated from the library by `tools/DepGraph.lean`.
* [`checks/`](checks) has the Sage and Python scripts that verify the conventions and the
  identities used in the statements by exact computation. They are independent of Lean.
* [`scripts/`](scripts) has the repository audit.

## References

* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77 (1989).
* Ben Dali and D'Adderio, [arXiv:2404.03904](https://arxiv.org/abs/2404.03904).
* R. Mickler, [arXiv:2401.01582](https://arxiv.org/abs/2401.01582).
* R. Mickler, *Unpublished notes*, 2026. Comments in the library cite these notes as
  `[Mickler, Unpublished notes 2026]`.

Results of other published papers that are used as hypotheses of the library are cited at the
place where they are stated.

## Citing

See [`CITATION.cff`](CITATION.cff).

## License

Apache 2.0, see [`LICENSE`](LICENSE).
