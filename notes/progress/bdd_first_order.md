# The first Macdonald correction to the Jack pairing

**12 December 2026 · `codex/bdd-first-order` · based on `7d4544d`**

The [comparison guide](../hook_family/examples.md#what-the-jack-term-determines)
now shows why Stanley 8.3 for a matching triple gives the signs
of the constant and linear terms in $\gamma$ after normalization.
Inversion fixes the linear term from the Jack coefficients and the
three shapes. The quadratic example preserves the Jack term,
inversion and the Schur diagonal while changing a coefficient's
sign for sufficiently many copies of the auxiliary polynomial.
It tests the constraints alone. The actual hook theorem gives all
orders.

This branch owns the guide correction, its link in the
highlights (now the [six-hook example](../hook_family/examples.md#six-hooks-and-four-coefficients)),
the [example check](../../scripts/check_bdd_hook_comparison.py)
and four docstrings in `BddPairPolynomial`, `BddNonneg`,
`Hook21Target` and `Hook21BddTarget`. Comparing against the base
after removing docstrings gives identical Lean source. The
linear formula is a written consequence of the following results
at `7d4544d` with no transitive admissions.

| Module | Result |
| --- | --- |
| `StanleyConj.WeightZero` | `SymFun.macPair_map_inversion` |
| `StanleyConj.MacPairIntegral` | `SymFun.macPair_integral` |
| `StanleyConj.BddPairPolynomial` | `SymFun.bddPair_polynomial_with_jack_specialization` |

`sage -python -B scripts/check_bdd_hook_comparison.py` verified
the two examples in the power-sum basis, at sizes 3 and 6.
`lake build` passed with Lean 4.33.1. The output of
`lake env lean scripts/Highlights.lean` matched the checked-in
snapshot. `scripts/audit.sh`, `tools/check_layers.sh` and
`python3 scripts/sorry_report.py --strict` passed.

`#print axioms` and `#sorry_deps` confirmed the table and the
existing [proof status](../hook_family/examples.md#proof-status-and-reading-order).
The higher-multiplicity BDD theorem uses no admissions. The full
hook proof used five external inputs, of which
[three remain](bdd_hook21.md#proof-dependencies-and-checks).
The independent Jack theorem uses [five admissions, two external
results and three with local arguments](../hook_family/examples.md#published-inputs-of-the-independent-jack-proof).
No hypotheses, admissions or imports changed.

The next step is review of the written deduction. The general
BDD proof beyond this family remains a separate research effort.
