# Macdonald and shifted Jack guides on the API index

The goal on `codex/docs-macdonald-shifted` is to bring the proof narrative
in `scripts/docs_index.html` up to date with #20, #26, #27 and #29.
The guide starts at `284fafc`. Its revised text is in
`0c8969723c1e8c0a641df61a875b01c1cddacd54`. No Lean code changed.

- The [comparison](../hook_family/examples.md#what-the-jack-term-determines)
  derives the linear coefficient from inversion. The argument is written.
  Its inputs are `SymFun.macPair_map_inversion`, `SymFun.macPair_integral`
  and `SymFun.bddPair_polynomial_with_jack_specialization`.
- The [hook proof](../hook_family/examples.md#how-the-macdonald-proof-controls-the-higher-coefficients)
  uses the Schur count, separates the physical hooks and expands the
  window as a sum over half-open cones. The higher-multiplicity proof has
  no admissions. The other cases use the ordinary 8.5 inputs.
- The [shifted proof](../shifted_jack/shifted_strong_stanley.md) follows the two
  Laurent integrality arguments. It explains why a single ordinary
  diagram must realize the denominator hooks simultaneously and how
  to restore the corner. The [checked snapshot](../../scripts/highlights.expected)
  lists the cited inputs.

On 12 December 2026 the new index and explorer resolved 129 links to
128 Lean declarations, 20 page jumps and 20 repository references when
installed on the published API artifact. Headless Chrome checked the
desktop and mobile navigation, both expandable arguments, search,
source links and all five interactive examples at widths from 320 to
1440 pixels. The audit, layer check and `git diff --check` passed.

The branch merges cleanly in local tests with #16 and #28. The combined
index with #28 resolved all 131 Lean links against its rebuilt API.
There are no open dependencies. The next step is review of the linear
coefficient example, the sign count and the common-corner reduction.
