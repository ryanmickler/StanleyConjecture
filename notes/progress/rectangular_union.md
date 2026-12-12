# Rectangular unions by windowing

## Goal and source

Prove the rectangular union case by applying locality and then Cai–Jing.
The proof is on `codex/rectangular-union`, based on `b27b34f` after
[PR #10](https://github.com/ryanmickler/StanleyConjecture/pull/10).
The code commit for all results below is
`2a233a6fbb115c9b96bd22557adc11e88f2ecfa9`.

On 12 December 2026 I checked the following statements and proof steps.

* P. Alexandersson and R. Mickler, *New cases of the Strong Stanley Conjecture*,
  [arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=4), Theorem 1.7,
  p. 4, Corollary 3.4, p. 21 and [Corollary 3.6 and Figure 26, pp. 22–23](https://arxiv.org/pdf/2309.13870v3#page=22).
  The last two pages describe the reduced rectangle, the two exterior strips
  and the two choices of inner hooks.
* R. Mickler, *The Stanley conjecture revisited*,
  [arXiv:2401.01582v3](https://arxiv.org/pdf/2401.01582v3#page=10), Theorem 1.15,
  p. 6, Definition 2.7, p. 9, Theorem 2.10 and Corollary 2.11, pp. 10–11.
  The proof follows the reduction in Corollary 2.11. Here vertical Pieri
  gives the required case of locality.
* The input from W. Cai and N. Jing, *Jack vertex operators and realization of
  Jack functions*, [arXiv:1108.2007v2](https://arxiv.org/pdf/1108.2007v2#page=13),
  Theorem 4.7, pp. 13–14, is proved in `StanleyConj.CaiJingRectangle`.
  See [the rectangular pairing note](cai_jing.md) for its diagram forms.

## Files and results

The three new modules, their entries in `StanleyConj.lean`, `HIGHLIGHTS.md`,
`scripts/Highlights.lean`, `scripts/highlights.expected` and this note are the
scope of this effort. The pairing results apply to every family satisfying
`SymFun.IsJackP jackAlpha P`.

* Import `StanleyConj.JackWindow` for `SymFun.JackWindow.coefficient_crop`.
  It assumes containment and agreement outside the region of rows at least
  $a$ and columns at least $b$. Cropping preserves the vertical strips in
  this interval. The Pieri corrections cancel at intermediate partitions,
  leaving the exterior hook ratio after conversion to integral functions.
* Import `StanleyConj.JackWindowDiagram` for
  `SymFun.JackWindow.pairing_crop` and `SymFun.JackWindow.extend_pairing`.
  An inner diagram of weight zero giving the smaller pairing extends to
  one giving the ambient pairing. The output states flip in the pairing.
* Import `StanleyConj.AlexanderssonMicklerUnion` for all the results below.
  No additional containment or multiplicity assumption is needed.
  `SymFun.AlexanderssonMickler.alexandersson_mickler_2309_13870v3_cor_3_6_rectangular_union`
  proves the two-strip factorization with the unchanged second input.
  `SymFun.AlexanderssonMickler.rectangularUnion_coefficients` gives both hook quotients.
* `SymFun.AlexanderssonMickler.alexandersson_mickler_2309_13870v3_thm_1_7_rectangular_union`
  gives the pairing and weight of `SymFun.AlexanderssonMickler.rectangularUnionDiagram`.
  `SymFun.AlexanderssonMickler.jackPair_eq_swappedRectangularUnionDiagram`
  does the same for `SymFun.AlexanderssonMickler.swappedRectangularUnionDiagram`.
* `SymFun.AlexanderssonMickler.jackPair_union_ne_zero_iff`
  proves that the rotated complement of the intersection is the only second
  input giving a nonzero pairing. This is a further deduction from locality
  and the rectangular support theorem.

## Verification and handoff

* The three module builds and `lake build` passed. For each of
  `StanleyConj.JackWindow`, `StanleyConj.JackWindowDiagram` and
  `StanleyConj.AlexanderssonMicklerUnion`, `lake env leanchecker` passed.
* For all 56 public declarations in these modules, `#print axioms` found only
  standard axioms and `#sorry_deps` from `tools/SorryDeps.lean` gave empty lists.
  There are no open proof obligations or admissions in this work.
* `scripts/audit.sh` and `tools/check_layers.sh` passed.
  `python3 scripts/sorry_report.py --strict --log /tmp/u-full.log --out /tmp/u-sorry`
  on the full build found 19 existing, classified admissions.
  `lake env lean scripts/Highlights.lean` matched the checked snapshot.
  `git diff --cached --check` passed.

The next step is PR review. Check the common-row correction, the exterior
strip directions and the empty-window convention. For a contained rectangle
the skew shape is empty, the exterior ratio is one and both diagrams still
give the pairing.
