# Rectangular Jack pairings and Stanley diagrams

## Goal and scope

Prove the support criterion and product formula for rectangular output in
W. Cai and N. Jing, *Jack vertex operators and realization of Jack functions*,
[arXiv:1108.2007v2](https://arxiv.org/pdf/1108.2007v2#page=13), Theorem 4.7,
pp. 13–14. The statement and proof were checked against that version on
12 December 2026.

The branch is `codex/cai-jing`, based on `51c71ba`. The Cai–Jing proof
commit is `2d3e068c6d6b8d294c9cb40e6337d24e40c6fb40`. This effort owns
`StanleyConj/CaiJingRectangle.lean`, `StanleyConj/AlexanderssonMicklerRectangle.lean`
and this note. The integration changes
add the umbrella imports to `StanleyConj.lean`, document the results in
`HIGHLIGHTS.md` and record their dependencies in `scripts/Highlights.lean` and
`scripts/highlights.expected`.

## Results available to other proofs

Import `StanleyConj.CaiJingRectangle`. Both theorems take `IsJackP jackAlpha P`
for a monic family over $\mathbb{Q}(\alpha)$.

* `SymFun.CaiJing.cai_jing_1108_2007v2_thm_4_7_rectangular_pairing`
  proves that the integral pairing with the rectangle of width $r$ and height $s$
  is nonzero exactly when $\nu$ fits inside it and $\mu$ is its rotated complement.
  It also gives the hook product under these conditions. No size assumption is
  necessary. The statement includes empty diagrams.
* `SymFun.CaiJing.jackPair_compl_rect` specializes the formula to
  `μ = ν.complDiagram s r` given `ν ≤ rect r s`. The four factors are
  `SymFun.jackC` on $\mu$, `SymFun.jackCU` on $\nu$,
  `SymFun.CaiJing.h₁ r μ` and `SymFun.CaiJing.h₂ s ν`.

The paper uses products of one-row functions. Here vertical Pieri and
dominance in both orders force complementary support. Removing the first
column of $\nu$ then gives a recurrence with one contributing term on each
side. The row factors telescope. Converting from monic to integral functions
and splitting the upper hooks of the rectangle gives the stated product.

## Explicit Stanley diagrams

The proof commit is `55d7ad5706b28c8b0d833762a6de110c548b1757`.
Import `StanleyConj.AlexanderssonMicklerRectangle`. I checked P. Alexandersson
and R. Mickler, *New cases of the Strong Stanley Conjecture*,
[arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=4), Theorem 1.6,
equations (5)–(6), p. 4, and [Corollary 2.8 and equations (19)–(21), pp. 14–15](https://arxiv.org/pdf/2309.13870v3#page=14),
on 12 December 2026. The proof here reindexes Cai–Jing's two rectangular
products by reflection.

* `SymFun.AlexanderssonMickler.alexandersson_mickler_2309_13870v3_thm_1_6_rectangular_diagram`
  proves that the pairing of a diagram inside the rectangle with its rotated
  complement equals the value of `SymFun.AlexanderssonMickler.rectangularDiagram`
  and that this diagram has weight zero. Its first input is lower and its
  second input is upper. The output stores L on the row reflection of the
  first input and U elsewhere. The pairing flips the output states.
* `SymFun.AlexanderssonMickler.jackPair_eq_swappedRectangularDiagram`
  gives the same conclusions for `SymFun.AlexanderssonMickler.swappedRectangularDiagram`
  in the same input order. The standalone weight proofs are
  `SymFun.AlexanderssonMickler.weight_rectangularDiagram` and
  `SymFun.AlexanderssonMickler.weight_swappedRectangularDiagram`. Each needs only
  containment of the input that determines the reflection.
* `SymFun.AlexanderssonMickler.alexandersson_mickler_2309_13870v3_cor_2_8_rectangular_coefficient`
  divides the pairing by the output norm to obtain the coefficient with
  denominator `SymFun.AlexanderssonMickler.rectangularDenominator`. Its factors
  use the unflipped output states.
* `SymFun.AlexanderssonMickler.alexandersson_mickler_2309_13870v3_eq_21_rectangular_coefficients`
  equates the two hook quotients assuming only containment in the rectangle.
  The proof uses existence of a monic Jack family. The two pairing theorems
  and Corollary 2.8 work for any family satisfying `IsJackP jackAlpha P`.

The proof uses `SymFun.AlexanderssonMickler.rectangularState_product`
and `SymFun.AlexanderssonMickler.value_rectangularDiagram` for the reindexing
and the conversion to the diagram value. The module `StanleyConj.CaiJingRectangle`
now exports `SymFun.CaiJing.h₁_by_index` and
`SymFun.CaiJing.complDiagram_complDiagram_of_le_rect`.

## Verification and next step

* `lake build StanleyConj.CaiJingRectangle StanleyConj.AlexanderssonMicklerRectangle`
  and `lake build` passed.
* `lake env leanchecker StanleyConj.CaiJingRectangle` and
  `lake env leanchecker StanleyConj.AlexanderssonMicklerRectangle` passed.
* I ran `#print axioms` and `#sorry_deps` from `tools/SorryDeps.lean` on all
  12 public declarations of the new module, the two exported Cai–Jing lemmas
  and both Cai–Jing pairing results. Only `propext`, `Classical.choice` and
  `Quot.sound` occurred. All 16 transitive admission lists were empty.
* `scripts/audit.sh`, `tools/check_layers.sh` and `git diff --cached --check`
  passed. `python3 scripts/sorry_report.py --strict --log /tmp/am-full.log --out /tmp/am-sorry`
  on the full build found 19 existing admissions, all classified.
* `lake env lean scripts/Highlights.lean` matched `scripts/highlights.expected`.

There are no open proof obligations. The next step is review of
[PR #10](https://github.com/ryanmickler/StanleyConjecture/pull/10), particularly
the row and column order and the output flip between equations (6) and (19).
