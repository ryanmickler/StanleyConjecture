# Cai–Jing Theorem 4.7

## Goal and scope

Prove the support criterion and product formula for rectangular output in
W. Cai and N. Jing, *Jack vertex operators and realization of Jack functions*,
[arXiv:1108.2007v2](https://arxiv.org/pdf/1108.2007v2#page=13), Theorem 4.7,
pp. 13–14. The statement and proof were checked against that version on
12 December 2026.

The branch is `codex/cai-jing`, based on `51c71ba`. The proof and integration
commit is `2d3e068c6d6b8d294c9cb40e6337d24e40c6fb40`. This effort owns
`StanleyConj/CaiJingRectangle.lean` and this note. The integration changes
add the umbrella import to `StanleyConj.lean`, document the theorem in
`HIGHLIGHTS.md` and record its dependencies in `scripts/Highlights.lean` and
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

## Verification and next step

* `lake build StanleyConj.CaiJingRectangle` and `lake build` succeeded.
* `lake env leanchecker StanleyConj.CaiJingRectangle` passed.
* For both theorems, `#print axioms` returned only `propext`, `Classical.choice`
  and `Quot.sound`. The `#sorry_deps` command from `tools/SorryDeps.lean`
  returned an empty list for each theorem. There are no open proof obligations.
* `scripts/audit.sh` and `tools/check_layers.sh` passed.
  `python3 scripts/sorry_report.py --strict --log /tmp/cj-full.log --out /tmp/cj-sorry`
  on the full build found 19 existing admissions, all classified. Neither
  theorem depends on any of them.
* `lake env lean scripts/Highlights.lean` matched `scripts/highlights.expected`.
  `git diff --cached --check` passed.

The next step is PR review and CI on the branch. Check the order of the
arguments in `rect r s` and `complDiagram ν s r` and the conversion of the
paper's one-based cell indices to zero-based coordinates.
