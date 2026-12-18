# Progress record: the equivariant core

**17 December 2026.** This effort proves the core formula of the
[equivariant Macdonald note](../../geometric_symmetries/equivariant_macdonald.md#6-the-core-formula)
for the family ν = (2, 1ᵏ) in Lean. For an L-shaped triple T with n strip
columns, the core formula is

```math
G_T(q,t)=\pm\,q^{i}t^{j}\,F_T\,G_{T_n}(q,t,\zeta_T),
```

where $`T_n=(\delta_{n-1},(2,1^{n-2});\delta_n)`$ is the core, $F_T$ is
the exterior factor and $`G_{T_n}(q,t,\zeta)`$ is the equivariant
Macdonald coefficient of the core for the torus of $Y_n$ times the
plane torus. Items 3 and 4 of the plan in the note were assigned to
Codex (A041) and Devin (A042) in the coordination log and taken back
by Claude at Ryan's request (A044).

- **Branch.** `claude/equivariant-core` (PR 49), from commit 305e465 of
  `claude/equivariant-macdonald` (PR 48). The construction of the
  grading continues on `claude/core-grading`, from 7e243b5 of
  `claude/equivariant-core`.
- **Files owned.** `StanleyConj/Hook21CoreObserver.lean`,
  `StanleyConj/Hook21CoreFormula.lean`, this folder, and the changes to
  §6.3 and §7 of the equivariant Macdonald note, to item 9 of
  `checks/check_core_formula_c2.py` and to the guide's section on the
  equivariant Macdonald coefficient. On `claude/core-grading` also
  `StanleyConj/GenGrMaps.lean` and `StanleyConj/Hook21CoreChain.lean`.

## Completed

- **Plane weights of the linear equations.** At $T_n$ the tangent space of
  the union correspondence is cut out of the tangent space of the product
  of the three Hilbert schemes by n − 1 linear equations, of plane weights
  (1, 0) and (0, m) for m = 1, …, n − 2. Corollary 6.3 (ii) of
  `union_correspondence_note.tex` (version of 7 December 2026) proves this
  from the staircase theorem. Lean records the weights as
  `UnionCorr.StairTC.stairEq`. Item 9 of
  `checks/check_core_formula_c2.py` computes them from the equations of
  the union correspondence for C = 2, …, 8 and asserts the result.
- **The observer characters** (proved, no admissions).
  `UnionCorr.Zeta.zetaHom_tt_zero_sub`: $`\zeta_T(\chi_r)=(0,-(v_0+r))`$
  for $`\chi_r=t_{00}-\varepsilon_1-(r+1)\varepsilon_2`$.
  `UnionCorr.Zeta.neg_chi_zeta_eq_lW`: $`\zeta_T(-\chi_r)`$ is the weight
  of the lower hook of the observer box $b_r$.
  `UnionCorr.Zeta.obsChar_zeta_eq`: the Euler product of the linear
  equations at $\zeta_T$ is $O_T$ up to a signed monomial.
- **The core formula from an explicit hypothesis.**
  `UnionCorr.Zeta.IsCoreGrading n D` says that a grading D of tangent
  coordinates of $T_n$ by the lattice `CoreL n` restricts to the physical
  weights through `coreSpec (stairHom n)`, and that the K-polynomial of
  the cone for D is the Euler product of `coreEqWeights n` times
  $`\mathcal K(\mathrm{TC}_0Y_n)`$ for `StairTC.wYR n`.
  `UnionCorr.Zeta.CoreEquivariantK n` says that such a grading exists.
  Under `IsCoreGrading`, `UnionCorr.Zeta.evalEquivariantMacPair_core`
  proves the formula below with no admissions, and
  `UnionCorr.Zeta.coreFormula` proves the core formula. `coreFormula`
  depends on the nested-pairs input and the two Haiman inputs, through
  `kMacLink`.

```math
G_{T_n}(q,t,\varphi)=K_{T_n}\,O(\varphi)\,\mathcal K(\mathcal P_n)(\varphi)
```

Here φ is any specialization of the torus of $Y_n$ with no total-degree
part, extended by the identity on the plane torus, $K_{T_n}$ is the
signed monomial of Claim K for the core and $O(\varphi)$ is the Euler
product of the linear equations.

- **Step 1 of the plan below: the isomorphism at the core** (branch
  `claude/core-grading`, staged, not committed). `UnionCorr.GrMaps`
  (`GenGrMaps.lean`, a general module) records a pair of graded algebra
  maps between two cone rings that are inverse to each other modulo the
  ideals. Unlike isomorphisms of quotients, such pairs extend directly by
  free variables (`GrMaps.sumFree`) and compose directly (`GrMaps.trans`).
  `UnionCorr.Zeta.stripHom_core` proves that at the core the strip
  characters `KTT.stripHom` equal `stairHom n`.
  `UnionCorr.Zeta.coreChain` composes `TangentCoordinates.cone_equiv`,
  `WGA.windowGermTCw`, `KTT.hookModel` and `schurTCw` at $T_n$, n = m + 3.
  It gives graded maps between $`\mathbb C[V\oplus S]/I^{e}`$ and
  $`\mathbb C[Y\oplus F]/J^{e}`$ for the weights `StairTC.wYT n` on Y and
  weights of total degree 1 on F. `#print axioms` shows `sorryAx`, and
  `#sorry_deps` names only
  `WGA.gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_pairs_in_charts_irreducible_holds`,
  the nested-pairs input of the window germ theorem.

## Verification (17 December 2026)

- `lake build StanleyConj` passed (10999 jobs).
- `LEAN_PATH=… REPLAY_MODULE=StanleyConj.Hook21CoreObserver lean -j1 scripts/Replay.lean`
  and the same for `StanleyConj.Hook21CoreFormula` exited with 0.
- `bash tools/check_layers.sh`: 216 family files, 633 general files,
  0 offending imports.
- `python3 scripts/sorry_report.py --strict`: 18 declarations, unchanged.
- `lake env lean scripts/Highlights.lean` agreed with
  `scripts/highlights.expected`.
- `#print axioms` and `#sorry_deps`, as recorded in §7 of the note.
- `sage -python -B checks/check_core_formula_c2.py` passed (Sage 10.9,
  1 min 50 s); the log is `checks/check_core_formula_c2.log`.

Checks of step 1 (17 December 2026, branch `claude/core-grading`):
`lake build StanleyConj` passed (11001 jobs); the kernel replay of
`StanleyConj.GenGrMaps` and `StanleyConj.Hook21CoreChain` exited with 0;
`bash tools/check_layers.sh` reported 217 family files, 634 general files
and 0 offending imports; `python3 scripts/sorry_report.py --strict`
reported 18 declarations, unchanged; the highlights output agreed with
`scripts/highlights.expected`.

## Blocker

`CoreEquivariantK n` is not proved. Proving it means constructing tangent
coordinates of $T_n$ in which the torus of $Y_n$ acts diagonally.

The chain `WGA.windowGermTCw`, `KTT.hookModel`, `schurTCw` does not give
this directly. At $T_n$ (where $\varrho=0$) it gives a graded isomorphism

```math
\mathbb C[V\oplus S]/I^{e}\;\cong\;\mathbb C[Y\oplus F]/J^{e},
```

equivariant for the plane weights and the total degree, with free
coordinates on both sides. Here V is the tangent space of the product of
the three Hilbert schemes, with the coordinates of `A.Coord` and the cone
ideal I = `A.coneIdeal`. S is the space of the $n^2$ coordinates of
$`\mathfrak{gl}_S`$ from the window germ theorem. Y is the space of the
coordinates `YCoord n`, and J = `tangentConeIdeal (Yideal n)`. F is a
space of free coordinates. The superscript e denotes the extension to the
larger polynomial ring. The torus of $Y_n$ acts on the right-hand side,
but an isomorphism of this form need not take V to a subspace that this
torus preserves. The free factors have to be cancelled first.

## Next step: constructing the grading (plan of 17 December 2026)

1. **The isomorphism at the core** (Claude; done as `coreChain`, above). Compose the chain at $T_n$
   with the presentation of A, as in the proof of `MacK.kClassStrip`. The
   weights of the coordinates of Y are `stairHom n ∘ wY`. At $T_n$ the
   strip columns are n − 1 − i, so `KTT.stripHom` equals `stairHom n`.
2. **Coordinates** (Claude). J contains no linear form for n ≥ 3
   (`UnionCorr.Zeta.tcYNoLinear`). So $`(V\oplus S)^{*}`$ has a basis consisting of
   a basis E of the n − 1 linear forms in I and of lifts $u_y$, $u_f$ of
   the preimages of the coordinates of Y and F. In this basis
   $`I^{e}=(E)+J(u_Y)^{e}`$.
3. **Cancelling the free factors.** Each derivative $`\partial/\partial s`$,
   s ∈ S, maps $I^e$ into itself. In the new basis it is the derivative
   along a direction with no component in E, because $I^e$ contains no
   constant, and with its component in Y in the lineality space Λ(J), the
   directions whose derivative maps J into J. Two general lemmas, task
   A046 for DeepSeek (`coordination/A046_GenLineality.lean`), give the
   rest. First, Λ(J) is spanned by weight vectors of the torus of $Y_n$.
   For n ≥ 3 the coordinates of Y have pairwise distinct weights for this
   torus: the coefficients of β in `wY` are 0 on $A_{ij}$, 1 on $B_{ji}$,
   n − 1 on $B_p$ and 2 − n on $a_p$, and within each group the weights
   differ. So Λ(J) is spanned by coordinate vectors, $`Y=Y_0\sqcup Y_1`$,
   and no change of coordinates of Y is needed. Second, J is extended
   from an ideal $J_0$ in the coordinates $Y_0$.
   Restricting to V × 0 then gives $`I=(E)+J_0(z)^{e}`$ with
   $`z=u_{Y_0}|_V`$. The forms z are linearly independent modulo E,
   because a dependence would give a nonzero linear form in the
   coordinates of S alone that all the derivatives $`\partial/\partial s`$
   annihilate.
4. **The grading** (Claude). The coordinates z get the characters
   `coreEmbed n (wYR n y)`. E gets `coreEqWeights n`, which needs the plane
   weights of E to be `StairTC.stairEq n`. These weights follow from the
   character of the degree-1 part under the isomorphism of step 1 and the
   balance of characters used in `MacK.kClassStrip`. The remaining
   coordinates get `corePlane` of their plane weights. Homogeneity comes
   from `StairTC.TCY_homogeneous_wYR`, and the physical restriction holds
   by step 1.
5. **The K-polynomial** (Claude). The ideal (E) + $J_0^e$ has K-polynomial
   $`\prod_{w\in E}(1-e^{w})\,\mathcal K(J_0)`$. Free coordinates do not
   change the K-polynomial (`StairTC.kPoly_map_rename_inl`), so
   $`\mathcal K(J_0)=\mathcal K(J)`$. A change of coordinates of Y by
   weight vectors does not change $`\mathcal K(J)`$ either.
