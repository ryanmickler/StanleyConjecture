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
  grading is on `claude/core-grading`, from 7e243b5 of
  `claude/equivariant-core` (local, not pushed).
- **Files owned.** `StanleyConj/Hook21CoreObserver.lean`,
  `StanleyConj/Hook21CoreFormula.lean`, this folder, and the changes to
  §6.3 and §7 of the equivariant Macdonald note, to item 9 of
  `checks/check_core_formula_c2.py` and to the guide's section on the
  equivariant Macdonald coefficient. On `claude/core-grading` also
  `StanleyConj/GenGrMaps.lean`, `StanleyConj/GenConeCoords.lean`,
  `StanleyConj/GenWtCoords.lean`, `StanleyConj/GenKPolyLinear.lean`,
  `StanleyConj/UnionTangentCoordsChange.lean`,
  `StanleyConj/Hook21CoreChain.lean` and
  `StanleyConj/Hook21CoreGrading.lean`.
  `StanleyConj/GenLineality.lean` is DeepSeek's commit 972fc88 of
  `deepseek/lineality`, picked onto this branch as 02a823f, with
  corrected docstrings in f85b981.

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

- **The isomorphism at the core** (branch `claude/core-grading`). `UnionCorr.GrMaps`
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
  weights of total degree 1 on F. Here V is the tangent space of the
  product of the three Hilbert schemes, with the coordinates of
  `A.Coord` and the cone ideal I = `A.coneIdeal`. S is the space of the
  $n^2$ coordinates of $`\mathfrak{gl}_S`$ from the window germ theorem.
  Y is the space of the coordinates `YCoord n`, and
  J = `tangentConeIdeal (Yideal n)`. F is a space of free coordinates,
  and the superscript e denotes the extension to the larger polynomial
  ring. `#print axioms` shows `sorryAx`, and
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

Checks of the construction of the grading (17 December 2026, branch
`claude/core-grading` at f85b981 and the note changes): `lake build
StanleyConj` passed (11007 jobs). The kernel replay with
`scripts/Replay.lean` of `GenGrMaps`, `GenLineality`, `GenConeCoords`,
`GenWtCoords`, `GenKPolyLinear`, `UnionTangentCoordsChange`,
`Hook21CoreChain`, `Hook21CoreGrading` and `Hook21CoreFormula` exited
with 0. `bash tools/check_layers.sh` reported 218 family files, 639
general files and 0 offending imports. `python3 scripts/sorry_report.py
--strict` reported 18 declarations, unchanged. The output of
`scripts/Highlights.lean` agreed with `scripts/highlights.expected`.
`#print axioms` gave propext, Classical.choice and Quot.sound for
`Lineality.eq_map_comap_of_pderiv_mem`, `ConeCoords.pderivSplitting`,
`ConeCoords.exists_split_coords`, `StairTC.kPoly_map_inl_sup_span`,
`StairTC.kPoly_map_rename_subtype` and
`TangentCoordinates.weights_eq_vtWts`. `#sorry_deps` names only the
nested-pairs input for `Zeta.coreChain` and `Zeta.coreEquivariantK`,
and the nested-pairs input and the two Haiman inputs for
`Zeta.coreFormula_exists`.

## The grading (done, 17 December 2026)

`UnionCorr.Zeta.coreEquivariantK` proves `CoreEquivariantK n` for every
n ≥ 3, and `UnionCorr.Zeta.coreFormula_exists` states the core formula
with this grading. §6.3 of the
[equivariant Macdonald note](../../geometric_symmetries/equivariant_macdonald.md#6-the-core-formula)
describes the construction in five steps. The Lean declarations of the
steps are the following.

1. **The isomorphism at the core.** `Zeta.coreChain`, which also gives
   the balance of the weights with the plane weights `Zeta.coreLinWts m`
   of the linear equations (`Zeta.extWeights_core`).
2. **Cancelling the free factors.** `ConeCoords.pderiv_mem_of_freeCoeff_ne`
   shows that the coordinates of $Y_n$ whose images under the maps of
   step 1 involve a free coordinate are directions in which J is
   translation invariant. `ConeCoords.pderivSplitting` (from
   `Lineality.eq_map_comap_of_pderiv_mem`) then extends J from the ideal
   $J_0$ in the other coordinates $Y_0$. `ConeCoords.eq_span_linear_sup`
   writes I as the linear forms of I plus the image of J under the
   coordinate forms, and `ConeCoords.coordForm_linearIndependent`
   proves that the forms of $Y_0$ are independent modulo I.
3. **Coordinates.** `WtCoords.exists_linear_wtBasis` gives a basis of
   weight vectors of the linear forms of I, and
   `ConeCoords.exists_split_coords` extends it with the forms of $Y_0$
   and coordinate vectors to a basis in which
   $`I=J_0(z)^{e}+(E)`$, with E the variables of the linear forms of I
   and z those of the forms of $Y_0$. `TangentCoordinates.changeCoords` moves A to
   these coordinates.
4. **The grading.** `ConeCoords.weights_balance`, the balance of
   `coreChain` and `TangentCoordinates.weights_eq_vtWts` give the
   weights of E. `Zeta.coreEqWeights_map` and `Zeta.coreEqLift` match
   them with `coreEqWeights n`.
5. **The K-polynomial.** `StairTC.kPoly_map_inl_sup_span`,
   `StairTC.kPoly_map_rename_inl`, `StairTC.kPoly_map_rename_subtype`
   and `kPoly_comp`.

## Next step

The effort's goal is reached. A PR of `claude/core-grading` into `main`
(after PR 49) is Ryan's call. When the work merges, the results are
already in §6.3 and §7 of the note and in the guide, and this folder
can be removed.
