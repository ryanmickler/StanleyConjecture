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

- **Branch.** `claude/equivariant-core`, from commit 305e465 of
  `claude/equivariant-macdonald` (PR 48).
- **Files owned.** `StanleyConj/Hook21CoreObserver.lean`,
  `StanleyConj/Hook21CoreFormula.lean`, this folder, and the changes to
  §6.3 and §7 of the equivariant Macdonald note, to item 9 of
  `checks/check_core_formula_c2.py` and to the guide's section on the
  equivariant Macdonald coefficient.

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

## Blocker

`CoreEquivariantK n` is not proved. Proving it means constructing tangent
coordinates of $T_n$ in which the torus of $Y_n$ acts diagonally.

## Next step: constructing the grading

1. Take the isomorphism of tangent cones at $T_n$ from the chain
   `WGA.windowGermTCw`, `KTT.hookModel`, `schurTCw`, which applies at
   $T_n$ as at every L-shaped triple (here $\varrho=0$). It identifies
   the tangent cone of the core with $`\mathrm{TC}_0Y_n`$ times an affine
   space, equivariantly for the plane weights and the total degree. The
   staircase theorem `GermStaircase` gives the same identification but is
   a hypothesis in Lean, so the chain is preferred. The Lean form of this
   step at $T_n$ still has to be extracted from the proof of
   `MacK.kClassStrip`.
2. Both rings are generated in degree 1 and the isomorphism preserves
   the total degree, so it comes from a linear isomorphism of the
   degree-1 parts. The ideal of $`\mathrm{TC}_0Y_n`$ contains no linear
   form: the Zariski tangent space of $Y_n$ at 0 is the whole space
   (proof of Corollary 6.3 (ii) of the union correspondence note).
3. Choose coordinates `YCoord n ⊕ Fin (n - 1) ⊕ Fin (n - 1)` of the
   tangent space of the product: linear forms lifting the model
   coordinates of $Y_n$ and of the affine factor, and n − 1 linear
   equations of the tangent space of the union. Compose the
   presentation of an existing `TangentCoordinates` with this change of
   coordinates to obtain a new `TangentCoordinates`.
4. Show that its cone ideal is the extension of the ideal of
   $`\mathrm{TC}_0Y_n`$ plus the ideal generated by the n − 1 equation
   coordinates.
5. Grade the coordinates by `coreEmbed n (wYR n c)`, by
   `corePlane (stairL n i)` on the affine factor and by
   `coreEqWeights n` on the equations. Homogeneity follows from
   `TCY_homogeneous_wYR`. The physical restriction needs the plane
   weights of the coordinates, which are the weights `StairTC.wW n` and
   `StairTC.stairEq n` with the total degree.
6. Compute the K-polynomial: free coordinates leave it unchanged
   (`kPoly_map_rename_inl`), and each equation coordinate multiplies it by
   $`1-e^{w}`$. A lemma for the second fact may be needed. The proof of
   `TangentSpaceKPoly` uses the same computation for the tangent space of
   a chart.

Steps 2 to 4 are the main Lean work.
