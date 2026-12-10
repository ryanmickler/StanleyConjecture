import StanleyConj.MacStanleySums
import StanleyConj.S6MacStanleySumsData
import StanleyConj.S6StanleySums

/-!
# Macdonald Stanley sums at `C = 2`

This file states the Macdonald Stanley sums at the triple `T₂` of `C = 2`. They are the 27-term sum
of `wall_factorization_2.tex` (`C2PaperSum`), the twelve 26-term sums found by computation
(`C2ChamberSums`), and the Macdonald expansion over the frame torus of the limit of `Yideal 3`
(`C2MacChamber0`, `C2MacNoExpansion`). The identities are `Prop`s and are not proved in Lean.

**Sources.** Both are ours and unpublished.
* `wall_factorization_2.tex` (`stanley/hidden_structure_2/`, line numbers of the version of
  9 December 2026): Example `ex:C2` (l. 5786), Definition `def:fulldiagram` (l. 5616), Lemma
  `lem:fullweights` (l. 5648), Proposition `prop:fullinvariant` (l. 5694), Lemma `lem:stairembed`
  (l. 1066), Definition `def:hooklattice` (l. 1165).
* `macdonald_stanley_sums_lean_brief.md` (an uncommitted file in the worktree `blissful-wu-bcf352`,
  version of 9 December 2026): Part 1, statement 8, and Part 2 (a), (c).

The triple is `T₂ = ((2,1), (2,1); (3,2,1))`, the staircase triple of `C = 2`, with the twelve cells
of `μ`, `ν`, `λ` (`DiagC2`). The data are generated (`S6MacStanleySumsData.lean`, by
`tools/gen_c2_stanley_data.py`).

**The box map** (`c2BoxCellList`, `c2LatticeCellList`, from Lemma `lem:stairembed` and Definition
`def:hooklattice` at `C = 2`). The core boxes of `T₂` in `λ` are `c_00 = (2, 0)`, `c_10 = (1, 0)`,
`c_11 = (1, 1)`, `c_20 = (0, 0)`, `c_21 = (0, 1)` and `c_22 = (0, 2)`. In `μ` they are
`a_10 = (1, 0)`, `a_20 = (0, 0)` and `a_21 = (0, 1)`. In `ν` they are the pivot `p = (0, 0)`,
`b_* = (0, 1)` and `b_0 = (1, 0)` (cells 0-indexed). The lattice box `(i, j)` is `b_0` for
`(0, 0)`, `c_ij` for `i ≥ j`, and `a_ji` for `i < j`. The observers `c_00` (a box of `λ`) and `b_*`
(a box of `ν`) both have arm and leg `0`. The ten boxes of the frame of `S6StanleySums.lean` (key
`upper` of `chamber_fan_c2.json`) are the pivot (coordinates `a_p`, `b_p`) and the nine lattice
boxes (coordinates `A_ij`, `B_ji`). The generator checks that each has the hook length of key
`hook_lengths` of `chamber_kpoly_c2.json`.

**Definitions.**
* `fullDiag S A`: the diagram `D(S, A)` of Definition `def:fulldiagram`. The lattice boxes of `λ`
  and `μ` in `S` and the observers `c_00` and `b_*` have the state `U`. The box `b_0` has `L` if
  `(0,0) ∈ S` and `U` otherwise. The pivot has `A`, and every other box has `L`.
* `frameDiag w`: the diagram of a frame word `w`, a state for each of the ten boxes of the frame
  (`U` when `u_b` vanishes). The cell of a box of `μ` or `ν` has the state of the box, the cell of
  a box of `λ` the opposite state, and the observers have `U`. Then `[D] = (1 - q)(1 - t) [D]₁₀`
  with `[D]₁₀` the product of the hooks of the ten boxes, and `wt(D) = n_L - 5` with `n_L` the
  number of `L` in `w` (`weight_frameDiag`).
* `phiPaper`, the coefficients of Example `ex:C2`, and `chamberCoeff j`, the 26 coefficients of the
  chamber without an edge number `j`.

**Statements.**
* `C2PaperSum` (Example `ex:C2`), proved in the paper from `thm:main` and `prop:twoterm`, not in
  Lean. Proved here on the data: the counts of its coefficients (`c2PaperTermList_codes`), the 27
  diagrams are different (`c2PaperDiagrams_nodup`), and their weights are those of the paper
  (`fullDiag_weights`).
* `C2ChamberSums` (`macdonald_stanley_sums_lean_brief.md`, Part 2 (a)): computed, not proved. Proved
  here on the data: the 26 diagrams of each chamber are different (`chamberTerms_nodup`), and
  `weight_frameDiag`.
* `C2MacChamber0`, `C2MacNoExpansion` (`macdonald_stanley_sums_lean_brief.md`, Part 2 (c)):
  computed, not proved.
-/

open MvPolynomial SymFun StanleyDiagram HookState

namespace MacStanleySums

namespace C2

open UnionCorr

noncomputable section

/-- `1`. -/
def lpOne : SLaurent := Finsupp.single 0 1

/-- `-(s + s⁻¹)`. -/
def lpMinusTwo : SLaurent := -(Finsupp.single 1 1 + Finsupp.single (-1) 1)

/-- `s² + 4 + s⁻²`. -/
def lpPaper0 : SLaurent := Finsupp.single 2 1 + Finsupp.single 0 4 + Finsupp.single (-2) 1

/-- `s² + 5 + s⁻²`. -/
def lpChamber0 : SLaurent := Finsupp.single 2 1 + Finsupp.single 0 5 + Finsupp.single (-2) 1

/-- The coefficient of a code of `c2PaperTermList`: `0 ↦ s² + 4 + s⁻²`, `1 ↦ -(s + s⁻¹)`,
`2 ↦ 1`. -/
def lpCode : ℕ → SLaurent
  | 0 => lpPaper0
  | 1 => lpMinusTwo
  | 2 => lpOne
  | _ => 0

/-- The Stanley diagrams of `T₂ = ((2,1), (2,1); (3,2,1))`; `stair 2 = (2,1)`, `stair 3 = (3,2,1)`. -/
abbrev DiagC2 := StanleyDiagram (stair 2) (stair 2) (stair 3)

/-- The diagram with the state `f k c` at the cell `c` of `μ` (`k = 0`), `ν` (`k = 1`) and `λ`
(`k = 2`). -/
def diagOf (f : Fin 3 → ℕ × ℕ → HookState) : DiagC2 :=
  (fun c => f 0 c.1, fun c => f 1 c.1, fun c => f 2 c.1)

/-- The lattice box of a cell, if the cell is the cell of a lattice box. -/
def latticeBoxOf (kc : Fin 3 × (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  (c2LatticeCellList.find? fun p => p.2 = kc).map Prod.fst

/-- The state of the cell `c` of the partition `k` in `D(S, A)` (Definition `def:fulldiagram`). -/
def fullState (S : List (ℕ × ℕ)) (A : HookState) (k : Fin 3) (c : ℕ × ℕ) : HookState :=
  if (k, c) = c2PivotCell then A
  else match latticeBoxOf (k, c) with
    | some ij => if ij = (0, 0) then (if (0, 0) ∈ S then L else U) else (if ij ∈ S then U else L)
    | none => U

/-- **The diagram `D(S, A)` of Definition `def:fulldiagram`** (wall_factorization_2.tex, l. 5616).
The lattice boxes of `λ` and `μ` in `S` and the observers `c_00` and `b_*` have the state `U`. The
box `b_0` has `L` if `(0,0) ∈ S` and `U` otherwise. The pivot `p` has `A`, and every other box has
`L`. `Full(𝒟) = D(𝒟, L)`, `P_U = D(∅, U)`, `P_L = D(∅, L)`. -/
def fullDiag (S : List (ℕ × ℕ)) (A : HookState) : DiagC2 := diagOf (fullState S A)

/-- The state of the cell `c` of the partition `k` in the diagram of the frame word `w`. -/
def frameState (w : List HookState) (k : Fin 3) (c : ℕ × ℕ) : HookState :=
  match (c2BoxCellList.zip w).lookup (k, c) with
  | some s => if k = 2 then s.flip else s
  | none => U

/-- **The diagram of a frame word** `w` (ten states, one for each box of the frame in the order of
key `upper`, with `U` when `u_b` vanishes): a cell of `μ` or `ν` has the state of its box, a cell of
`λ` the opposite state, and the observers `c_00`, `b_*` have `U`. -/
def frameDiag (w : List HookState) : DiagC2 := diagOf (frameState w)

/-! ## The 27-term sum of the paper (`ex:C2`) -/

/-- **The coefficients of Example `ex:C2`** (wall_factorization_2.tex, l. 5786), generated by
Definition `def:fulldiagram` from the 27 terms of `c2PaperTermList`: the 25 admissible lattice
diagrams `𝒟` with `Full(𝒟) = D(𝒟, L)`, and `P_U = D(∅, U)`, `P_L = D(∅, L)`. The coefficient of
`Full(𝒟)` is read from the table of the example by `(e, |ρ|)`. `P_U` has `1` and `P_L` has
`-(s + s⁻¹)` (Proposition `prop:fullinvariant` at `Z = -(κ³ + κ²)`). -/
def phiPaper (D : DiagC2) : SLaurent :=
  (c2PaperTermList.map fun t => if D = fullDiag t.1 t.2.1 then lpCode t.2.2 else 0).sum

/-- **The counts of Example `ex:C2`** (proved here, on the data): one coefficient `s² + 4 + s⁻²`,
ten `-(s + s⁻¹)`, sixteen `1`. -/
theorem c2PaperTermList_codes :
    (c2PaperTermList.map fun t => t.2.2).count 0 = 1 ∧
      (c2PaperTermList.map fun t => t.2.2).count 1 = 10 ∧
        (c2PaperTermList.map fun t => t.2.2).count 2 = 16 := by
  decide

/-- **The 27 diagrams `D(S, A)` of Example `ex:C2` are different** (proved here, by `decide`). -/
theorem c2PaperDiagrams_nodup : (c2PaperTermList.map fun t => fullDiag t.1 t.2.1).Nodup := by
  decide

/-- **The weights of the 27 diagrams** (proved here, by `decide`), in the order of
`c2PaperTermList`. They are the weights `m + ℓ - u - 1 - [A = U]` of Lemma `lem:fullweights`
(l. 5648). By rows of the table of Example `ex:C2` they are `2` for `(e, |ρ|) = (0, 0)`, `1, 1, 1`
for `(0, 1)`, `0, 0, 0` for `(0, 2)`, `1, 1, 1, 3, 3, 3` for `(1, 0)`, `0, 0, 0, 2, 2, 2` for
`(1, 1)`, `0, 0, 2, 2, 4, 4` for `(2, 0)`, `-2` for `P_U` and `-1` for `P_L`, the column `wt` of
the table. -/
theorem fullDiag_weights :
    c2PaperTermList.map (fun t => weight (fullDiag t.1 t.2.1)) =
      [2, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 3, 2, 3, 2, 0, 2, 0, 2, 4, 4, -2, -1] := by
  decide

/-- **The 27-term Macdonald Stanley sum of the paper at `C = 2`** (wall_factorization_2.tex,
Example `ex:C2`, l. 5786, and Proposition `prop:fullinvariant`, l. 5694, at `n = 3`): `phiPaper`
represents `G_T` at `T₂`. Status: proved in the paper (from `thm:main` and `prop:twoterm`), checked
as an identity of rational functions in `s` and `q`
(`chamber_kpoly_c2_check.py`, part (5)), not proved in Lean. -/
def C2PaperSum : Prop :=
  ∀ Q : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT Q → MacRepresents Q phiPaper

/-! ## The twelve 26-term sums -/

/-- The frame word `w` with the boxes in `B` flipped. -/
def flipWord (w : List HookState) (B : List ℕ) : List HookState :=
  w.mapIdx fun b s => if b ∈ B then s.flip else s

/-- The frame word of the attracting diagram `X₀` of the chamber without an edge number `j` (data;
the attracting diagram is defined in the docstring of `c2Rep` in `S6StanleySums.lean`). -/
def chamberX0 (j : Fin 12) : List HookState := c2ChamberX0List.getD j []

/-- The fifteen edges of the chamber number `j` (data). -/
def chamberEdges (j : Fin 12) : List (ℕ × ℕ) := c2ChamberEdgeList.getD j []

/-- **The 26 diagrams of the chamber number `j` with their coefficients** `(-1)^d φ_d(s)`. The
attracting diagram `X₀ = frameDiag (chamberX0 j)` has `φ_0 = s² + 5 + s⁻²`. For each of the ten boxes
`b`, the diagram `X₀` with the box `b` flipped has `-φ_1 = -(s + s⁻¹)`. For each of the fifteen
edges `{a, b}`, the diagram `X₀` with the boxes `a` and `b` flipped has `φ_2 = 1`. -/
def chamberTerms (j : Fin 12) : List (DiagC2 × SLaurent) :=
  [(frameDiag (chamberX0 j), lpChamber0)] ++
    (List.range 10).map (fun b => (frameDiag (flipWord (chamberX0 j) [b]), lpMinusTwo)) ++
    (chamberEdges j).map fun e => (frameDiag (flipWord (chamberX0 j) [e.1, e.2]), lpOne)

/-- The coefficient of the diagram `D` in the sum of the chamber number `j`. -/
def chamberCoeff (j : Fin 12) (D : DiagC2) : SLaurent :=
  ((chamberTerms j).map fun p => if D = p.1 then p.2 else 0).sum

/-- **The 26 diagrams of each chamber are different** (proved here, by `decide`). -/
theorem chamberTerms_nodup : ∀ j, ((chamberTerms j).map Prod.fst).Nodup := by
  decide

set_option maxRecDepth 100000 in
/-- **The weight of the diagram of a frame word** (proved here, by `decide` over the `2^10` words):
`wt(frameDiag w) = n_L - 5`, with `n_L` the number of `L` in `w`. -/
theorem weight_frameDiag :
    ∀ w : Fin 10 → HookState, weight (frameDiag (List.ofFn w)) = ((List.ofFn w).count L : ℤ) - 5 := by
  decide

/-- **The twelve 26-term sums at `C = 2`** (`macdonald_stanley_sums_lean_brief.md`, Part 2 (a),
computed, not in `wall_factorization_2.tex`).
For each of the twelve chambers without an edge (the orbit of the representative
chamber of `S6StanleySums.lean` under `geomWeylGroup`),
`G_T = Σ_D (-1)^{d(D)} φ_{d(D)}(s) s^{-wt(D)} [D]` over the 26 diagrams of `chamberTerms j`
(different by `chamberTerms_nodup`), with `φ_0 = s² + 5 + s⁻²`, `φ_1 = s + s⁻¹`, `φ_2 = 1`
and `d(D)` the number of boxes in which `D` differs from the attracting diagram. With
`[D] = (1 - q)(1 - t) [D]₁₀` and `wt(D) = n_L - 5` (`weight_frameDiag`) this is the identity of
`macdonald_stanley_sums_lean_brief.md`. Status: computed (exact identity of rational functions in
`s`, `q` for all twelve chambers, `chamber_kpoly_c2_check.py`, part (4)), not proved, and computed
by one script only. -/
def C2ChamberSums : Prop :=
  ∀ j, ∀ Q : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT Q → MacRepresents Q (chamberCoeff j)

end

end C2

end MacStanleySums

/-! ## The frame torus at `C = 2` -/

namespace UnionCorr

namespace FrameSums.C2

open MacStanleySums.C2 HookState

noncomputable section

/-- The coordinate `u_b` of the box `b` of the frame. -/
def c2BoxU (b : ℕ) : YCoord 3 := c2UpperList.getD b .ap

/-- The coordinates `u_b` of the boxes with `U` in a frame word. -/
def wordUpperSet (w : List HookState) : Finset (YCoord 3) :=
  (((List.range 10).filter fun b => w.getD b L = U).map c2BoxU).toFinset

/-- The monomial `m = Σ_{b ∈ shift_boxes} T_b` (key `shift_boxes`). Key `power_of_c_taken_out` is
`0`, so `m` has no power of `c`. -/
def c2ShiftMono : Option (YCoord 3) →₀ ℤ :=
  (c2ShiftBoxList.map fun b => Finsupp.single (some (c2BoxU b)) 1).sum

/-- A Laurent polynomial in `c` from the pairs `(exponent, coefficient)`. -/
def cLaurentOfList (l : List (ℤ × ℤ)) : ℤ →₀ ℤ := (l.map fun p => Finsupp.single p.1 p.2).sum

/-- **The coefficients `ψ_A` of the chamber without an edge** (key `expansion` of orbit 5 of
`chamber_kpoly_c2.json`): `A` is the set of the coordinates `u_b` with `U` in the word of a term. -/
def psi0 (A : Finset (YCoord 3)) : ℤ →₀ ℤ :=
  (c2Psi0List.map fun p => if A = wordUpperSet p.1 then cLaurentOfList p.2 else 0).sum

/-- **The Macdonald expansion of the limit of the chamber without an edge**
(`macdonald_stanley_sums_lean_brief.md`, Part 2 (c)).
For every frame weight `ω` with the type `t0` that satisfies the criterion, the limit of `Yideal 3`
has the Macdonald expansion with `m = c2ShiftMono` (the boxes whose coordinate `complE u_b`
vanishes on the attracting diagram `X`) and `ψ = psi0`. It has exactly 26 nonzero coefficients,
and `ψ_A = -c⁶ (-1)^d φ_d(s) s^{-(n_L - 5)}` at `c = s⁻²`, with `d` the number of boxes in which `A`
differs from `X`, `n_L = |upper \ A|`, and `φ_d` as in `C2ChamberSums`. This formula was checked by
the generator and by `chamber_kpoly_c2_check.py`, part (1), and is not stated in Lean. Status:
computed (`positivity_chamber_kpoly_c2.py`), not proved. -/
def C2MacChamber0 : Prop :=
  ∀ ω, IsFrameWeight frame2 ω → GenericCrit ω → chamberType ω = t0 →
    IsMacExpansion frame2 (limit ω (Yideal 3)) c2ShiftMono psi0

/-- **No Macdonald expansion for the other five types**
(`macdonald_stanley_sums_lean_brief.md`, Part 2 (c)): for a frame weight in a chamber with at least
one edge, the limit of `Yideal 3` has no Macdonald expansion. For 3 to 7 of the ten boxes the
character `T_b` occurs in `𝒦_frame` with three different exponents (`chamber_kpoly_c2.json`, key
`boxes_with_three_exponents`). Status: computed, not proved. -/
def C2MacNoExpansion : Prop :=
  ∀ ω, IsFrameWeight frame2 ω → GenericCrit ω → (chamberType ω).2.2 ≠ ∅ →
    ¬ ∃ (m : Option (YCoord 3) →₀ ℤ) (ψ : Finset (YCoord 3) → ℤ →₀ ℤ),
      IsMacExpansion frame2 (limit ω (Yideal 3)) m ψ

end

end FrameSums.C2

end UnionCorr
