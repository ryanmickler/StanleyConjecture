import StanleyConj.Conjectures
import StanleyConj.Inversion
import StanleyConj.MaximalFilling

/-!
# Checks of the conventions on small cases

This file checks the conventions of the library (arm, leg, sizes, `h_1`, `h_2`) on small cases. The
`native_decide` checks evaluate the definitions by compiled code. They are not part of the
statements.

**Sources.** R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math.
77 (1989), pp. 113–114, for the example `exStanleyLam`, `exStanleyMu`, `exStanleyNu`, as quoted by
R. Mickler, *The Stanley conjecture revisited*, arXiv:2401.01582v3 (label `ex:stanleytableau`).
-/

open YoungDiagram SymFun

/-- The partition `(3, 1)`. -/
def ex31 : YoungDiagram := ofRowLens [3, 1] (by decide)

/-- The partition `(2, 1, 1)`. -/
def ex211 : YoungDiagram := ofRowLens [2, 1, 1] (by decide)

-- `(3, 1)` has size `4` and length `2`.
example : ex31.size = 4 := by native_decide
example : ex31.length = 2 := by native_decide

-- In `(3, 1)` the cell `(0, 0)` has arm `2` and leg `1`; the cell `(0, 1)` has arm `1` and
-- leg `0`; the cell `(1, 0)` has arm `0` and leg `0`.
example : ex31.arm (0, 0) = 2 ∧ ex31.leg (0, 0) = 1 := by native_decide
example : ex31.arm (0, 1) = 1 ∧ ex31.leg (0, 1) = 0 := by native_decide
example : ex31.arm (1, 0) = 0 ∧ ex31.leg (1, 0) = 0 := by native_decide

-- In `(2, 1, 1)` the cell `(0, 0)` has arm `1` and leg `2`.
example : ex211.arm (0, 0) = 1 ∧ ex211.leg (0, 0) = 2 := by native_decide

-- `n((3,1)) = 1` and `n((3,1)') = n((2,1,1)) = 0 · 2 + 1 · 1 + 2 · 1 = 3`, the sum of the arms
-- `2 + 1 + 0 + 0` of `(3,1)`. So `κ_{(3,1)} = q^{-3} t^{-5}`.
example : ex31.legSum = 1 ∧ ex31.transpose.legSum = 3 := by native_decide
example : ex31.transpose.cells = ex211.cells := by native_decide

-- The Jack hooks of the cell `(0, 0)` of `(3, 1)` at `α = 2`:
-- upper `l + (a + 1) α = 1 + 3 · 2 = 7`, lower `l + 1 + a α = 2 + 2 · 2 = 6`.
example : jackUpper (2 : ℚ) ex31 (0, 0) = 7 := by
  have ha : ex31.arm (0, 0) = 2 := by native_decide
  have hl : ex31.leg (0, 0) = 1 := by native_decide
  simp only [jackUpper, ha, hl]
  norm_num

example : jackLower (2 : ℚ) ex31 (0, 0) = 6 := by
  have ha : ex31.arm (0, 0) = 2 := by native_decide
  have hl : ex31.leg (0, 0) = 1 := by native_decide
  simp only [jackLower, ha, hl]
  norm_num

/-- The complete homogeneous symmetric function `h_1` equals the power sum `p_1`. -/
theorem hFun_one {F : Type*} [Field F] : (hFun 1 : SymFun F) = p 1 := by
  rw [hFun]
  simp [hFun]
  rfl

/-- `h_2 = (p_1^2 + p_2) / 2`. -/
theorem hFun_two {F : Type*} [Field F] :
    (hFun 2 : SymFun F) = (2 : F)⁻¹ • (p 1 * p 1 + p 2) := by
  rw [hFun]
  simp [Fin.sum_univ_two, hFun_one, hFun]
  rfl

/-! Stanley's example on pp. 113–114: `λ = (7,6,6,6,5,4,2,1,1)`, `μ = (7,5,5,3,3,2,2)`,
`ν = (5,4,2)`. Mickler, arXiv:2401.01582v3, lists `c = (2,0,1,3,2,3,0)` and
`r = (0,1,2,3,2,3,0,1,2)`. -/

/-- `λ = (7,6,6,6,5,4,2,1,1)`. -/
def exStanleyLam : YoungDiagram := ofRowLens [7, 6, 6, 6, 5, 4, 2, 1, 1] (by decide)

/-- `μ = (7,5,5,3,3,2,2)`. -/
def exStanleyMu : YoungDiagram := ofRowLens [7, 5, 5, 3, 3, 2, 2] (by decide)

/-- `ν = (5,4,2)`. -/
def exStanleyNu : YoungDiagram := ofRowLens [5, 4, 2] (by decide)

example : (List.range 7).map (colDiff exStanleyLam exStanleyMu) = [2, 0, 1, 3, 2, 3, 0] := by
  native_decide

example : (List.range 9).map (rowMax exStanleyLam exStanleyMu) =
    [0, 1, 2, 3, 2, 3, 0, 1, 2] := by
  native_decide

-- `ν_{k+1}` is the number of columns of `λ/μ` of length greater than `k`, for `k = 0, …, 3`.
example : ∀ k ∈ List.range 4, exStanleyNu.rowLen k =
    ((Finset.range (exStanleyLam.rowLen 0)).filter
      fun j => k < colDiff exStanleyLam exStanleyMu j).card := by
  native_decide

-- The states of the cells of `λ` in rows `0` and `3`. Stanley's Figure 8 shows the opposite
-- letters (`L U L L L L U` and `U U U L U L`), since a cell of `λ` takes the hook of the
-- opposite state.
example : (List.range 7).map (fun j => maxFillState exStanleyLam exStanleyMu (0, j)) =
    [.U, .L, .U, .U, .U, .U, .L] := by
  native_decide

example : (List.range 6).map (fun j => maxFillState exStanleyLam exStanleyMu (3, j)) =
    [.L, .L, .L, .U, .L, .U] := by
  native_decide

-- The states of the cells of `μ` in row `0`: Stanley's Figure 8 shows `U L U U U U L`.
example : (List.range 7).map (fun j => maxFillState exStanleyLam exStanleyMu
    (0 + colDiff exStanleyLam exStanleyMu j, j)) = [.U, .L, .U, .U, .U, .U, .L] := by
  native_decide
