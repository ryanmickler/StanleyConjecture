import StanleyConj.HookRibbonSchurEndpoints
import StanleyConj.UnionChartFamily

/-!
# Multiplication in the nodal chart of a hook

Codex, `bdd_hook_germ.md` at `52e4bc7`, §2, (6). We give the columns of
the two multiplication matrices in the monomial chart of `hookShape a b`.
The corner is the common zeroth power of both variables. The two end
columns come from the monic relations and the mixed columns from
`XY = UV`. This works over any commutative ring and includes empty arms
and legs. We use the chart conventions of `UnionChartBasis`.
-/

noncomputable section

namespace SymFun.HookRibbon.Nodal

open UnionCorr
open scoped Matrix

variable {R : Type*} [CommRing R] {a b : ℕ}

/-- Coefficients of the two monic polynomials, in order starting with
the constant coefficient, and the two pivots in (6). -/
structure Data (R : Type*) (a b : ℕ) where
  /-- Coefficients strictly below degree `a` of the monic polynomial in `X`. -/
  P : Fin a → R
  /-- Coefficients strictly below degree `b` of the monic polynomial in `Y`. -/
  Q : Fin b → R
  /-- The coefficient of `Q(Y)` in the second relation. -/
  U : R
  /-- The coefficient of `P(X)` in the third relation. -/
  V : R

/-- The column indexed by the cell of `X^i`, extended by zero outside the hook. -/
def ex (i : ℕ) : Cell (hookShape a b) → R :=
  fun c => if c.val = (0, i) then 1 else 0

/-- The column indexed by the cell of `Y^j`, extended by zero outside the hook. -/
def ey (j : ℕ) : Cell (hookShape a b) → R :=
  fun c => if c.val = (j, 0) then 1 else 0

/-- The horizontal cell of exponent `i`, with row index zero. -/
def cx (b : ℕ) {i : ℕ} (hi : i ≤ a) : Cell (hookShape a b) :=
  ⟨(0,i), by rw [YoungDiagram.mem_cells, mem_hookShape_pair]; exact .inl ⟨rfl,hi⟩⟩

/-- The vertical cell of exponent `j`, with column index zero. -/
def cy (a : ℕ) {j : ℕ} (hj : j ≤ b) : Cell (hookShape a b) :=
  ⟨(j,0), by rw [YoungDiagram.mem_cells, mem_hookShape_pair]; exact .inr ⟨rfl,hj⟩⟩

/-- The horizontal column is the standard basis vector in range. -/
theorem ex_eq (b : ℕ) {i : ℕ} (hi : i ≤ a) :
    ex i = Pi.single (cx b hi) (1 : R) := by
  ext c
  simp [ex, Pi.single_apply, Subtype.ext_iff, cx]

/-- The vertical column is the standard basis vector in range. -/
theorem ey_eq (a : ℕ) {j : ℕ} (hj : j ≤ b) :
    ey j = Pi.single (cy a hj) (1 : R) := by
  ext c
  simp [ey, Pi.single_apply, Subtype.ext_iff, cy]

/-- Each hook cell is on at least one of the axes. -/
theorem cell_cases (c : Cell (hookShape a b)) :
    (∃ i, ∃ hi : i ≤ a, c = cx b hi) ∨ (∃ j, ∃ hj : j ≤ b, c = cy a hj) := by
  rcases c with ⟨⟨j,i⟩,h⟩
  rw [YoungDiagram.mem_cells, mem_hookShape_pair] at h
  rcases h with ⟨rfl,hi⟩ | ⟨rfl,hj⟩
  · exact .inl ⟨_, hi, rfl⟩
  · exact .inr ⟨_, hj, rfl⟩

namespace Data

variable (D : Data R a b)

/-- The coefficient column of `P(X)`. -/
def vecP : Cell (hookShape a b) → R := ex a + ∑ i, D.P i • ex i.val

/-- The coefficient column of `Q(Y)`. -/
def vecQ : Cell (hookShape a b) → R := ey b + ∑ j, D.Q j • ey j.val

/-- The relation for `X^(a+1)` in the proposed basis. -/
def endX : Cell (hookShape a b) → R :=
  -(∑ i, D.P i • ex (i.val+1)) - D.U • D.vecQ

/-- The relation for `Y^(b+1)` in the proposed basis. -/
def endY : Cell (hookShape a b) → R :=
  -(∑ j, D.Q j • ey (j.val+1)) - D.V • D.vecP

/-- Border coordinates of the hook in the chart of `UnionChart`. When
the input power is on the other axis, the formula uses `XY=UV`. -/
def chart (v : ChartVar (hookShape a b)) : R :=
  match v.val.1 with
  | .x => if v.val.2.2.val.1 = 0 then D.endX v.val.2.1 else
      ((D.U * D.V) • ey (v.val.2.2.val.1 - 1)) v.val.2.1
  | .y => if v.val.2.2.val.2 = 0 then D.endY v.val.2.1 else
      ((D.U * D.V) • ex (v.val.2.2.val.2 - 1)) v.val.2.1

/-- Multiplication by the horizontal coordinate in the hook chart. -/
abbrev matX := mulMat (hookShape a b) D.chart .x

/-- Multiplication by the vertical coordinate in the hook chart. -/
abbrev matY := mulMat (hookShape a b) D.chart .y

/-- The horizontal shift before the end of the arm. -/
theorem matX_ex {i : ℕ} (hi : i < a) : D.matX *ᵥ ex i = ex (i+1) := by
  rw [ex_eq b hi.le, ex_eq b hi]
  exact ChartBasis.mulMat_mulVec_single .x _ (cx b hi).property

/-- The vertical shift before the end of the leg. -/
theorem matY_ey {j : ℕ} (hj : j < b) : D.matY *ᵥ ey j = ey (j+1) := by
  rw [ey_eq a hj.le, ey_eq a hj]
  exact ChartBasis.mulMat_mulVec_single .y _ (cy a hj).property

/-- The end of the arm uses the second equation of (6), also when `a = 0`. -/
theorem matX_last : D.matX *ᵥ ex a = D.endX := by
  have h : step .x (0,a) ∉ (hookShape a b).cells := by
    simp [step, YoungDiagram.mem_cells, mem_hookShape_pair]
  rw [ex_eq b le_rfl, Matrix.mulVec_single]
  ext c
  simp [matX, mulMat, cx, h, chart]

/-- The end of the leg uses the third equation of (6), also when `b = 0`. -/
theorem matY_last : D.matY *ᵥ ey b = D.endY := by
  have h : step .y (b,0) ∉ (hookShape a b).cells := by
    simp [step, YoungDiagram.mem_cells, mem_hookShape_pair]
  rw [ey_eq a le_rfl, Matrix.mulVec_single]
  ext c
  simp [matY, mulMat, cy, h, chart]

/-- Multiplication by `X` on a positive power of `Y`. -/
theorem matX_ey {j : ℕ} (hj : j < b) :
    D.matX *ᵥ ey (j+1) = (D.U * D.V) • ey j := by
  have h : step .x (j+1,0) ∉ (hookShape a b).cells := by
    simp [step, YoungDiagram.mem_cells, mem_hookShape_pair]
  rw [ey_eq a hj, Matrix.mulVec_single]
  ext c
  simp [matX, mulMat, cy, h, chart]

/-- Multiplication by `Y` on a positive power of `X`. -/
theorem matY_ex {i : ℕ} (hi : i < a) :
    D.matY *ᵥ ex (i+1) = (D.U * D.V) • ex i := by
  have h : step .y (0,i+1) ∉ (hookShape a b).cells := by
    simp [step, YoungDiagram.mem_cells, mem_hookShape_pair]
  rw [ex_eq b hi, Matrix.mulVec_single]
  ext c
  simp [matY, mulMat, cx, h, chart]

/-- The first end relation on the coefficient columns. -/
theorem matX_vecP : D.matX *ᵥ D.vecP = -(D.U • D.vecQ) := by
  rw [vecP, Matrix.mulVec_add, matX_last, Matrix.mulVec_sum, endX]
  simp only [Matrix.mulVec_smul, D.matX_ex (Fin.isLt _)]
  abel

/-- The second end relation on the coefficient columns. -/
theorem matY_vecQ : D.matY *ᵥ D.vecQ = -(D.V • D.vecP) := by
  rw [vecQ, Matrix.mulVec_add, matY_last, Matrix.mulVec_sum, endY]
  simp only [Matrix.mulVec_smul, D.matY_ey (Fin.isLt _)]
  abel

/-- At the top of the leg, the two monic relations give the same
scalar product as on all the other columns. -/
theorem matX_endY : D.matX *ᵥ D.endY = (D.U * D.V) • ey b := by
  rw [endY, Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_sum,
    Matrix.mulVec_smul, matX_vecP, smul_neg, smul_smul, mul_comm D.V D.U, vecQ, smul_add,
    Finset.smul_sum]
  simp only [Matrix.mulVec_smul, D.matX_ey (Fin.isLt _), smul_comm _ (D.U * D.V)]
  abel

/-- At the end of the arm, applying `Y` after `X` also gives the scalar `UV`. -/
theorem matY_endX : D.matY *ᵥ D.endX = (D.U * D.V) • ex a := by
  rw [endX, Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_sum,
    Matrix.mulVec_smul, matY_vecQ, smul_neg, smul_smul, vecP, smul_add, Finset.smul_sum]
  simp only [Matrix.mulVec_smul, D.matY_ex (Fin.isLt _), smul_comm _ (D.U * D.V)]
  abel

/-- The product `XY` on every vertical basis vector, including the corner. -/
theorem matXY_ey {j : ℕ} (hj : j ≤ b) :
    D.matX *ᵥ (D.matY *ᵥ ey j) = (D.U * D.V) • ey j := by
  rcases hj.eq_or_lt with rfl | h
  · rw [matY_last, matX_endY]
  rw [D.matY_ey h, D.matX_ey h]

/-- The product `YX` on every horizontal basis vector, including the corner. -/
theorem matYX_ex {i : ℕ} (hi : i ≤ a) :
    D.matY *ᵥ (D.matX *ᵥ ex i) = (D.U * D.V) • ex i := by
  rcases hi.eq_or_lt with rfl | h
  · rw [matX_last, matY_endX]
  rw [D.matX_ex h, D.matY_ex h]

/-- The first matrix product equals `UV` times the identity over the base ring. -/
theorem matX_mul_matY : D.matX * D.matY = (D.U * D.V) • (1 : Matrix _ _ R) := by
  have h (c : Cell (hookShape a b)) :
      D.matX *ᵥ (D.matY *ᵥ Pi.single c 1) = (D.U * D.V) • Pi.single c 1 := by
    rcases cell_cases c with ⟨i,hi,rfl⟩ | ⟨j,hj,rfl⟩
    · rw [← ex_eq]
      cases i with
      | zero => exact D.matXY_ey (Nat.zero_le b)
      | succ i => rw [D.matY_ex hi, Matrix.mulVec_smul, D.matX_ex hi]
    · rw [← ey_eq]
      exact D.matXY_ey hj
  apply Matrix.ext_of_mulVec_single
  intro c
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact h c

/-- The reversed matrix product gives the same scalar on every column. -/
theorem matY_mul_matX : D.matY * D.matX = (D.U * D.V) • (1 : Matrix _ _ R) := by
  have h (c : Cell (hookShape a b)) :
      D.matY *ᵥ (D.matX *ᵥ Pi.single c 1) = (D.U * D.V) • Pi.single c 1 := by
    rcases cell_cases c with ⟨i,hi,rfl⟩ | ⟨j,hj,rfl⟩
    · rw [← ex_eq]
      exact D.matYX_ex hi
    · rw [← ey_eq]
      cases j with
      | zero => exact D.matYX_ex (Nat.zero_le a)
      | succ j => rw [D.matX_ey hj, Matrix.mulVec_smul, D.matY_ey hj]
  apply Matrix.ext_of_mulVec_single
  intro c
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact h c

/-- The nodal coefficients always give a point of the monomial-basis chart. -/
theorem isChartPoint : IsChartPoint (hookShape a b) D.chart :=
  D.matX_mul_matY.trans D.matY_mul_matX.symm

end Data
end SymFun.HookRibbon.Nodal
