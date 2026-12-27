import StanleyConj.HookRibbonNodalJacobian
import StanleyConj.HookRibbonModel
import StanleyConj.WGAChartNum

/-!
# Plane weights of the nodal multiplication matrices

Codex, `bdd_hook_germ.md` at `52e4bc7`, §2, (6) and (8). Each parameter
has the weight of the leading monomial minus the weight of the monomial
whose coefficient it is. We check each column of the multiplication
matrices, including the corner of a row or column.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open UnionCorr UnionCorr.WGA MvPolynomial
open scoped Matrix

local notation "dx" => dirWt Dir.x
local notation "dy" => dirWt Dir.y

/-- The weights of the coefficients of `P,Q`, the two pivots of (8),
and the two triangular changes in the order of `Param`. -/
def paramWt (a b : ℕ) : Param a b → TBasis →₀ ℤ :=
  Sum.elim (Sum.elim
    (Sum.elim (fun i => a • dx - i.val • dx) (fun j => b • dy - j.val • dy))
    (Sum.elim (fun _ => dx + a • dx - b • dy) (fun _ => dy + b • dy - a • dx)))
    (chartChanges a b)

variable {a b : ℕ}

/-- The weight function on the free basis indexed by the hook cells. -/
def hookWt (c : Cell (hookShape a b)) := cellWt c.val

/-- Coefficient grading of a horizontal monomial column. -/
theorem ex_graded (a b i : ℕ) :
    GrVec (paramWt a b) (hookWt (a := a) (b := b)) (i • dx) (ex i) := by
  intro c
  unfold ex
  split
  next h =>
    apply isWeightedHomogeneous_of_eq (isWeightedHomogeneous_one _ _)
    rw [hookWt, h, ← ChartNum.cellWt_eq_smul, zero_smul, add_zero, sub_self]
  next => exact isWeightedHomogeneous_zero _ _ _

/-- Coefficient grading of a vertical monomial column. -/
theorem ey_graded (a b j : ℕ) :
    GrVec (paramWt a b) (hookWt (a := a) (b := b)) (j • dy) (ey j) := by
  intro c
  unfold ey
  split
  next h =>
    apply isWeightedHomogeneous_of_eq (isWeightedHomogeneous_one _ _)
    rw [hookWt, h, ← ChartNum.cellWt_eq_smul, zero_smul, zero_add, sub_self]
  next => exact isWeightedHomogeneous_zero _ _ _

variable (a b : ℕ)

/-- The coefficient column of the horizontal monic polynomial has
total plane weight `a • dx`. -/
theorem vecP_graded :
    GrVec (paramWt a b) hookWt (a • dx) (generic a b).vecP := by
  intro c
  simp only [Data.vecP, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine isWeightedHomogeneous_add (ex_graded a b a c) (IsWeightedHomogeneous.sum _ _ _ ?_)
  intro i _
  exact isWeightedHomogeneous_of_eq
    ((isWeightedHomogeneous_X ℂ (paramWt a b) (.inl (.inl (.inl i)))).mul
      (ex_graded a b i.val c)) (by simp only [paramWt, Sum.elim_inl]; abel)

/-- The coefficient column of the vertical monic polynomial has
total plane weight `b • dy`. -/
theorem vecQ_graded :
    GrVec (paramWt a b) hookWt (b • dy) (generic a b).vecQ := by
  intro c
  simp only [Data.vecQ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine isWeightedHomogeneous_add (ey_graded a b b c) (IsWeightedHomogeneous.sum _ _ _ ?_)
  intro j _
  exact isWeightedHomogeneous_of_eq
    ((isWeightedHomogeneous_X ℂ (paramWt a b) (.inl (.inl (.inr j)))).mul
      (ey_graded a b j.val c)) (by simp only [paramWt, Sum.elim_inl, Sum.elim_inr]; abel)

/-- The second relation of (6) has the weight of `X^(a+1)`. -/
theorem endX_graded :
    GrVec (paramWt a b) hookWt (dx + a • dx) (generic a b).endX := by
  intro c
  simp only [Data.endX, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine isWeightedHomogeneous_sub (isWeightedHomogeneous_neg
    (IsWeightedHomogeneous.sum _ _ _ ?_)) ?_
  · intro i _
    exact isWeightedHomogeneous_of_eq
      ((isWeightedHomogeneous_X ℂ (paramWt a b) (.inl (.inl (.inl i)))).mul
        (ex_graded a b (i.val+1) c)) (by simp only [paramWt, Sum.elim_inl, succ_nsmul]; abel)
  · exact isWeightedHomogeneous_of_eq
      ((isWeightedHomogeneous_X ℂ (paramWt a b) (.inl (.inr (.inl ())))).mul
        (vecQ_graded a b c)) (by simp only [paramWt, Sum.elim_inl, Sum.elim_inr]; abel)

/-- The third relation of (6) has the weight of `Y^(b+1)`. -/
theorem endY_graded :
    GrVec (paramWt a b) hookWt (dy + b • dy) (generic a b).endY := by
  intro c
  simp only [Data.endY, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine isWeightedHomogeneous_sub (isWeightedHomogeneous_neg
    (IsWeightedHomogeneous.sum _ _ _ ?_)) ?_
  · intro j _
    exact isWeightedHomogeneous_of_eq
      ((isWeightedHomogeneous_X ℂ (paramWt a b) (.inl (.inl (.inr j)))).mul
        (ey_graded a b (j.val+1) c))
      (by simp only [paramWt, Sum.elim_inl, Sum.elim_inr, succ_nsmul]; abel)
  · exact isWeightedHomogeneous_of_eq
      ((isWeightedHomogeneous_X ℂ (paramWt a b) (.inl (.inr (.inr ())))).mul
        (vecP_graded a b c)) (by simp only [paramWt, Sum.elim_inl, Sum.elim_inr]; abel)

/-- The mixed scalar `UV` has the weight of `XY`. -/
theorem mixed_graded :
    IsWeightedHomogeneous (paramWt a b) ((generic a b).U * (generic a b).V) (dx+dy) :=
  isWeightedHomogeneous_of_eq
    ((isWeightedHomogeneous_X ℂ (paramWt a b) (.inl (.inr (.inl ())))).mul
      (isWeightedHomogeneous_X ℂ (paramWt a b) (.inl (.inr (.inr ())))))
    (by simp only [paramWt, Sum.elim_inl, Sum.elim_inr]; abel)

/-- For a border coordinate on an axis the corresponding cell must
be the last cell of that axis. The other columns use `XY=UV`. -/
theorem nodal_chart_graded (v : ChartVar (hookShape a b)) :
    IsWeightedHomogeneous (paramWt a b) ((generic a b).chart v)
      (chartWt (hookShape a b) v) := by
  rcases v with ⟨⟨d,c,u⟩,hu⟩
  have hm := u.property
  rw [YoungDiagram.mem_cells] at hm
  rcases u with ⟨⟨j,i⟩,h⟩
  rw [mem_hookShape_pair] at hm
  change step d (j,i) ∉ (hookShape a b).cells at hu
  change IsWeightedHomogeneous (paramWt a b)
    ((generic a b).chart ⟨(d,c,⟨(j,i),h⟩),hu⟩)
    (dirWt d + cellWt (j,i) - hookWt c)
  rw [← ChartNum.cellWt_eq_smul]
  cases d
  · cases j with
    | zero =>
      have hi : i = a := by
        simp [step, YoungDiagram.mem_cells, mem_hookShape_pair] at hu
        omega
      subst i
      rw [zero_smul, add_zero]
      exact endX_graded a b c
    | succ j =>
      have hi : i = 0 := by omega
      subst i
      exact isWeightedHomogeneous_of_eq ((mixed_graded a b).mul (ey_graded a b j c))
        (by simp only [succ_nsmul, zero_smul]; abel)
  · cases i with
    | zero =>
      have hj : j = b := by
        simp [step, YoungDiagram.mem_cells, mem_hookShape_pair] at hu
        omega
      subst j
      rw [zero_smul, zero_add]
      exact endY_graded a b c
    | succ i =>
      have hj : j = 0 := by omega
      subst j
      exact isWeightedHomogeneous_of_eq ((mixed_graded a b).mul (ex_graded a b i c))
        (by simp only [succ_nsmul, zero_smul]; abel)

/-- Multiplication by the nodal abscissa raises the horizontal weight by one. -/
theorem matX_graded : GrMat (paramWt a b) hookWt hookWt dx (generic a b).matX :=
  ChartNum.grMat_mulMat _ _ _ (nodal_chart_graded a b) .x

/-- Multiplication by the nodal ordinate raises the vertical weight by one. -/
theorem matY_graded : GrMat (paramWt a b) hookWt hookWt dy (generic a b).matY :=
  ChartNum.grMat_mulMat _ _ _ (nodal_chart_graded a b) .y

end SymFun.HookRibbon.Nodal
