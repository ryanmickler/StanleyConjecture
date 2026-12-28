import StanleyConj.GenKTTDecomposition

/-!
# The linear form of a column motion

Section 3 of `notes/geometric_ktt/horn_separation.md` moves each column of a diagram horizontally
with its own velocity. In Lean a motion is given by partial sums: `f d` is the sum of the velocities
of the first `d` columns. Column `j`, numbered from zero, then has velocity `f (j+1) - f j`.

This module defines the linear form that represents the symplectic pairing with a column motion
(`columnForm`) and proves that horizontal scaling leaves it invariant. For the motion of a single
column it computes the two numbers that are compared in the proof of proportionality: the height of
the column (`columnTotal_prefixColumn`) and the number of selected rows that reach it
(`sum_prefixColumn`).
-/

noncomputable section
namespace UnionCorr.KTT

open MvPolynomial WGA StanleySmooth StanleySmooth.Horn StanleySmooth.Horn.Flow
open Window.AidealAux

variable {μ ν lam ρ : YoungDiagram}

/-- The total velocity of a column motion with partial sums `f`: the sum over all cells of the
velocity of the column containing the cell. A column of height `m` and velocity `u` contributes
`m u`. -/
def columnTotal (ρ : YoungDiagram) (f : ℕ → ℂ) : ℂ :=
  ∑ i : Cell ρ, (f (i.val.2 + 1) - f i.val.2)

/-- The linear form of a column motion with partial sums `f`: the trace of the variation of
multiplication by `y`, with the diagonal entry at each cell multiplied by the velocity of its
column. On tangent vectors of the Hilbert chart it is the symplectic pairing with the column motion,
by `symp_columnShift` in `GenKTTColumn`. -/
def columnForm (ρ : YoungDiagram) (f : ℕ → ℂ) : Module.Dual ℂ (ChartVar ρ → ℂ) where
  toFun z := Matrix.trace (Matrix.diagonal (fun i : Cell ρ =>
    f (i.val.2+1) - f i.val.2) * tanMat ρ .y z)
  map_add' z w := by rw [map_add, Matrix.mul_add, Matrix.trace_add]
  map_smul' a z := by rw [map_smul, Matrix.mul_smul, Matrix.trace_smul]; rfl

/-- The form `columnForm` is invariant under horizontal scaling, because the diagonal entries of the
variation of multiplication by `y` have horizontal weight zero. -/
theorem columnForm_scale (a : ℂˣ) (f : ℕ → ℂ) (z : ChartVar ρ → ℂ) :
    columnForm ρ f (scale (fun i => a ^ (chartWt ρ i .e1)) z) = columnForm ρ f z := by
  simp only [columnForm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, WGA.tanMat_apply]
  split <;> simp [scale, chartWt, dirWt, cellWt]

/-- The sum of the forms `columnForm` of the two inputs, for column motions with partial sums `f` of
`μ` and `g` of `ν`. The form does not depend on the output coordinates. -/
def inputForm (μ ν lam : YoungDiagram) (f g : ℕ → ℂ) :
    Module.Dual ℂ (TVar μ ν lam → ℂ) where
  toFun z := columnForm μ f (comp1 z) + columnForm ν g (comp2 z)
  map_add' z w := by
    change columnForm μ f (comp1 z + comp1 w) + columnForm ν g (comp2 z + comp2 w) = _
    rw [map_add, map_add, add_add_add_comm]
  map_smul' a z := by
    change columnForm μ f (a • comp1 z) + columnForm ν g (a • comp2 z) = _
    rw [map_smul, map_smul, ← smul_add]
    rfl

/-- The form `inputForm` is invariant under horizontal scaling of the three charts. -/
theorem inputForm_scale (a : ℂˣ) (f g : ℕ → ℂ) (z : TVar μ ν lam → ℂ) :
    inputForm μ ν lam f g (scale (xScale μ ν lam a) z) = inputForm μ ν lam f g z :=
  congrArg₂ (· + ·) (columnForm_scale a f (comp1 z)) (columnForm_scale a g (comp2 z))

/-- The partial sums of the motion in which column `j` has velocity `u` and the other columns do not
move. -/
def prefixColumn (j : ℕ) (u : ℂ) (d : ℕ) : ℂ := if j < d then u else 0

/-- If only column `j` moves, with velocity `u`, the total velocity is the height of column `j`
times `u`. -/
theorem columnTotal_prefixColumn (ρ : YoungDiagram) (j : ℕ) (u : ℂ) :
    columnTotal ρ (prefixColumn j u) = (ρ.colLen j : ℂ) * u := by
  have hd (d : ℕ) : prefixColumn j u (d+1) - prefixColumn j u d =
      if d = j then u else 0 := by
    unfold prefixColumn
    split_ifs <;> first | omega | ring
  let s := Finset.univ.filter fun i : Cell ρ => i.val.2 = j
  have hc : s.card = ρ.colLen j := by
    rw [YoungDiagram.colLen_eq_card]
    apply Finset.card_bij (fun i _ => i.val)
    · exact fun i hi => YoungDiagram.mem_col_iff.mpr ⟨i.property, (Finset.mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro p hp
      obtain ⟨h, hj⟩ := YoungDiagram.mem_col_iff.mp hp
      exact ⟨⟨p,h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  unfold columnTotal
  simp only [hd, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hc, s]

/-- The number of selected rows of `ρ` that reach column `j`, that is, the number of cells of column
`j` in selected rows. The partition `α` encodes the `k` selected row numbers, as in `width`. -/
def selectedHeight (k : ℕ) (ρ α : YoungDiagram) (j : ℕ) : ℕ :=
  ∑ i : Fin k, if j < ρ.rowLen (rows k α i) then 1 else 0

/-- If only column `j` moves, with velocity `u`, the sum of the partial sums at the lengths of the
selected rows is `u` times the number of selected rows that reach column `j`. -/
theorem sum_prefixColumn (k : ℕ) (ρ α : YoungDiagram) (j : ℕ) (u : ℂ) :
    (∑ i : Fin k, prefixColumn j u (ρ.rowLen (rows k α i))) =
      (selectedHeight k ρ α j : ℂ) * u := by
  simp only [selectedHeight, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [prefixColumn, ite_mul]

end UnionCorr.KTT
