import StanleyConj.SmoothHornTranslation

/-!
# Independent column motions in Geometric KTT

**Source.** *Geometric KTT (GKTT) and Hamiltonian separation*,
`notes/geometric_ktt/horn_separation.md`, §3, (4) and the pairing
calculation following it, 27 December 2026.

To test (4), each column of a diagram is moved horizontally with its own speed. This module gives
the corresponding tangent vector of the Hilbert chart at the monomial point (`columnShift`) and
computes its symplectic pairing with every tangent vector of the chart (`symp_columnShift`). The
vector need not be tangent to the union correspondence.

Columns are numbered from zero, and `f j` is the sum of the speeds of the first `j` columns. Column
`j` therefore has speed `f (j+1) - f j`. The proof generalizes the change of monomial basis in
`StanleyConj.SmoothHornTranslation`, where all columns have the same speed.
-/

noncomputable section

namespace UnionCorr.KTT

open WGA Matrix

variable {ρ : YoungDiagram}

/-- The column motion with partial sums `f`, in chart coordinates. A chart coordinate is the
coefficient of a standard monomial in the normal form of an excluded monomial. It is `f j` if the
excluded monomial has abscissa exponent `j` and the standard monomial is its quotient by `x`. All
other coordinates are zero. -/
def columnShift (ρ : YoungDiagram) (f : ℕ → ℂ) (q : ChartVar ρ) : ℂ :=
  if q.1.2.1.val + (0,1) = step q.1.1 q.1.2.2.val then f (step q.1.1 q.1.2.2.val).2 else 0

/-- The infinitesimal change of monomial basis for the column motion. The matrix sends a standard
monomial with abscissa exponent `j ≥ 1` to `f j` times its quotient by `x`, and it sends the powers
of `y` to zero. -/
def columnLowering (ρ : YoungDiagram) (f : ℕ → ℂ) : Matrix (Cell ρ) (Cell ρ) ℂ :=
  Matrix.of fun b c => if b.val + (0,1) = c.val then f c.val.2 else 0

/-- The diagonal matrix of the column speeds. Its entry at a cell of column `j` is
`f (j+1) - f j`. -/
def columnVelocity (ρ : YoungDiagram) (f : ℕ → ℂ) : Matrix (Cell ρ) (Cell ρ) ℂ :=
  Matrix.diagonal fun i : Cell ρ => f (i.val.2 + 1) - f i.val.2

/-- The entries of the lowering matrix followed by multiplication by `x` or `y`. For a cell `c` in
column `j`, the entry at `(b, c)` is `f j` if `b` is the left neighbour of the cell to which the
multiplication takes `c`, and zero otherwise. The hypothesis `f 0 = 0` is needed for column zero. -/
theorem mat0_columnLowering (d : Dir) (f : ℕ → ℂ) (hf : f 0 = 0) (b c : Cell ρ) :
    (mat0 ρ d * columnLowering ρ f) b c =
      if b.val + (0,1) = step d c.val then f c.val.2 else 0 := by
  rw [Matrix.mul_apply]
  by_cases hz : c.val.2 = 0
  · simp [columnLowering, hz, hf]
  let a : Cell ρ := ⟨(c.val.1, c.val.2 - 1), ρ.up_left_mem le_rfl (Nat.sub_le _ _) c.property⟩
  have ha : a.val + (0,1) = c.val := by
    simp [a, Prod.ext_iff]
    omega
  rw [Finset.sum_eq_single a]
  · have he : b.val = step d a.val ↔ b.val + (0,1) = step d c.val := by
      rw [← ha]
      cases d <;> simp [step, Prod.ext_iff]
    simp only [mat0_apply, he, columnLowering, of_apply, ite_eq_left ha]
    split <;> simp
  · intro i _ hi
    have he : i.val + (0,1) ≠ c.val :=
      fun h => hi (Subtype.ext (add_right_cancel (h.trans ha.symm)))
    simp [columnLowering, he]
  · simp

/-- Under the column motion, the variation of multiplication by `x` is the diagonal matrix of column
speeds plus the commutator of multiplication by `x` with the lowering matrix. The two terms cancel
on every cell whose right neighbour belongs to the diagram. -/
theorem tanMat_columnShift_x (ρ : YoungDiagram) (f : ℕ → ℂ) (hf : f 0 = 0) :
    tanMat ρ .x (columnShift ρ f) = columnVelocity ρ f +
      (mat0 ρ .x * columnLowering ρ f - columnLowering ρ f * mat0 ρ .x) := by
  ext b c
  have he : b.val + (0,1) = step .x c.val ↔ b = c := by
    rw [Tangent.step_x, add_left_inj, Subtype.ext_iff]
  rw [WGA.tanMat_apply, Matrix.add_apply, Matrix.sub_apply, mat0_columnLowering _ f hf,
    mul_mat0_apply, columnVelocity, Matrix.diagonal_apply]
  by_cases h : step .x c.val ∈ ρ.cells <;> by_cases hbc : b = c <;>
    simp only [h, not_true_eq_false, not_false_eq_true, dite_true, dite_false,
      columnShift, columnLowering, of_apply, he, hbc, ite_false, ite_true] <;>
    simp [step, Prod.ext_iff]

/-- Under the column motion, the variation of multiplication by `y` is the commutator of
multiplication by `y` with the lowering matrix. There is no diagonal term. -/
theorem tanMat_columnShift_y (ρ : YoungDiagram) (f : ℕ → ℂ) (hf : f 0 = 0) :
    tanMat ρ .y (columnShift ρ f) =
      mat0 ρ .y * columnLowering ρ f - columnLowering ρ f * mat0 ρ .y := by
  ext b c
  rw [WGA.tanMat_apply, Matrix.sub_apply, mat0_columnLowering _ f hf, mul_mat0_apply]
  by_cases h : step .y c.val ∈ ρ.cells <;>
    simp only [h, not_true_eq_false, not_false_eq_true, dite_true, dite_false,
      columnShift, columnLowering, of_apply] <;> simp [step]

/-- The diagonal matrix of column speeds commutes with multiplication by `y`, because each nonzero
entry of that multiplication joins two cells of the same column. -/
theorem columnVelocity_comm (ρ : YoungDiagram) (f : ℕ → ℂ) :
    columnVelocity ρ f * mat0 ρ .y = mat0 ρ .y * columnVelocity ρ f := by
  ext b c
  rw [columnVelocity, Matrix.diagonal_mul, Matrix.mul_diagonal, mat0_apply]
  split_ifs with h
  · simp [h, step]
  · simp

/-- For arbitrary column speeds, the column motion is tangent to the Hilbert chart at the monomial
point. The hypothesis `f 0 = 0` says that the empty sum of speeds is zero. -/
theorem columnShift_mem (ρ : YoungDiagram) (f : ℕ → ℂ) (hf : f 0 = 0) :
    columnShift ρ f ∈ tanSpace ρ := by
  rw [tanSpace, LinearMap.mem_ker, Tangent.delta_eq, tanMat_columnShift_x ρ f hf,
    tanMat_columnShift_y ρ f hf]
  have hh := Tangent.dAll_sub_comm (μ := ρ) (columnVelocity ρ f) 0 (-columnLowering ρ f)
  have hneg (A B : Matrix (Cell ρ) (Cell ρ) ℂ) : -A - -B = -(A - B) := by abel
  simp only [← Tangent.mat0_x, ← Tangent.mat0_y, Matrix.neg_mul, Matrix.mul_neg,
    hneg, sub_neg_eq_add, zero_add] at hh
  rw [hh, Tangent.dAll_apply, ← Tangent.mat0_y, columnVelocity_comm]
  simp

/-- **The symplectic pairing with a column motion.** Let `z` be a tangent vector of the Hilbert
chart at the monomial point. The pairing of the column motion with `z` is the trace of the variation
of multiplication by `y` along `z`, with the diagonal entry at each cell multiplied by the speed of
its column. The commutator terms contribute zero, by the trace identity for tangent vectors. -/
theorem symp_columnShift (ρ : YoungDiagram) (f : ℕ → ℂ) (hf : f 0 = 0)
    {z : ChartVar ρ → ℂ} (hz : z ∈ tanSpace ρ) :
    symp ρ (columnShift ρ f) z =
      Matrix.trace (Matrix.diagonal (fun i : Cell ρ => f (i.val.2 + 1) - f i.val.2) *
        tanMat ρ .y z) := by
  rw [symp, tanMat_columnShift_x ρ f hf, tanMat_columnShift_y ρ f hf]
  have he := SmoothLag.trace_gauge (mat0 ρ .x) (mat0 ρ .y) (columnLowering ρ f) 0
    (columnVelocity ρ f) 0 (tanMat ρ .x z) (tanMat ρ .y z) (mat0_comm ρ)
    (by rw [columnVelocity_comm]; simp) hz
  simpa [columnVelocity] using he

end UnionCorr.KTT
