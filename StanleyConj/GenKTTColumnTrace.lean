import StanleyConj.SmoothHornMove

/-!
# Column traces under vertical translation

The discussion of (4) in *Geometric KTT (GKTT) and Hamiltonian separation*
(`notes/geometric_ktt/horn_separation.md`, 27 December 2026, §3) pairs a common vertical translation
with the motion of a single column. The result is the height of the column times the displacement.
This module proves the underlying trace identity, for arbitrary weights on the columns. It is used
to show that the linear forms of `GenKTTColumnTests` and `GenKTTColumnMotion` vanish at vertical
translates of the monomial triple. The column of a cell `i` is `i.val.2`, numbered from zero.
-/

namespace UnionCorr.KTT

open Matrix WGA StanleySmooth.Horn

variable {ρ : YoungDiagram} {P : Fin 2 → ℂ}

/-- A vertical translation takes a standard monomial to a combination of monomials of the same
column. The change of basis therefore has zero entries between cells in different columns. -/
private theorem basisChange_eq_zero_of_column_ne (hP : P 0 = 0) (b c : Cell ρ)
    (hne : b.val.2 ≠ c.val.2) : Move.basisChange ρ P b c = 0 := by
  rcases c with ⟨⟨i, j⟩, hc⟩
  rw [Move.basisChange, Matrix.of_apply, Move.expansion hP i j, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  let a : Cell ρ := ⟨(k, j), ρ.up_left_mem
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) le_rfl hc⟩
  have hba : b ≠ a := by
    intro h
    apply hne
    rw [h]
  rw [map_smul, show Move.coeffs ρ (cellMono (k, j)) = Pi.single a 1 from Move.coeffs_cell a,
    Pi.smul_apply, Pi.single_eq_of_ne hba, smul_zero]

/-- A diagonal matrix that is constant on each column commutes with the change of monomial basis for
a vertical translation. -/
theorem columnDiagonal_mul_basisChange (hP : P 0 = 0) (w : ℕ → ℂ) :
    diagonal (fun i : Cell ρ => w i.val.2) * Move.basisChange ρ P =
      Move.basisChange ρ P * diagonal (fun i : Cell ρ => w i.val.2) := by
  ext b c
  rw [diagonal_mul, mul_diagonal]
  by_cases h : b.val.2 = c.val.2
  · rw [h, mul_comm]
  · rw [basisChange_eq_zero_of_column_ne hP b c h, mul_zero, zero_mul]

/-- Consider the trace of the variation of multiplication by `y`, with the diagonal entry at each
cell multiplied by the weight of its column. Its value at `z` minus its value at `Move.move P z` is
`P 1` times the sum of the weights over all cells. This holds for every choice of chart coordinates
`z`, whether or not the two multiplication matrices commute. -/
theorem columnTrace_sub_move (hP : P 0 = 0) (z : ChartVar ρ → ℂ) (w : ℕ → ℂ) :
    Matrix.trace (diagonal (fun i : Cell ρ => w i.val.2) * tanMat ρ .y (z - Move.move P z)) =
      P 1 * ∑ i : Cell ρ, w i.val.2 := by
  rw [Move.tanMat_sub, Move.mulMat_move hP, Move.offset, Matrix.mul_sub, trace_sub]
  -- Commute the column weights past the change of basis and cancel it under the trace.
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, columnDiagonal_mul_basisChange hP,
    Matrix.mul_assoc (Move.basisChange ρ P), trace_mul_cycle, Move.basisChange_mul_rev ρ hP,
    Matrix.one_mul]
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub,
    sub_sub_cancel, trace_smul, trace_diagonal, smul_eq_mul]

/-- If the vertical translation `Move.move P` takes `z` to the monomial point, the weighted trace of
`columnTrace_sub_move` at `z` is the displacement `P 1` times the sum of the weights over all cells.
Each column contributes its weight times its height to this sum. -/
theorem columnTrace_move (hP : P 0 = 0) {z : ChartVar ρ → ℂ}
    (hz : Move.move P z = 0) (w : ℕ → ℂ) :
    Matrix.trace (Matrix.diagonal (fun i : Cell ρ => w i.val.2) * tanMat ρ .y z) =
      P 1 * ∑ i : Cell ρ, w i.val.2 := by
  simpa only [hz, sub_zero] using columnTrace_sub_move hP z w

end UnionCorr.KTT
