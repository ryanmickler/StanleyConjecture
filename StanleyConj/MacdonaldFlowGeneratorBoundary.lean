import StanleyConj.MacdonaldFlowCone
import StanleyConj.GenTanChar

/-!
# The mixed hook character by successive column boundaries

We need the mixed hook expression for the virtual normal character
in §3 of `879bab1:notes/macdonald_flow_tangent_cone.md`. We prove
it by computing the change per output cell. In this file q and v
are the two coordinate characters. As the active column changes
from c to c+1, only rows of length c+1 leave the sum.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical UnionCorr.Table UnionCorr.TanChar


/-- Boundary monomial of column c in the initial diagram. -/
def edgeNode (ν : YoungDiagram) (c : ℕ) : UnionCorr.Char :=
  M (-(c : ℤ)) (1 - ν.colLen c)

/-- The reflected row endpoints of the rows still meeting column c. -/
def rowEnds (ν : YoungDiagram) (c : ℕ) : UnionCorr.Char :=
  ∑ i ∈ range (ν.colLen c), M (1 - ν.rowLen i) (-(i : ℤ))

/-- A vertical geometric sum, from row a through row b−1. -/
theorem vertical_diff (c : ℤ) {a b : ℕ} (h : a ≤ b) :
    (1 - M 0 1) * ∑ i ∈ Ico a b, M c (-(i : ℤ)) =
      M c (1 - b) - M c (1 - a) := by
  rw [mul_sum,← sum_Ico_tele (fun i => M c (1 - i)) h]
  refine sum_congr rfl fun i _ => ?_
  rw [one_sub_v_mul]
  exact congrArg₂ (· - ·) (M_congr rfl (by omega)) (M_congr rfl (by omega))

/-- The rows lost on moving one column have a common endpoint.
Their contribution is the difference of two boundary monomials. -/
theorem rowEnds_succ (ν : YoungDiagram) (c : ℕ) :
    (1 - M 0 1) * (rowEnds ν c - rowEnds ν (c+1)) =
      edgeNode ν c - M 1 0 * edgeNode ν (c+1) := by
  have hc := ν.colLen_anti c (c+1) (by omega)
  rw [rowEnds,rowEnds,← sum_Ico_eq_sub _ hc]
  have h : ∑ i ∈ Ico (ν.colLen (c+1)) (ν.colLen c), M (1 - ν.rowLen i) (-(i:ℤ)) =
      ∑ i ∈ Ico (ν.colLen (c+1)) (ν.colLen c), M (-(c:ℤ)) (-(i:ℤ)) := by
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi
    have h₁ := (lt_rowLen_iff ν i c).mpr hb
    have h₂ := (lt_rowLen_iff ν i (c+1)).not.mpr ha.not_gt
    exact M_congr (by omega) rfl
  rw [h,vertical_diff _ hc,edgeNode,edgeNode,M_mul]
  exact congrArg (M (-(c:ℤ)) (1 - ν.colLen c) - ·) (M_congr (by omega) (by omega))

/-- The initial row endpoints sum to the reflected cells times
the horizontal difference, with a contribution from column zero. -/
theorem rowEnds_zero (ν : YoungDiagram) :
    rowEnds ν 0 = (1 - M 1 0) * conj (qChar ν.cells) +
      M 1 0 * ∑ i ∈ range (ν.colLen 0), M 0 (-(i:ℤ)) := by
  rw [qChar_eq,sum_cells_rows ν le_rfl,conj_sum,mul_sum,mul_sum,← sum_add_distrib,rowEnds]
  refine sum_congr rfl fun i _ => ?_
  rw [conj_sum]
  have he : (∑ j ∈ range (ν.rowLen i), conj (M (j:ℤ) i)) =
      (∑ j ∈ range (ν.rowLen i), M (-(j:ℤ)) 0) * M 0 (-(i:ℤ)) := by
    simp [sum_mul,conj_M,M_mul]
  rw [he,← mul_assoc,geom_uinv,sub_mul,sub_add_cancel,M_mul]
  simp

/-- For a fixed initial diagram ν, the combined increment of the two mixed
hook sums per output cell is independent of its column c. It equals
`qu − (1 − q)(1 − u) Q_ν*`, where Q_ν* is the sum of inverse cell
characters of ν. The step from c to c+1 follows from `rowEnds_succ`.
This cancellation lets `mixed_char` sum the increments over λ at once. -/
theorem column_change (ν : YoungDiagram) (c : ℕ) :
    M 1 0 * edgeNode ν c + (M 1 0 - 1) * (∑ j ∈ range c, edgeNode ν j) +
      (M 0 1 - 1) * rowEnds ν c =
    M 1 0 * M 0 1 - (1 - M 1 0) * (1 - M 0 1) * conj (qChar ν.cells) := by
  induction c with
  | zero =>
    have he := vertical_diff 0 (Nat.zero_le (ν.colLen 0))
    simp only [Nat.cast_zero,sub_zero,Nat.Ico_zero_eq_range] at he
    rw [rowEnds_zero,edgeNode]
    simp only [range_zero,sum_empty,Nat.cast_zero,neg_zero]
    linear_combination -(M 1 0) * he
  | succ c ih =>
    rw [sum_range_succ]
    linear_combination ih + rowEnds_succ ν c

end MacdonaldFlow.Cone.Generators
