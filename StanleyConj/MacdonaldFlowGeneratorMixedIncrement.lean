import StanleyConj.MacdonaldFlowCone
import StanleyConj.GenTanChar

/-!
# The increment of the mixed hook character at a cell of column c

This module proves the identity used in `MacdonaldFlowGeneratorMixed` to
compute the character of the mixed hook multiset M of
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4. There the
two sums of M are written as sums over the cells of λ, and a cell of λ in
column c has a coefficient that a priori depends on ν and c. The main
result, `MacdonaldFlow.Cone.Generators.column_change`, proves that this
coefficient is

  qu − (1 − q)(1 − u) Q_ν^*

for every column c, where Q_ν^* is the sum of the inverses of the weights
of the cells of ν. The proof is an induction on c: passing from column c to
column c + 1 removes from the row-end sum R_c exactly the rows of ν of
length c + 1 (`rowEnds_succ`).

## Notation

Characters lie in the group ring `UnionCorr.Char`, and in the Lean code
`M a b` denotes the monomial q^a u^b, where q and u := t⁻¹ are the plane
characters. Diagrams are in French notation; rows and columns are counted
from zero, ν_i is the length of row i of ν and V_c the length of column c
of ν. A cell (r, c) has weight q^c u^r, and the star inverts every weight.
For a column c define

* the edge node e_c := q^{−c} u^{1−V_c} (`edgeNode ν c`);
* the row-end sum R_c := Σ_{i < V_c} q^{1−ν_i} u^{−i} (`rowEnds ν c`), over
  the rows of ν that meet column c.

## Sources

`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4, the
definition of M; `notes/inprogress/macdonald_flow_polytope/lean_formalization.md`,
section "Constructing the presentation", item 4.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical UnionCorr.Table UnionCorr.TanChar


/-- The edge node e_c := q^{−c} u^{1−V_c}, where V_c is the length of column c
of ν. -/
def edgeNode (ν : YoungDiagram) (c : ℕ) : UnionCorr.Char :=
  M (-(c : ℤ)) (1 - ν.colLen c)

/-- The row-end sum R_c := Σ_{i < V_c} q^{1−ν_i} u^{−i} over the rows i of ν
that meet column c, where ν_i is the length of row i. -/
def rowEnds (ν : YoungDiagram) (c : ℕ) : UnionCorr.Char :=
  ∑ i ∈ range (ν.colLen c), M (1 - ν.rowLen i) (-(i : ℤ))

/-- For a ≤ b, (1 − u) Σ_{a ≤ i < b} q^c u^{−i} = q^c u^{1−b} − q^c u^{1−a}. -/
theorem vertical_diff (c : ℤ) {a b : ℕ} (h : a ≤ b) :
    (1 - M 0 1) * ∑ i ∈ Ico a b, M c (-(i : ℤ)) =
      M c (1 - b) - M c (1 - a) := by
  rw [mul_sum,← sum_Ico_tele (fun i => M c (1 - i)) h]
  refine sum_congr rfl fun i _ => ?_
  rw [one_sub_v_mul]
  exact congrArg₂ (· - ·) (M_congr rfl (by omega)) (M_congr rfl (by omega))

/-- (1 − u)(R_c − R_{c+1}) = e_c − q · e_{c+1}. The rows in the difference are
the rows of ν of length c + 1, so their terms are q^{−c} u^{−i}. -/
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

/-- R_0 = (1 − q) Q_ν^* + q Σ_{i < V_0} u^{−i}, where Q_ν^* is the sum of the
inverses of the weights of the cells of ν. -/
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

/-- For every diagram ν and column c,

  q · e_c + (q − 1) Σ_{j < c} e_j + (u − 1) R_c = qu − (1 − q)(1 − u) Q_ν^*.

The left side is the upper increment U_c := q · e_c + (q − 1) Σ_{j < c} e_j
(`upperStep`) plus (u − 1) R_c. It is the coefficient of the weight of a
cell of λ in column c in the expressions of the two sums of M given by
`upper_sum` and `lower_sum`. The right side does not depend on
c, so `mixed_char` can sum over all cells of λ at once. The proof is an induction on
c using `rowEnds_zero` and `rowEnds_succ`. -/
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
