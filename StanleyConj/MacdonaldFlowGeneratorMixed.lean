import StanleyConj.MacdonaldFlowGeneratorMixedIncrement

/-!
# The character of the mixed hook multiset

This module proves `MacdonaldFlow.Cone.Generators.mixed_char`: for ν ⊆ λ,
the mixed hook multiset M of
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4
(`MacdonaldFlow.Cone.mixedWeights`), has character

  Q_ν^* + Q_λ (qu − (1 − q)(1 − u) Q_ν^*),

where Q_ρ is the sum of the weights of the cells of ρ and the star inverts
every weight. M has a sum over the cells of λ, with weights
q^{a_λ(z)+1} u^{−l_ν(z)}, and a sum over the cells of ν, with weights
q^{−a_ν(z)} u^{l_λ(z)+1}. The first sum is computed row by row of λ
(`upper_sum`), and the second column by column (`lower_sum`). The sum of
the two increments at a cell of λ is the same for every column, by
`column_change`. `balance` uses `mixed_char` to express M through cell
characters.

## Notation

In the Lean code `M a b` denotes the monomial q^a u^b with u := t⁻¹ (not
the multiset M). Diagrams are in French notation, with rows and columns
counted from zero. A cell z = (r, c) has weight wt(z) := q^c u^r, and c(z)
denotes its column. For a diagram ρ, a_ρ(z) is the arm of z in ρ and
l_ρ(z) := (length of column c of ρ) − r − 1, which is negative when z lies
above column c of ρ. With V_c the length of column c of ν and ν_i the
length of row i of ν, the edge node e_c := q^{−c} u^{1−V_c} (`edgeNode`)
and the row-end sum R_c := Σ_{i < V_c} q^{1−ν_i} u^{−i} (`rowEnds`) are
defined in `MacdonaldFlowGeneratorMixedIncrement`.

## Sources

`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4, the
definition of M; `notes/inprogress/macdonald_flow_polytope/lean_formalization.md`,
section "Constructing the presentation", item 4.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical UnionCorr.Table UnionCorr.TanChar


variable (ν lam : YoungDiagram)

/-- The upper increment U_c := q · e_c + (q − 1) Σ_{j < c} e_j: the change of the
first sum of M, divided by the weight of the cell, when a cell of λ is
added in column c. It includes the change of the arms of the cells to its
left in the same row. -/
def upperStep (ν : YoungDiagram) (c : ℕ) : UnionCorr.Char :=
  M 1 0 * edgeNode ν c + (M 1 0 - 1) * ∑ j ∈ range c, edgeNode ν j

/-- Σ_{c < m} q^c u^r · U_c = q^m u^r Σ_{j < m} e_j: the increments
along a row of length m add up to the terms of the first sum of M for the
cells of that row. -/
theorem upper_row (r m : ℕ) :
    ∑ c ∈ range m, M c r * upperStep ν c =
      M m r * ∑ j ∈ range m, edgeNode ν j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,sum_range_succ,upperStep,
      show M (↑(m+1 : ℕ)) r = M m r * M 1 0 by rw [M_mul]; simp]
    ring

/-- The first sum of M, Σ_{z ∈ λ} q^{a_λ(z)+1} u^{−l_ν(z)}, equals
Σ_{z ∈ λ} wt(z) · U_{c(z)}. -/
theorem upper_sum :
    (∑ a ∈ lam.cells, M ((lam.arm a : ℤ)+1) ((a.1 : ℤ)+1-ν.colLen a.2)) =
      ∑ a ∈ lam.cells, M a.2 a.1 * upperStep ν a.2 := by
  rw [sum_cells_rows lam le_rfl,sum_cells_rows lam le_rfl]
  refine sum_congr rfl fun r _ => ?_
  rw [upper_row,mul_sum]
  refine sum_congr rfl fun c hc => ?_
  have hh := mem_range.mp hc
  rw [edgeNode,M_mul]
  simp only [YoungDiagram.arm]
  exact M_congr (by omega) (by omega)

/-- Σ_{z ∈ ν} q^{−a_ν(z)} u^{−r(z)} = Q_ν^*, where r(z) is the row of z. In a row of
length m the arms run through m − 1, …, 0, so the exponents of q are the
negatives of the column indices. -/
theorem lower_base :
    (∑ b ∈ ν.cells, M (-(ν.arm b : ℤ)) (-(b.1:ℤ))) = conj (qChar ν.cells) := by
  rw [qChar_eq,conj_sum,sum_cells_rows ν le_rfl,sum_cells_rows ν le_rfl]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_range_reflect (fun j => conj (M (j:ℤ) (i:ℤ))) (ν.rowLen i)]
  refine sum_congr rfl fun j _ => ?_
  rw [conj_M]
  simp only [YoungDiagram.arm]
  exact M_congr (by omega) rfl

/-- For every column c and every m, Σ_{i < V_c} q^{−a_ν(i,c)} u^{m−i} = q^c u^m · R_c,
where V_c is the length of column c of ν. -/
theorem lower_column (c m : ℕ) :
    (∑ i ∈ range (ν.colLen c), M (-(ν.arm (i,c) : ℤ)) ((m:ℤ)-i)) =
      M c m * rowEnds ν c := by
  rw [rowEnds,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hc := (lt_rowLen_iff ν i c).mpr (mem_range.mp hi)
  rw [M_mul]
  simp only [YoungDiagram.arm]
  exact M_congr (by omega) (by omega)

/-- Σ_{r < m} q^c u^r (u − 1) R_c = q^c u^m R_c − q^c R_c: the
increments along column c add up to the change of the second sum of M
in that column. -/
theorem lower_change (c m : ℕ) :
    ∑ r ∈ range m, M c r * ((M 0 1 - 1) * rowEnds ν c) =
      M c m * rowEnds ν c - M c 0 * rowEnds ν c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,
      show M (c:ℤ) (↑(m+1 : ℕ)) = M c m * M 0 1 by rw [M_mul]; simp]
    ring

/-- For ν ⊆ λ, the second sum of M, Σ_{z ∈ ν} q^{−a_ν(z)} u^{l_λ(z)+1}, equals
Q_ν^* + Σ_{z ∈ λ} wt(z) (u − 1) R_{c(z)}. -/
theorem lower_sum (h : ν ≤ lam) :
    (∑ b ∈ ν.cells, M (-(ν.arm b : ℤ)) ((lam.colLen b.2:ℤ) - b.1)) =
      conj (qChar ν.cells) +
        ∑ a ∈ lam.cells, M a.2 a.1 * ((M 0 1 - 1) * rowEnds ν a.2) := by
  have he : ν.rowLen 0 ≤ lam.rowLen 0 := by
    by_contra! hl
    exact (lt_irrefl (lam.rowLen 0)) (YoungDiagram.mem_iff_lt_rowLen.mp
      (h (YoungDiagram.mem_iff_lt_rowLen.mpr hl)))
  rw [← lower_base,sum_cells_cols ν he,sum_cells_cols ν he,sum_cells_cols lam le_rfl,
    ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  have hb := lower_column ν c 0
  simp only [Nat.cast_zero,zero_sub] at hb
  dsimp only
  rw [hb,lower_column,lower_change]
  abel

/-- For ν ⊆ λ, the mixed hook multiset M has character
Q_ν^* + Q_λ (qu − (1 − q)(1 − u) Q_ν^*), where Q_ρ is the sum of the weights of
the cells of ρ and the star inverts weights. By `upper_sum` and `lower_sum`
both sums of M are sums over the cells of λ, and the combined coefficient
of a cell is independent of its column by `column_change`. `balance` uses
this formula. -/
theorem mixed_char (h : ν ≤ lam) :
    ((mixedWeights ν lam).map ex).sum =
      conj (qChar ν.cells) + qChar lam.cells *
        (M 1 0 * M 0 1 - (1 - M 1 0) * (1 - M 0 1) * conj (qChar ν.cells)) := by
  simp only [mixedWeights,Multiset.map_add,Multiset.sum_add,Multiset.map_map,
    Function.comp_def]
  change (∑ a ∈ lam.cells, M ((lam.arm a : ℤ)+1) ((a.1 : ℤ)+1-ν.colLen a.2)) +
    (∑ b ∈ ν.cells, M (-(ν.arm b : ℤ)) ((lam.colLen b.2:ℤ)-b.1)) = _
  rw [upper_sum,lower_sum ν lam h,add_left_comm,← sum_add_distrib,qChar_eq lam.cells,sum_mul]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_add,upperStep,column_change]

end MacdonaldFlow.Cone.Generators
