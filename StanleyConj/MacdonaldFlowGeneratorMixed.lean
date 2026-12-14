import StanleyConj.MacdonaldFlowGeneratorBoundary

/-!
# The mixed hook character in the plane torus

Compute the two mixed hook sums in the conventions of
`879bab1:notes/macdonald_flow_tangent_cone.md`, §§3–4. In the
upper sum we grow a row of λ. In the lower sum we grow a column.
Combining the increments gives the framed tangent character.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical UnionCorr.Table UnionCorr.TanChar


variable (ν lam : YoungDiagram)

/-- Contribution of an output cell to the first hook sum, including
the change of arms of the earlier cells in its row. -/
def upperStep (ν : YoungDiagram) (c : ℕ) : UnionCorr.Char :=
  M 1 0 * edgeNode ν c + (M 1 0 - 1) * ∑ j ∈ range c, edgeNode ν j

/-- The increments in a row telescope to its upper mixed hooks. -/
theorem upper_row (r m : ℕ) :
    ∑ c ∈ range m, M c r * upperStep ν c =
      M m r * ∑ j ∈ range m, edgeNode ν j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,sum_range_succ,upperStep,
      show M (↑(m+1 : ℕ)) r = M m r * M 1 0 by rw [M_mul]; simp]
    ring

/-- Sum of the first group of mixed hook weights. -/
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

/-- Before adding the output cells, the lower mixed hook sum is the
reflected cell character of ν. Within a row of length m the arm
lengths run from m−1 down to zero. Reversing their order replaces
each negative arm exponent by the negative physical column index. -/
theorem lower_base :
    (∑ b ∈ ν.cells, M (-(ν.arm b : ℤ)) (-(b.1:ℤ))) = conj (qChar ν.cells) := by
  rw [qChar_eq,conj_sum,sum_cells_rows ν le_rfl,sum_cells_rows ν le_rfl]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_range_reflect (fun j => conj (M (j:ℤ) (i:ℤ))) (ν.rowLen i)]
  refine sum_congr rfl fun j _ => ?_
  rw [conj_M]
  simp only [YoungDiagram.arm]
  exact M_congr (by omega) rfl

/-- Summing the second hook weights in column c, with arbitrary
final height m, gives the reflected endpoints times the column monomial. -/
theorem lower_column (c m : ℕ) :
    (∑ i ∈ range (ν.colLen c), M (-(ν.arm (i,c) : ℤ)) ((m:ℤ)-i)) =
      M c m * rowEnds ν c := by
  rw [rowEnds,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hc := (lt_rowLen_iff ν i c).mpr (mem_range.mp hi)
  rw [M_mul]
  simp only [YoungDiagram.arm]
  exact M_congr (by omega) (by omega)

/-- The increments in one column telescope to the change in
the lower mixed hooks. -/
theorem lower_change (c m : ℕ) :
    ∑ r ∈ range m, M c r * ((M 0 1 - 1) * rowEnds ν c) =
      M c m * rowEnds ν c - M c 0 * rowEnds ν c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,
      show M (c:ℤ) (↑(m+1 : ℕ)) = M c m * M 0 1 by rw [M_mul]; simp]
    ring

/-- Sum of the second group of mixed hook weights. -/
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

/-- For ν ⊆ λ let Q_ρ denote the sum of cell characters of a diagram ρ
and Q_ρ* its reflection. The mixed hook multiset has character
`Q_ν* + Q_λ (qu − (1 − q)(1 − u) Q_ν*)`. Sum the upper increments
along rows of λ and the lower increments along columns. Their combined
coefficient is independent of the column by `column_change`.
This expresses the hook contribution to `balance` entirely in terms
of cell characters. -/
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
