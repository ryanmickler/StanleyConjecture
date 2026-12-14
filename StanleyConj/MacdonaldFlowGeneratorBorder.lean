import StanleyConj.MacdonaldFlowGeneratorTangent
import StanleyConj.WGAOpenPoint

/-!
# The equation of x y^s on the window chart

This module proves `MacdonaldFlow.Cone.Generators.second_equation`, an
equation of the window chart that is used to bound the x-variation in
`variation_cutoff`.

The window chart (`UnionCorr.Window.ACoord ν μ lam`) has coordinates the
entries of two matrices X and Y on the skew module W := I_ν/I_λ, centred at
the matrices of multiplication by x and y in the basis of the cells of
λ/ν, together with the coordinates of Haiman's chart of the Hilbert scheme
at I_μ. The locus 𝒜 (`UnionCorr.Window.Aset ν μ lam`) consists of the
points at which X and Y commute, W is a cyclic module for (X, Y), the
chart coordinates define a point of the Hilbert scheme, and its ideal is
the annihilator {f : f(X, Y) = 0}. The ideal of the window chart is the
vanishing ideal of 𝒜 (`UnionCorr.Window.Aideal ν μ lam`). The locus 𝒜 is
the graph of the annihilator map on the cyclic locus, written in the
window chart. Its Zariski closure is therefore the chart of the variety
𝒜_n of Definition 1.1 of the unpublished note
`hidden_structure_2/window_germ_note.tex` in the companion research
repository (note of 8 December 2026), the closure of that graph in
𝒞_n × H_n, where n := |λ/ν|, 𝒞_n is the variety of commuting pairs of
n × n matrices and H_n is the Hilbert scheme of n points. In the notation
of the note, ν is the nested input and μ the annihilator.

Let s := μ′₂ be the length of the second column of μ. The cell (s, 1),
the monomial x y^s, is the first cell above the second column, so it lies
outside μ and is one step from a cell of μ (`second_step`). In Haiman's
chart this gives a relation x y^s = Σ_b r(b) m_b modulo the ideal of the
point, where m_b := x^{col b} y^{row b} for a cell b of μ and the
coefficients r(b) are chart coordinates. On 𝒜 the same relation holds for
the matrices (`border_matrix`). Hence every entry of
XY^s − Σ_b r(b) X^{col b} Y^{row b} lies in the ideal of the window chart
(`second_equation`).

## Notation

Diagrams are in French notation and Lean cells are pairs (row, column),
counted from zero; the cell (r, c) corresponds to the monomial x^c y^r.
The step of a cell in direction x adds one to its column, and the step in
direction y adds one to its row (`step`).

## Sources

`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §2, and
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
"Constructing the presentation", item 3, where this equation is called the
equation of x y^s minus its universal remainder.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical


open WGA Window ChartBasis

variable {μ ν lam : YoungDiagram}

/-- If μ is nonempty, the cell (μ′₂, 1) above the second column of μ is a step in
some direction from a cell of μ: a step right from (0, 0) if the second
column is empty, and a step up from its top cell otherwise. -/
theorem second_step (h0 : (0,0) ∈ μ.cells) :
    ∃ (d : Dir) (c : Cell μ), step d c.val = (μ.colLen 1,1) := by
  cases hs : μ.colLen 1 with
  | zero => exact ⟨.x,⟨(0,0),h0⟩,rfl⟩
  | succ k =>
    have hc : (k,1) ∈ μ.cells := YoungDiagram.mem_iff_lt_colLen.mpr (by simp [hs])
    exact ⟨.y,⟨(k,1),hc⟩,rfl⟩

/-- Let μ be nonempty and z a point of 𝒜. For a cell c of μ and a direction d
such that the step c′ of c in direction d lies outside μ, the border
relation of Haiman's chart holds for the matrices X and Y of z:
m_{c′}(X, Y) = Σ_b z(d, b, c) · m_b(X, Y), with m_b(X, Y) = X^{col b} Y^{row b}
and z(d, b, c) the chart coordinate of the coefficient of m_b. -/
theorem border_matrix (h0 : (0,0) ∈ μ.cells) {z : ACoord ν μ lam → ℂ}
    (hz : z ∈ Aset ν μ lam) (d : Dir) (c : Cell μ) (hc : step d c.val ∉ μ.cells) :
    cellPow (matAt z) (step d c.val) =
      ∑ b : Cell μ, z (.inr ⟨(d,b,c),hc⟩) • cellPow (matAt z) b.val := by
  let g : Cell μ → ℂ := fun b => z (.inr ⟨(d,b,c),hc⟩)
  have hp := hz.2.2.1
  have he : cellMono (step d c.val) - ∑ b, g b • cellMono b.val ∈
      pointIdeal μ (z ∘ Sum.inr) := by
    rw [mem_pointIdeal_iff hp h0,map_sub,phi_sum,sub_eq_zero,phi_apply,cellMono_step,
      map_mul,ev_dirVar,← Matrix.mulVec_mulVec,ev_cellMono_mulVec,Matrix.mulVec_single]
    funext b
    simp [g,mulMat,hc]
    rfl
  have hcom : Commute (matAt z .x) (matAt z .y) := hz.1
  rw [hz.2.2.2,OpenPoint.span_eq_ker (M := matAt z) hcom,RingHom.mem_ker,
    map_sub,sub_eq_zero,map_sum] at he
  simpa only [g,map_smul,OpenPoint.evalHom_cellMono (M := matAt z) hcom] using he

/-- The generic matrix X (for d = x) or Y (for d = y): the matrix of
polynomials whose entry (i, j) is the entry (i, j) of the matrix of
multiplication by x (or y) on W plus the coordinate of that entry. -/
def generic (ν μ lam : YoungDiagram) (d : Dir) :
    Matrix (Skew ν lam) (Skew ν lam) (MvPolynomial (ACoord ν μ lam) ℂ) :=
  fun i j => C (skewMat ν lam d i j) + X (.inl (d,i,j))

/-- Evaluating the generic matrix X (or Y) at a point z gives the matrix X (or
Y) of z (`matAt`). -/
theorem eval_generic (z : ACoord ν μ lam → ℂ) (d : Dir) :
    (generic ν μ lam d).map (eval z) = matAt z d := by
  ext i j
  simp [generic,matAt]

/-- Evaluating an entry of the monomial X^c Y^r in the generic matrices at z
gives the corresponding entry of the monomial in the matrices of z. -/
theorem eval_cellPow (z : ACoord ν μ lam → ℂ) (c : ℕ × ℕ) (i j : Skew ν lam) :
    eval z (cellPow (generic ν μ lam) c i j) = cellPow (matAt z) c i j := by
  have he : (cellPow (generic ν μ lam) c).map (eval z) = cellPow (matAt z) c := by
    rw [cellPow,cellPow,Matrix.map_mul,Matrix.map_pow,Matrix.map_pow,eval_generic,eval_generic]
  exact congrArg (fun A => A i j) he

/-- Let μ be nonempty and s := μ′₂. There is a choice r(b) of a chart coordinate
of μ for each cell b of μ such that, for all cells i and j of λ/ν, the
entry (i, j) of

  X Y^s − Σ_b r(b) · X^{col b} Y^{row b},

computed with the generic matrices X and Y, lies in the ideal of the
window chart. The
coordinates r(b) are the coefficients of the border relation for the cell
(s, 1), from `second_step`, and do not depend on (i, j). At the origin of
the chart of μ all r(b) vanish, which `variation_cutoff` uses. -/
theorem second_equation (h0 : (0,0) ∈ μ.cells) (ν lam : YoungDiagram) :
    ∃ r : Cell μ → ChartVar μ, ∀ i j : Skew ν lam,
      (generic ν μ lam .x * generic ν μ lam .y ^ μ.colLen 1) i j -
        ∑ b : Cell μ, X (.inr (r b)) * cellPow (generic ν μ lam) b.val i j ∈
          Aideal ν μ lam := by
  obtain ⟨d,c,hc⟩ := second_step h0
  have hn : step d c.val ∉ μ.cells := by rw [hc]; simp [YoungDiagram.mem_iff_lt_colLen]
  refine ⟨fun b => ⟨(d,b,c),hn⟩,fun i j z hz => ?_⟩
  have he := border_matrix h0 hz d c hn
  rw [hc] at he
  have ht := congrArg (fun A => A i j) he
  have hh := eval_cellPow z (μ.colLen 1,1) i j
  simp only [cellPow,pow_one] at hh
  simp only [aeval_eq_eval,map_sub,hh,map_sum,map_mul,eval_X,eval_cellPow,sub_eq_zero]
  simpa only [cellPow,pow_one,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using ht

end MacdonaldFlow.Cone.Generators
