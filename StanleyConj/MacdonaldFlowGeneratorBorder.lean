import StanleyConj.MacdonaldFlowGeneratorTangent
import StanleyConj.WGAOpenPoint

/-!
# The second-column equation on the annihilator graph

We work in the chart of the graph of a cyclic pair and its
annihilator from §3 of `879bab1:notes/macdonald_flow_tangent_cone.md`.
For s equal to the length of the second column, the monomial
x y^s is one step outside the input diagram. Its remainder is
therefore a column of the corresponding multiplication matrix.
We use the existing window chart with ν as the nested input
and μ as the annihilator.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical


open WGA Window ChartBasis

variable {μ ν lam : YoungDiagram}

/-- The first missing box in physical column one is an exterior
step from the diagram. For a missing second column use a horizontal
step from the unit. Otherwise step up from its last box. -/
theorem second_step (h0 : (0,0) ∈ μ.cells) :
    ∃ (d : Dir) (c : Cell μ), step d c.val = (μ.colLen 1,1) := by
  cases hs : μ.colLen 1 with
  | zero => exact ⟨.x,⟨(0,0),h0⟩,rfl⟩
  | succ k =>
    have hc : (k,1) ∈ μ.cells := YoungDiagram.mem_iff_lt_colLen.mpr (by simp [hs])
    exact ⟨.y,⟨(k,1),hc⟩,rfl⟩

/-- At any point of the annihilator graph, a border relation
in the monomial basis holds as a matrix identity on the skew module. -/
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

/-- The universal matrix in coordinates centred at the skew module. -/
def generic (ν μ lam : YoungDiagram) (d : Dir) :
    Matrix (Skew ν lam) (Skew ν lam) (MvPolynomial (ACoord ν μ lam) ℂ) :=
  fun i j => C (skewMat ν lam d i j) + X (.inl (d,i,j))

/-- Evaluation specializes the universal matrix. -/
theorem eval_generic (z : ACoord ν μ lam → ℂ) (d : Dir) :
    (generic ν μ lam d).map (eval z) = matAt z d := by
  ext i j
  simp [generic,matAt]

/-- Evaluation commutes with each ordered matrix monomial. -/
theorem eval_cellPow (z : ACoord ν μ lam → ℂ) (c : ℕ × ℕ) (i j : Skew ν lam) :
    eval z (cellPow (generic ν μ lam) c i j) = cellPow (matAt z) c i j := by
  have he : (cellPow (generic ν μ lam) c).map (eval z) = cellPow (matAt z) c := by
    rw [cellPow,cellPow,Matrix.map_mul,Matrix.map_pow,Matrix.map_pow,eval_generic,eval_generic]
  exact congrArg (fun A => A i j) he

/-- Let s be the length of the second column of a nonempty μ. On the
framed graph for the skew diagram λ ∖ ν, each entry of the matrix
of x y^s minus its universal remainder lies in the graph ideal.
The coefficients of the remainder are coordinates from one border
step of μ, chosen independently of the matrix entry.

For s = 0 that step goes right from the unit cell. For s > 0 it goes
up from the last cell of the second column. Thus fixing the annihilator
chart fixes all coefficients in the linearization used by `variation_cutoff`. -/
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
