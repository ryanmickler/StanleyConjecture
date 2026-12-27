import StanleyConj.HookRibbonNodalWeights
import StanleyConj.HookRibbonNodalGraph
import StanleyConj.WGAAssembly

/-!
# Equivariance of the graph comparison at a hook

For Codex, `bdd_hook_germ.md` at `52e4bc7`, §§2–3, we check the
triangular changes on graded matrices and then grade the chart fractions
using their explicit orbit matrices. Keeping the degree-one parts gives
the extra total-degree grading in `HookModelGen`.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open UnionCorr UnionCorr.WGA UnionCorr.Window UnionCorr.StairTC MvPolynomial

local notation "dx" => dirWt Dir.x
local notation "dy" => dirWt Dir.y

/-- Substitution in a graded matrix of weight `u` produces a matrix
of weight `v` if the coefficients make every term have that weight. -/
theorem terms_graded {ι σ : Type} [Fintype ι] [DecidableEq ι]
    {w : σ → TBasis →₀ ℤ} {r : ι → TBasis →₀ ℤ} {u v : TBasis →₀ ℤ}
    {M : Family σ ι} {n : ℕ} (hM : GrMat w r r u M)
    (c : Fin n → Pol σ) (hc : ∀ i, IsWeightedHomogeneous w (c i) (v - i.val • u)) :
    GrMat w r r v (terms c M) := by
  intro i j
  simp only [terms, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine IsWeightedHomogeneous.sum _ _ _ (fun k _ => ?_)
  exact isWeightedHomogeneous_of_eq ((hc k).mul (hM.pow k.val i j)) (by abel)

variable (a b : ℕ)

/-- The inverse triangular change `y=Y+D(X)` preserves the weight of the ordinate. -/
theorem planeY_graded : GrMat (paramWt a b) hookWt hookWt dy (planeY a b) := by
  refine (matY_graded a b).add (terms_graded (matX_graded a b)
    (genericChanges a b ∘ Sum.inr) (fun i => ?_))
  apply isWeightedHomogeneous_of_eq (isWeightedHomogeneous_X ℂ (paramWt a b) (.inr (.inr i)))
  simp [paramWt, chartChanges, dirWt, wt2, Finsupp.smul_single, sub_eq_add_neg, add_comm]

/-- The inverse change `x=X+C(y)` uses the original ordinate and has the
weight of the abscissa. -/
theorem planeX_graded : GrMat (paramWt a b) hookWt hookWt dx (planeX a b) := by
  refine (matX_graded a b).add (terms_graded (planeY_graded a b)
    (genericChanges a b ∘ Sum.inl) (fun j => ?_))
  apply isWeightedHomogeneous_of_eq (isWeightedHomogeneous_X ℂ (paramWt a b) (.inr (.inl j)))
  simp [paramWt, chartChanges, dirWt, wt2, Finsupp.smul_single, sub_eq_add_neg]

/-- The change from the transported basis to the original-plane
monomial basis is a graded matrix of weight zero. -/
theorem frame_graded : GrMat (paramWt a b) hookWt hookWt 0
    (Orbit.frame (planeX a b) (planeY a b) (cx b (Nat.zero_le a))) := by
  intro i c
  rw [Orbit.frame_apply]
  exact isWeightedHomogeneous_of_eq
    (ChartNum.grMat_cellMat _ _ _ _ (planeX_graded a b) (planeY_graded a b) c.val i
      (cx b (Nat.zero_le a))) (by simp [hookWt, cx, cellWt])

/-- The determinant open is torus invariant. -/
theorem chartDen_graded : IsWeightedHomogeneous (paramWt a b) (chartDen a b) 0 :=
  (frame_graded a b).det

/-- The numerator matrix for a direction has the same weight as that
coordinate. This uses the adjugate of a weight-zero matrix. -/
theorem numeratorMat_graded (d : Dir) :
    GrMat (paramWt a b) hookWt hookWt (dirWt d)
      (Orbit.numeratorMat (planeX a b) (planeY a b) (cx b (Nat.zero_le a)) d) := by
  have h : GrMat (paramWt a b) hookWt hookWt (dirWt d)
      (Orbit.coord (planeX a b) (planeY a b) d) := by
    cases d
    · exact planeX_graded a b
    · exact planeY_graded a b
  have hz := ChartNum.grMat_mulMat (paramWt a b) (hookShape a b) 0
    (fun _ => isWeightedHomogeneous_zero _ _ _) d
  have hl := h.mul (frame_graded a b)
  have hr := (frame_graded a b).mul hz
  rw [add_zero] at hl
  rw [zero_add] at hr
  have hm := (frame_graded a b).adjugate.mul (hl.sub hr)
  rw [zero_add] at hm
  exact hm

/-- Each chart numerator has its prescribed border weight. -/
theorem chartNum_graded (i : ChartVar (hookShape a b)) :
    IsWeightedHomogeneous (paramWt a b) (chartNum a b i) (chartWt (hookShape a b) i) :=
  numeratorMat_graded a b i.val.1 i.val.2.1 i.val.2.2

variable (ν lam : YoungDiagram)

/-- Weights on matrix offsets and nodal parameters, in graph order. -/
def graphWt : GraphIdx ν lam a b → TBasis →₀ ℤ :=
  Sum.elim (fun v => dirWt v.1 + cellWt v.2.2.1 - cellWt v.2.1.1) (paramWt a b)

/-- The linear substitution preserves the two plane degrees and the
degree of the tangent-cone filtration. -/
theorem graphLinear_graded (i : ACoord ν (hookShape a b) lam) :
    IsWeightedHomogeneous (refineW TBasis.deg (graphWt a b ν lam))
      ((graphLinear ν lam a b).L (X i))
      (refineW TBasis.deg (wA ν (hookShape a b) lam) i) := by
  change IsWeightedHomogeneous _ (withFree _ (hookLinear a b).L (X i)) _
  cases i with
  | inl j =>
    rw [withFree_left]
    exact isWeightedHomogeneous_X _ _ _
  | inr j =>
    rw [withFree_X, hookLinear_X]
    refine isWeightedHomogeneous_algHom (wσ := refineW TBasis.deg (paramWt a b))
      (rename Sum.inr) ?_ (ChartNum.homogeneousComponent_one_refine _ (chartNum_graded a b j))
    intro k
    rw [rename_X]
    exact isWeightedHomogeneous_X _ _ _

/-- The graph tangent cone and the cone of its localized pullback are
equivariantly isomorphic in the grading refined by total degree. There
is no condition on the ranks of the skew matrices. -/
theorem graphConeEquivariant :
    ∃ e : (Pol _ ⧸ tangentConeIdeal (Aideal ν (hookShape a b) lam)) ≃ₐ[ℂ]
        (Pol _ ⧸ tangentConeIdeal (graphIdeal ν lam a b)),
      IsEquivariant (refineW TBasis.deg (wA ν (hookShape a b) lam))
        (refineW TBasis.deg (graphWt a b ν lam)) e := by
  obtain ⟨e,he⟩ := graphConeEquiv ν lam a b
  exact ⟨e, fun i => ⟨_,graphLinear_graded a b ν lam i,he (X i)⟩⟩

/-- The second step of (9) at the cone, the comparison from the
scheme-theoretically pulled-back graph to the matrix chart. Proved as
`matrixComparison_holds` in `HookRibbonNodalComparison`. -/
def MatrixComparison (ι : Skew ν lam ≃ Fin (a+b+1)) : Prop :=
  ∃ e : (Pol _ ⧸ tangentConeIdeal (graphIdeal ν lam a b)) ≃ₐ[ℂ]
      (Pol _ ⧸ chartCone ι),
    IsEquivariant (refineW TBasis.deg (graphWt a b ν lam))
      (refineW TBasis.deg (chartWeights ι)) e

/-- The equivariant identification of the pulled-back graph with the
matrix model suffices for the original comparison of tangent cones. -/
theorem hookModelGen_of_matrixComparison (ι : Skew ν lam ≃ Fin (a+b+1))
    (h : MatrixComparison a b ν lam ι) : HookModelGen ι := by
  obtain ⟨e,he⟩ := graphConeEquivariant a b ν lam
  obtain ⟨f,hf⟩ := h
  exact ⟨e.trans f,isEquivariant_trans he hf⟩

end SymFun.HookRibbon.Nodal
