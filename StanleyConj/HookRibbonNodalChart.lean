import StanleyConj.HookRibbonNodalJacobian
import StanleyConj.HookRibbonNodalJets
import StanleyConj.WGACor44Maps
import StanleyConj.WGACor44Initial

/-!
# Splitting the linear substitution on the hook chart

The tangent equivalence from §2 of Codex, `bdd_hook_germ.md` at
`52e4bc7`, gives a substitution with a linear section. Each defect of
the opposite composite is the linear part of an actual chart equation by
`WGA.Cor44Init.exists_linPart`. The use of linear duality here requires
no regularity or smoothness hypothesis on the chart.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open UnionCorr UnionCorr.Window UnionCorr.WGA UnionCorr.StairTC MvPolynomial

variable {σ : Type} [Fintype σ] [DecidableEq σ] {μ : YoungDiagram}

/-- A tangent parametrization gives a split linear substitution
modulo the chart equations at the origin. -/
def linearOfEquiv (e : (σ → ℂ) ≃ₗ[ℂ] tanSpace μ) : LinearChart (chartIdeal μ) σ := by
  let A := (tanSpace μ).subtype.comp e.toLinearMap
  have ha : Function.Injective A := fun _ _ h => e.injective (Subtype.ext h)
  let B := (A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)).choose
  have hB (v : σ → ℂ) : B (A v) = v := LinearMap.congr_fun
    (A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)).choose_spec v
  have hl (i : ChartVar μ) : (pullLin A (X i)).IsHomogeneous 1 := by
    rw [Cor44.pullLin_X]
    exact Cor44.lp_isHomogeneous _
  have hg (i : σ) : (pullLin B (X i)).IsHomogeneous 1 := by
    rw [Cor44.pullLin_X]
    exact Cor44.lp_isHomogeneous _
  refine ⟨pullLin A, pullLin B, hl, hg, ?_, ?_⟩
  · intro f
    apply MvPolynomial.funext
    intro v
    rw [Cor44.eval_pullLin, Cor44.eval_pullLin, hB]
  · intro i
    have hf := (isHomogeneous_X ℂ i).sub (LinearChart.homogeneous _ hg (hl i))
    obtain ⟨g,hg',he⟩ := Cor44Init.exists_linPart μ hf (by
      intro z hz
      obtain ⟨v,hv⟩ := e.surjective ⟨z,hz⟩
      have ht : A v = z := congrArg Subtype.val hv
      rw [← ht, map_sub, Cor44.eval_pullLin, Cor44.eval_pullLin, hB, sub_self])
    rw [← he]
    have hc := mem_ptIdeal.mp (Cor44Init.chartIdeal_le_ptIdeal μ hg')
    rw [eval_zero] at hc
    exact FreeAux.homogeneousComponent_mem_tangentConeIdeal _ hg' (mem_degGe_one hc)

/-- The linear chart of the full plane parametrization at a hook. -/
def hookLinear (a b : ℕ) : LinearChart (chartIdeal (hookShape a b)) (Param a b) :=
  linearOfEquiv (tangentEquiv a b)

/-- On each chart variable the linear substitution is the degree-one
part of the corresponding polynomial numerator. -/
theorem hookLinear_X (a b : ℕ) (i : ChartVar (hookShape a b)) :
    (hookLinear a b).L (X i) = homogeneousComponent 1 (chartNum a b i) := by
  apply MvPolynomial.funext
  intro v
  change eval v (pullLin ((tanSpace _).subtype.comp (tangentEquiv a b).toLinearMap)
    (X i)) = _
  rw [Cor44.eval_pullLin, eval_X]
  have h := congrFun (chartNum_derivative a b v) i
  simp only [derivAt_apply, eval_zero, sum_constantCoeff_pderiv, lin1] at h
  exact h.symm

end SymFun.HookRibbon.Nodal
