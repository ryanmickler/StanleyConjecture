import StanleyConj.HookRibbonNodalFrame
import StanleyConj.HookRibbonNodalKernel

/-!
# Tangent-space isomorphism for the plane chart at a hook

Codex, `bdd_hook_germ.md` at `52e4bc7`, §2 after (7). For the family
given by the three relations and the two triangular changes we prove
that the differential is an isomorphism at the origin. The target is the
tangent space of the monomial chart ideal. The description in terms of
infinitesimal conjugacy characterizes the map independently of any
choice of lift. This is the tangent calculation for the étale chart,
without a scheme-theoretic étaleness assertion.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open UnionCorr UnionCorr.WGA

/-- In the monomial chart at zero, the polynomial definition of the
tangent space agrees with the kernel of the linearized commutator. -/
theorem tanAt_chart_zero (μ : YoungDiagram) : tanAt (chartIdeal μ) 0 = tanSpace μ := by
  ext z
  rw [mem_tanAt, tangentLinearParts]
  simp only [derivAt_apply, MvPolynomial.eval_zero, sum_constantCoeff_pderiv, lin1]

variable (a b : ℕ)

/-- The differential of the plane family in the monomial hook chart,
using the chart component of a linear lift of the matrix derivatives. -/
def chartDerivative : (Param a b → ℂ) →ₗ[ℂ] tanSpace (hookShape a b) :=
  (exists_chart_derivative (planeX a b) (planeY a b) (atZero_planeX a b)
    (atZero_planeY a b) ((generic a b).physical_commute (genericChanges a b))).choose

/-- In any parameter direction, infinitesimal change of frame takes
the derivatives of the physical matrices to the chart derivative. -/
theorem chartDerivative_represents (v : Param a b → ℂ) :
    Represents (planeX a b) (planeY a b) v (chartDerivative a b v) :=
  (exists_chart_derivative (planeX a b) (planeY a b) (atZero_planeX a b)
    (atZero_planeY a b) ((generic a b).physical_commute (genericChanges a b))).choose_spec v

/-- The three relations recover all parameter velocities from their
chart tangent, for arbitrary arm and leg lengths. -/
theorem chartDerivative_injective : Function.Injective (chartDerivative a b) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  obtain ⟨S, hx, hy⟩ := chartDerivative_represents a b v
  rw [hv, Submodule.coe_zero, map_zero] at hx hy
  exact stationary_zero v S hx.symm hy.symm

/-- The parameter space and hook chart tangent space have dimension
twice the number of hook cells. -/
theorem parameter_finrank :
    Module.finrank ℂ (Param a b → ℂ) = Module.finrank ℂ (tanSpace (hookShape a b)) := by
  rw [Module.finrank_fintype_fun_eq_card, (tangentChart _).1, size_hookShape]
  simp only [Param, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-- The tangent map at the parameter origin is a linear equivalence
onto the full space of chart tangents at the monomial hook. -/
def tangentEquiv : (Param a b → ℂ) ≃ₗ[ℂ] tanSpace (hookShape a b) :=
  LinearEquiv.ofBijective (chartDerivative a b) ⟨chartDerivative_injective a b,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (parameter_finrank a b)).mp (chartDerivative_injective a b)⟩

/-- The isomorphism is characterized by the entrywise derivatives of
multiplication by the two original variables, up to a common change of basis. -/
theorem tangentEquiv_spec (v : Param a b → ℂ) (z : tanSpace (hookShape a b)) :
    tangentEquiv a b v = z ↔ Represents (planeX a b) (planeY a b) v z := by
  constructor
  · rintro rfl
    exact chartDerivative_represents a b v
  · intro hz
    exact Represents.unique (cx b (Nat.zero_le a)).property (atZero_planeX a b)
      (atZero_planeY a b) (chartDerivative_represents a b v) hz

/-- In terms of the chart ideal, the differential identifies the
parameter directions with the Zariski tangent space at zero. -/
def tanAtEquiv : (Param a b → ℂ) ≃ₗ[ℂ] tanAt (chartIdeal (hookShape a b)) 0 :=
  (tangentEquiv a b).trans (LinearEquiv.ofEq _ _ (tanAt_chart_zero _).symm)

end SymFun.HookRibbon.Nodal
