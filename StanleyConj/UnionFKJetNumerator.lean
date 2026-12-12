import StanleyConj.UnionFilteredNumerator
import StanleyConj.UnionFKLocalJets

/-!
# Evaluation of the jet difference at the dual plane parameter

The total-degree variable controls the finite truncations. Setting its
character to one after taking the numerator gives exactly the two-parameter
specialization used by the union correspondence.
-/

open Filter Geo MvPolynomial SymFun MacCongruence UnionCorr.Window.AidealAux
namespace UnionCorr.Isospectral
open FilteredTrace StairTC
noncomputable section

/-- Evaluating a refined weight on the plane torus discards its total
degree. At the dual parameter the two powers are those of `q` and `t⁻¹`. -/
theorem chiU_dualPlaneParameter (φ : QQt →+* ℂ) (γ : TBasis →₀ ℤ) :
    (chiU γ (planeTorusParameter (dualPlaneParameter φ)) : ℂ) =
      φ macQ ^ γ .e1 * φ (macT⁻¹) ^ γ .e2 := by
  have hu : (Finset.univ : Finset TBasis) = {.e1,.e2,.deg} := by decide
  rw [chiU, Finsupp.prod_fintype _ _ (fun _ => zpow_zero _), hu]
  simp [planeTorusParameter, dualPlaneParameter, map_inv₀]

/-- The character sum for a K-polynomial evaluated at the dual torus
parameter equals the image of the project's rational-function evaluation.
Injectivity of the field map justifies commuting it with the finite sum. -/
theorem finsum_chiU_eq_kEval (φ : QQt →+* ℂ) (K : (TBasis →₀ ℤ) → ℤ) :
    (∑ᶠ γ, (K γ : ℂ) * (chiU γ (planeTorusParameter (dualPlaneParameter φ)) : ℂ)) =
      φ (kEval macQ macT⁻¹ K) := by
  have h := AddMonoidHom.map_finsum_of_injective φ.toAddMonoidHom φ.injective
    (fun γ => (K γ : QQt) * macQ ^ γ .e1 * (macT⁻¹) ^ γ .e2)
  refine Eq.trans ?_ h.symm
  apply finsum_congr
  intro γ
  change _ = φ ((K γ : QQt) * macQ ^ γ .e1 * (macT⁻¹) ^ γ .e2)
  simp only [chiU_dualPlaneParameter, map_mul, map_intCast, map_zpow₀, mul_assoc]

variable {μ ν lam : YoungDiagram}

/-- Cumulative character of the tangent cone in the border coordinates.
Each layer is evaluated at the plane torus element `z`, with the degree
coordinate recording the cutoff. -/
def conePrefix (μ ν lam : YoungDiagram) (J : Ideal (MvPolynomial (TVar μ ν lam) ℂ))
    (z : PlaneTorus) : ℕ → ℂ :=
  hilbertPrefix (wT' μ ν lam) (tangentConeIdeal J) (Finsupp.applyAddHom TBasis.deg)
    (fun γ => (chiU γ (planeTorusParameter z) : ℂ))

/-- For any torus-homogeneous ideal in the border coordinates, including
the ambient chart and union ideals, the high coordinate differences of
the cumulative tangent-cone character equal the required numerator.
Homogeneity is needed only for the original plane weights. -/
theorem difference_conePrefix (φ : QQt →+* ℂ) {J : Ideal (MvPolynomial (TVar μ ν lam) ℂ)}
    (hJ : IsHomogeneousIdeal (wT μ ν lam) J) :
    ∀ᶠ n in atTop, difference (borderCharacter (μ := μ) (ν := ν) (lam := lam)
        (planeTorusParameter (dualPlaneParameter φ))) Finset.univ
        (conePrefix μ ν lam J (dualPlaneParameter φ)) n =
      φ (kEval macQ macT⁻¹ (kPoly (wT' μ ν lam) (tangentConeIdeal J))) := by
  let χ := fun γ => (chiU γ (planeTorusParameter (dualPlaneParameter φ)) : ℂ)
  have hχ : ∀ a b, χ (a+b) = χ a * χ b := by
    intro a b
    rw [show χ (a+b) = _ from congrArg Units.val
      (chiU_add a b (planeTorusParameter (dualPlaneParameter φ)))]
    rfl
  have hw : ∀ i, Finsupp.applyAddHom TBasis.deg (wT' μ ν lam i) = 1 := by
    intro i
    simp [wT', wT_deg]
  have he : borderCharacter (μ := μ) (ν := ν) (lam := lam)
      (planeTorusParameter (dualPlaneParameter φ)) = fun i => χ (wT' μ ν lam i) := by
    funext i
    simp [borderCharacter, χ, chiU_dualPlaneParameter, wT']
  rw [he, ← finsum_chiU_eq_kEval]
  exact difference_hilbertPrefix_eventually hw hχ
    (isHomogeneousIdeal_tangentConeIdeal _ _ (wT_deg μ ν lam) J hJ)

end
end UnionCorr.Isospectral
