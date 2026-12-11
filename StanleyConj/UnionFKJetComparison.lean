import StanleyConj.UnionFilteredCone
import StanleyConj.UnionFKChartPresentation
import StanleyConj.UnionFKJetEuler
import StanleyConj.UnionFKJetNumerator

/-!
# The Tor Euler trace and the two tangent-cone numerators

The local jet calculation and the tangent-cone calculation use the
same border coordinates and the same torus action. Comparing their
eventual differences at one common order gives the product identity
before division by the tangent numerator. This includes collisions.
-/

open Filter Geo MvPolynomial SymFun MacCongruence UnionCorr.Window.AidealAux
namespace UnionCorr
open Isospectral FilteredTrace
noncomputable section
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {μ ν lam : YoungDiagram}
local notation "A" => TripleChartRing μ ν lam
local notation "m" => monomialTripleIdeal μ ν lam
local notation "R" => Localization.AtPrime m
local notation "g" => IsScalarTower.toAlgHom ℂ A R
local notation "b" => monomialTripleLocalTorus μ ν lam
local notation "π" => tripleChartCoordinateMap μ ν lam
local notation "ε" => monomialTripleLocalPoint μ ν lam
local notation "J" => Ideal.map (AlgHom.toRingHom (AlgHom.comp g π)) (unionIdeal μ ν lam)

namespace Isospectral

/-- The denominators used to localize at the monomial triple have
nonzero constant coefficient in every polynomial representative. -/
theorem localDenominator_constantCoeff (f : MvPolynomial (TVar μ ν lam) ℂ)
    (hf : π f ∈ (m).primeCompl) : constantCoeff f ≠ 0 := by
  rw [← origin_coordinateMap_eq_constantCoeff]
  exact hf

/-- The germ of a weight polynomial in the triple chart is an eigenvector
for the localized torus action, with its original plane character. -/
theorem localTorus_gradedPiece (τ : TBasis → ℂˣ) (γ : TBasis →₀ ℤ)
    (f : MvPolynomial (TVar μ ν lam) ℂ) (hf : f ∈ gradedPiece (wT μ ν lam) γ) :
    b τ (algebraMap A R (π f)) = (chiU γ τ : ℂ) • algebraMap A R (π f) := by
  rw [monomialTripleLocalTorus_algebraMap, ← AlgHom.comp_apply (tripleChartTorus μ ν lam τ),
    tripleChartTorus_coordinates, AlgHom.comp_apply, chartWeightScale_homogeneous _ τ hf]
  exact map_smul ((g).comp π) _ _

/-- The dual plane character ignores the auxiliary degree used to
truncate the jets. This permits summation of the tangent-cone layers. -/
theorem chiU_dualPlaneParameter_add_degree (φ : QQt →+* ℂ) (γ : TBasis →₀ ℤ) (n : ℕ) :
    (chiU (γ + (n : ℤ) • Finsupp.single TBasis.deg 1)
      (planeTorusParameter (dualPlaneParameter φ)) : ℂ) =
    (chiU γ (planeTorusParameter (dualPlaneParameter φ)) : ℂ) := by
  simp [chiU_dualPlaneParameter]

variable (μ ν lam) in
/-- At every monomial triple the trace on each jet of the ambient local
ring equals the cumulative character of the chart tangent cone. -/
theorem ambientJetTrace_eq_conePrefix (φ : QQt →+* ℂ) :
    ambientJetTrace μ ν lam (planeTorusParameter (dualPlaneParameter φ)) =
      conePrefix μ ν lam (chartIdealT μ ν lam) (dualPlaneParameter φ) := by
  let := localTriple_noetherian (μ := μ) (ν := ν) (lam := lam)
  let τ := planeTorusParameter (dualPlaneParameter φ)
  refine jetTraces_eq_conePrefix (m).primeCompl (tripleChartCoordinateMap_surjective μ ν lam)
    (ker_tripleChartCoordinateMap μ ν lam).le localDenominator_constantCoeff
    (LinearMap.id : R →ₗ[R] R) (fun r => ⟨r,rfl⟩) ?_ ε localPoint_ker_eq_map
    span_localBorder (localBorder_scales τ) (wT_deg μ ν lam) (chartIdealT_homogeneous μ ν lam)
    (fun γ => (chiU γ τ : ℂ)) (chiU_dualPlaneParameter_add_degree φ) ?_
  · rw [LinearMap.ker_id, map_chartIdealT_local]
  · exact localTorus_gradedPiece τ

/-- For every matching triple the jet traces of the local union ring
are the cumulative characters of the union tangent cone. This uses the
full localized ideal and the action induced on its quotient. -/
theorem unionJetTrace_eq_conePrefix (e : Cell lam ≃ Cell μ ⊕ Cell ν) (φ : QQt →+* ℂ) :
    unionJetTrace μ ν lam (planeTorusParameter (dualPlaneParameter φ)) =
      conePrefix μ ν lam (unionIdeal μ ν lam) (dualPlaneParameter φ) := by
  let := localTriple_noetherian (μ := μ) (ν := ν) (lam := lam)
  let τ := planeTorusParameter (dualPlaneParameter φ)
  refine jetTraces_eq_conePrefix (m).primeCompl (tripleChartCoordinateMap_surjective μ ν lam)
    (ker_tripleChartCoordinateMap_le_unionIdeal e) localDenominator_constantCoeff
    (J).mkQ (Submodule.mkQ_surjective _) ?_ ε localPoint_ker_eq_map
    span_localBorder (localUnion_scales τ) (wT_deg μ ν lam) (LinCone.unionIdeal_homogeneous μ ν lam)
    (fun γ => (chiU γ τ : ℂ)) (chiU_dualPlaneParameter_add_degree φ) ?_
  · exact Submodule.ker_mkQ _
  · intro γ f hf
    change Ideal.Quotient.mkₐ ℂ J (b τ (algebraMap A R (π f))) =
      (chiU γ τ : ℂ) • Ideal.Quotient.mkₐ ℂ J (algebraMap A R (π f))
    rw [localTorus_gradedPiece τ γ f hf, map_smul]

end Isospectral

/-- The alternating Tor character at a matching monomial triple with
nonempty inputs, multiplied by the ambient tangent numerator, equals
the union tangent-cone numerator at the dual Macdonald parameter.
Choose any resolution chart at the point. The proof compares the same
finite differences at an order large enough for all three identities.
It applies on and off the union and uses no smoothness of the union. -/
theorem UnionResolutionChart.torEuler_mul_kTS (U : UnionResolutionChart μ ν lam)
    (φ : QQt →+* ℂ) :
    U.torEuler (dualPlaneParameter φ) * φ (kEval macQ macT⁻¹ (kTS μ ν lam)) =
      φ (kEval macQ macT⁻¹ (kTC μ ν lam)) := by
  have he := difference_unionJetTrace U (dualPlaneParameter φ)
  dsimp only at he
  rw [unionJetTrace_eq_conePrefix U.split φ, ambientJetTrace_eq_conePrefix μ ν lam φ] at he
  obtain ⟨n,hn,hA,hU⟩ := (he.and ((difference_conePrefix φ (chartIdealT_homogeneous μ ν lam)).and
    (difference_conePrefix φ (LinCone.unionIdeal_homogeneous μ ν lam)))).exists
  rw [hA,hU] at hn
  exact hn.symm

/-- For any resolution chart at a monomial triple with matching sizes
and nonempty inputs, the Tor Euler trace is the geometric restriction
in the normalization of Appendix C of the union correspondence note
(7–8 December 2026). The ambient tangent numerator is nonzero, so the
comparison of numerators can be divided by it even at a collision. -/
theorem UnionResolutionChart.torEuler_eq_corrRestrK (U : UnionResolutionChart μ ν lam)
    (φ : QQt →+* ℂ) :
    U.torEuler (dualPlaneParameter φ) = φ (corrRestrK μ ν lam) := by
  have hs : lam.size = μ.size + ν.size := by
    simpa only [Fintype.card_sum, Fintype.card_coe, YoungDiagram.size] using Fintype.card_congr U.split
  have hd := tangentSpaceKNonzero_of_kPoly tangentSpaceKPoly μ ν lam hs
  rw [corrRestrK, if_pos hs, map_div₀, eq_div_iff ((map_ne_zero φ).mpr hd)]
  exact U.torEuler_mul_kTS φ

end
end UnionCorr
