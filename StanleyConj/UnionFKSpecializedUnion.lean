import StanleyConj.UnionFKDerivedRestriction

/-!
# The union module after an arbitrary change of base

A free resolution chart presents the union by its normalized trace class.
Pulling that presentation back gives zeroth homology of the specialized
complex over every test algebra, including local collision slices and
their infinitesimal thickenings.
-/

open MvPolynomial
open scoped TensorProduct
namespace UnionCorr
open Isospectral
noncomputable section
set_option maxSynthPendingDepth 6

/-- The class of one in the quotient by an ideal corresponds to the
specified generator under a linear isomorphism. In the ordered complex
this records the normalization of the zeroth-homology identification. -/
def HasTracePresentation {S H : Type*} [CommRing S] [AddCommGroup H] [Module S H]
    (D : Ideal S) (t : H) : Prop :=
  ∃ e : (S ⧸ D) ≃ₗ[S] H, e 1 = t

/-- A single trace presentation identifies the filtration by every power
of every base ideal on the quotient and on zeroth homology. In particular
it compares the position-ideal filtrations of these modules on a slice.
The assertion is about the modules in homological degree zero. -/
theorem HasTracePresentation.idealPowers {S H : Type*} [CommRing S] [AddCommGroup H] [Module S H]
    {D : Ideal S} {t : H} (h : HasTracePresentation D t) :
    ∃ e : (S ⧸ D) ≃ₗ[S] H, e 1 = t ∧ ∀ (P : Ideal S) (j : ℕ),
      ((P ^ j • (⊤ : Submodule S (S ⧸ D))).map e.toLinearMap) = P ^ j • (⊤ : Submodule S H) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, he, fun P j => ?_⟩
  rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]

/-- On three specified ordered families, the quotient by the given ideal
presents zeroth dual homology with the trace normalized by the integer
`d` as its generator. The assertion includes the chosen generator. -/
def OrderedTracePresentation {S : Type} [CommRing S] [Algebra ℂ S] {μ ν lam : YoungDiagram}
    (outMap : ChartRing lam →ₐ[ℂ] S) (leftMap : ChartRing μ →ₐ[ℂ] S) (rightMap : ChartRing ν →ₐ[ℂ] S)
    (D : Ideal S) (d : ℕ) : Prop :=
  HasTracePresentation D (orderedFamilyTraceClass (ι := Cell μ) (κ := Cell ν) outMap leftMap rightMap d)

variable {μ ν lam : YoungDiagram} (U : UnionResolutionChart μ ν lam)
local notation "A" => TripleChartRing μ ν lam
local notation "B" => Localization.Away U.denom
local notation "g" => IsScalarTower.toAlgHom ℂ A B
local notation "π" => tripleChartCoordinateMap μ ν lam
local notation "p" => AlgHom.comp g (tripleChartOutput μ ν lam)
local notation "p₁" => AlgHom.comp g (tripleChartFirst μ ν lam)
local notation "p₂" => AlgHom.comp g (tripleChartSecond μ ν lam)

/-- The normalization of the trace generator is the rank of the ordered
input algebra on the chosen principal free chart. This integer is used
even when pulling back to a nonreduced test ring. -/
def UnionResolutionChart.inputRank : ℕ :=
  Module.finrank B (MvPolynomial ((Cell μ ⊕ Cell ν) × Fin 2) B ⧸
    orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) p₁ p₂)

variable {S : Type} [CommRing S] [Algebra ℂ S]
variable (v : TripleChartRing μ ν lam →ₐ[ℂ] S)
local notation "J" => Ideal.map (AlgHom.toRingHom (v.comp π)) (unionIdeal μ ν lam)
local notation "u" => AlgHom.comp v (tripleChartOutput μ ν lam)
local notation "u₁" => AlgHom.comp v (tripleChartFirst μ ν lam)
local notation "u₂" => AlgHom.comp v (tripleChartSecond μ ν lam)

set_option maxHeartbeats 900000 in
/-- For any affine base change on which the principal chart denominator
is a unit, the pulled-back union ring is zeroth homology of the actual
specialized ordered complex. The class of a scalar maps to its multiple
of normalized trace. This works for nonflat slices and for all quotients
by powers of a position ideal, without a regularity hypothesis on the slice. -/
theorem UnionResolutionChart.specializedUnionH0 (hv : IsUnit (v U.denom)) :
    OrderedTracePresentation (v.comp (tripleChartOutput μ ν lam)) (v.comp (tripleChartFirst μ ν lam))
      (v.comp (tripleChartSecond μ ν lam)) ((unionIdeal μ ν lam).map (v.comp π).toRingHom) U.inputRank := by
  let : DistribMulAction A A := (inferInstance : Module A A).toDistribMulAction
  let f : B →ₐ[ℂ] S := IsLocalization.Away.liftAlgHom U.denom (f := v) hv
  let := f.toRingHom.toAlgebra
  let : IsScalarTower ℂ B S := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  let := U.finiteType
  let := U.freeOutput
  let := U.freeInputs
  let := regular_tripleChart_localization (S := B) (.powers U.denom)
  let z := IsScalarTower.toAlgHom ℂ B S
  have hz : z.comp g = v := AlgHom.ext fun a =>
    IsLocalization.Away.lift_eq U.denom (S := B) hv a
  let D := (unionIdeal μ ν lam).map ((g).comp π).toRingHom
  let E := D.map (algebraMap B S)
  have hE : E = J := by
    dsimp only [E, D]
    rw [Ideal.map_map]
    change (unionIdeal μ ν lam).map (z.comp ((g).comp π)).toRingHom = _
    rw [← AlgHom.comp_assoc, hz]
  let F := unionQuotientEquivOrderedDualH0 (S := B) U.denom U.split U.firstCell U.secondCell
  let G := orderedDualH0BaseChange (ι := Cell μ) (κ := Cell ν) (S := S) p p₁ p₂
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S D).toLinearEquiv.trans
    ((F.baseChange B S _ _).trans G)
  have he : e (1 : S ⧸ E) = orderedFamilyTraceClass (ι := Cell μ) (κ := Cell ν) (z.comp p) (z.comp p₁) (z.comp p₂) U.inputRank := by
    change G ((F.baseChange B S _ _) ((1 : S) ⊗ₜ[B] (1 : B ⧸ D))) = _
    rw [LinearEquiv.baseChange_tmul]
    change G (1 ⊗ₜ[B] F (Ideal.Quotient.mk D 1)) = _
    rw [show F (Ideal.Quotient.mk D 1) = (1 : B) • orderedFamilyTraceClass (ι := Cell μ) (κ := Cell ν) p p₁ p₂ U.inputRank from
      unionQuotientEquivOrderedDualH0_mk (S := B) U.denom U.split U.firstCell U.secondCell (1 : B), one_smul]
    exact orderedDualH0BaseChange_trace (ι := Cell μ) (κ := Cell ν) (S := S) p p₁ p₂ U.inputRank
  have h : OrderedTracePresentation (μ := μ) (ν := ν) (lam := lam) (z.comp p) (z.comp p₁) (z.comp p₂) E U.inputRank :=
    ⟨e, he⟩
  simpa only [← AlgHom.comp_assoc, hz, hE] using h

end
end UnionCorr
