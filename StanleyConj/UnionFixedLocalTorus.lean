import StanleyConj.UnionOrderedChartTorus
import StanleyConj.UnionKernelBoundary

/-!
# The geometric torus on the ambient local ring at a monomial triple

The three Hilbert charts carry the coordinate weights of the tangent-cone
calculation. Their common monomial point is fixed, so scaling acts on its
local ring even when it moves the particular free open used for a resolution.
-/

open MvPolynomial Geo UnionCorr.Window.AidealAux
open Algebra.TensorProduct
namespace UnionCorr.Isospectral
noncomputable section
set_option maxSynthPendingDepth 6
set_option backward.isDefEq.respectTransparency false

/-- The commutator ideal of an individual Hilbert chart is homogeneous.
The entry in position `(b,c)` has weight `wt(xy) + wt(c) - wt(b)`. -/
theorem chartIdeal_weightHomogeneous (ρ : YoungDiagram) : IsHomogeneousIdeal (chartWt ρ) (chartIdeal ρ) := by
  apply isHomogeneousIdeal_span
  rintro f ⟨⟨b, c⟩, rfl⟩
  exact ⟨_, comm_hom ρ b c⟩

/-- Simultaneous scaling of the border coordinates of all three Hilbert
charts acts on their tensor product coordinate ring by algebra maps. -/
def tripleChartTorus (μ ν lam : YoungDiagram) :
    (TBasis → ℂˣ) →* (TripleChartRing μ ν lam →ₐ[ℂ] TripleChartRing μ ν lam) where
  toFun τ := map (map (chartQuotientTorus _ (chartIdeal_weightHomogeneous μ) τ)
    (chartQuotientTorus _ (chartIdeal_weightHomogeneous ν) τ))
    (chartQuotientTorus _ (chartIdeal_weightHomogeneous lam) τ)
  map_one' := by
    simp only [map_one]
    change Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id ℂ (ChartRing μ))
      (AlgHom.id ℂ (ChartRing ν))) (AlgHom.id ℂ (ChartRing lam)) = AlgHom.id ℂ _
    simp only [Algebra.TensorProduct.map_id]
  map_mul' τ υ := by
    let B (ρ : YoungDiagram) := chartQuotientTorus _ (chartIdeal_weightHomogeneous ρ)
    simp only [map_mul]
    change Algebra.TensorProduct.map
      (Algebra.TensorProduct.map (((B μ) τ).comp ((B μ) υ)) (((B ν) τ).comp ((B ν) υ)))
      (((B lam) τ).comp ((B lam) υ)) = _
    rw [map_comp, map_comp]
    rfl

variable {μ ν lam : YoungDiagram}
local notation "P" => MvPolynomial (TVar μ ν lam) ℂ
local notation "A" => TripleChartRing μ ν lam
local notation "π" => tripleChartCoordinateMap μ ν lam
local notation "T" => tripleChartTorus μ ν lam
local notation "origin" => tripleChartEvaluation (monomialChartPoint lam) (monomialChartPoint μ) (monomialChartPoint ν)

/-- Sending ambient coordinates to the universal triple intertwines the
weight scaling of polynomials with the tensor-product chart action. -/
theorem tripleChartTorus_coordinates (τ : TBasis → ℂˣ) :
    (T τ).comp π = (π).comp (chartWeightScale (wT μ ν lam) τ) := by
  let B (ρ : YoungDiagram) := chartQuotientTorus _ (chartIdeal_weightHomogeneous ρ) τ
  have gen (ρ : YoungDiagram) (v : ChartVar ρ) :
      B ρ (Ideal.Quotient.mk _ (X v)) = (chiU (chartWt ρ v) τ : ℂ) • Ideal.Quotient.mk _ (X v) := by
    change Ideal.Quotient.mkₐ ℂ _ (chartWeightScale _ τ (X v)) = _
    rw [chartWeightScale_homogeneous _ τ (isWeightedHomogeneous_X ℂ _ v), map_smul]
    rfl
  have factor (ρ : YoungDiagram) (f : ChartRing ρ →ₐ[ℂ] A) (h : (T τ).comp f = f.comp (B ρ))
      (v : ChartVar ρ) : T τ (f (Ideal.Quotient.mk _ (X v))) =
        (chiU (chartWt ρ v) τ : ℂ) • f (Ideal.Quotient.mk _ (X v)) := by
    rw [← AlgHom.comp_apply, h, AlgHom.comp_apply, gen, map_smul]
  apply MvPolynomial.algHom_ext
  intro v
  rw [AlgHom.comp_apply, AlgHom.comp_apply, chartWeightScale_homogeneous _ τ (isWeightedHomogeneous_X ℂ _ v), map_smul]
  rcases v with v | v | v
  · simpa only [tripleChartCoordinateMap, aeval_X, tripleFamilyCoordinates, chartHomEquiv, wT,
      Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr] using factor μ (tripleChartFirst ..) (by
      change (map (map (B μ) (B ν)) (B lam)).comp (includeLeft.comp includeLeft) = _
      rw [← AlgHom.comp_assoc, map_comp_includeLeft, AlgHom.comp_assoc, map_comp_includeLeft, ← AlgHom.comp_assoc]
      rfl) v
  · simpa only [tripleChartCoordinateMap, aeval_X, tripleFamilyCoordinates, chartHomEquiv, wT,
      Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr] using factor ν (tripleChartSecond ..) (by
      change (map (map (B μ) (B ν)) (B lam)).comp (includeLeft.comp includeRight) = _
      rw [← AlgHom.comp_assoc, map_comp_includeLeft, AlgHom.comp_assoc, map_comp_includeRight, ← AlgHom.comp_assoc]
      rfl) v
  · simpa only [tripleChartCoordinateMap, aeval_X, tripleFamilyCoordinates, chartHomEquiv, wT,
      Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr] using factor lam (tripleChartOutput ..) (map_comp_includeRight ..) v

/-- Evaluation at the triple of monomial ideals is unchanged by any torus
element. This fixes its maximal ideal and makes scaling intrinsic on the
local ring used to take Tor. -/
theorem tripleChartTorus_fixes_origin (τ : TBasis → ℂˣ) : (origin).comp (T τ) = origin := by
  have h0 (v : TVar μ ν lam) : origin (π (X v)) = 0 := by
    obtain ⟨h₁, h₂, h₃⟩ := tripleChartEvaluation_factors
      (monomialChartPoint lam) (monomialChartPoint μ) (monomialChartPoint ν)
    rw [← AlgHom.comp_apply, comp_tripleChartCoordinateMap, h₁, h₂, h₃, aeval_X]
    rcases v with v | v | v <;> simp [tripleFamilyCoordinates, monomialChartPoint]
  have h : ((origin).comp (T τ)).comp π = (origin).comp π := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_assoc, tripleChartTorus_coordinates, ← AlgHom.comp_assoc, AlgHom.comp_apply,
      chartWeightScale_homogeneous _ τ (isWeightedHomogeneous_X ℂ _ v), map_smul, AlgHom.comp_apply, h0, smul_zero]
  apply AlgHom.ext
  intro a
  obtain ⟨f, rfl⟩ := tripleChartCoordinateMap_surjective μ ν lam a
  exact AlgHom.congr_fun h f

variable (μ ν lam) in
/-- The maximal ideal of the ambient triple chart at its monomial point. -/
abbrev monomialTripleIdeal : Ideal A :=
  RingHom.ker (tripleChartEvaluation (monomialChartPoint lam)
    (monomialChartPoint μ) (monomialChartPoint ν)).toRingHom

local notation "m" => monomialTripleIdeal μ ν lam

/-- The origin ideal is prime since the evaluation target is a field. -/
instance monomialTripleIdeal_isPrime : (monomialTripleIdeal μ ν lam).IsPrime := RingHom.ker_isPrime _

/-- Plane scaling preserves the prime at which the derived fibre is
computed, even if a chosen principal neighbourhood is moved. -/
theorem monomialTripleIdeal_comap_torus (τ : TBasis → ℂˣ) : m = (m).comap (T τ) := by
  ext a
  change origin a = 0 ↔ origin (T τ a) = 0
  rw [show origin (T τ a) = origin a from AlgHom.congr_fun (tripleChartTorus_fixes_origin τ) a]

variable (μ ν lam) in
/-- The geometric torus acts intrinsically on the full ambient local
ring. Its action is obtained by localizing the action on the triple
chart, independently of the choice of a free neighbourhood. -/
def monomialTripleLocalTorus :
    (TBasis → ℂˣ) →* (Localization.AtPrime m →ₐ[ℂ] Localization.AtPrime m) where
  toFun τ := Localization.localAlgHom m m (T τ) (monomialTripleIdeal_comap_torus τ)
  map_one' := by
    apply IsLocalization.algHom_ext (m).primeCompl
    apply AlgHom.ext
    intro a
    change Localization.localRingHom m m (T 1).toRingHom (monomialTripleIdeal_comap_torus 1) (algebraMap A _ a) = algebraMap A _ a
    rw [Localization.localRingHom_to_map, map_one]
    rfl
  map_mul' τ υ := by
    apply IsLocalization.algHom_ext (m).primeCompl
    apply AlgHom.ext
    intro a
    change Localization.localRingHom m m (T (τ * υ)).toRingHom (monomialTripleIdeal_comap_torus _) (algebraMap A _ a) =
      Localization.localRingHom m m (T τ).toRingHom (monomialTripleIdeal_comap_torus τ) (Localization.localRingHom m m (T υ).toRingHom (monomialTripleIdeal_comap_torus υ) (algebraMap A _ a))
    simp only [Localization.localRingHom_to_map, map_mul]
    rfl

/-- The intrinsic local action on a chart function is the localization
of its geometric scaling. In particular the local border coordinates
have exactly the weights used on the jets. -/
theorem monomialTripleLocalTorus_algebraMap (τ : TBasis → ℂˣ) (a : A) :
    monomialTripleLocalTorus μ ν lam τ (algebraMap A (Localization.AtPrime m) a) =
      algebraMap A _ (T τ a) := by
  change Localization.localRingHom m m (T τ).toRingHom (monomialTripleIdeal_comap_torus τ)
    (algebraMap A (Localization.AtPrime m) a) = _
  rw [Localization.localRingHom_to_map]
  rfl

end
end UnionCorr.Isospectral
