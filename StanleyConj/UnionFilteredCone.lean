import StanleyConj.UnionFilteredLayers
import StanleyConj.UnionFilteredPresentation

/-!
# Local jet traces and the tangent cone

The homogeneous polynomial presentation computes the trace on each
localized jet. Summing the dimensions of its successive quotients then
gives the cumulative character of the tangent cone. The same argument
applies to the ambient chart and to its closed subschemes.
-/

open MvPolynomial Geo
namespace UnionCorr.FilteredTrace
open StairTC
noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {S R : Type*} [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
variable [Algebra S R] [IsScalarTower ℂ S R] [IsNoetherianRing R]
variable {π : MvPolynomial σ ℂ →ₐ[ℂ] S} {J : Ideal (MvPolynomial σ ℂ)}
variable {M : Type*} [AddCommGroup M] [Module R M] [Module ℂ M]
variable [IsScalarTower ℂ R M] [Module.Finite R M]

set_option backward.isDefEq.respectTransparency false in
/-- For a cyclic module over a localized polynomial chart, the trace on
the jet modulo the nth power of the point ideal equals the sum of the
tangent-cone characters in degrees below n. The chart must be localized
at denominators nonzero at the origin. The equations must be homogeneous
for the original weights, and the chosen character must ignore the new
degree coordinate. The operator acts by this character on the images
of weight vectors. No reducedness or smoothness assumption is needed. -/
theorem jetTraces_eq_conePrefix (D : Submonoid S) [IsLocalization D R]
    (hπ : Function.Surjective π) (hker : RingHom.ker π.toRingHom ≤ J)
    (hD : ∀ f, π f ∈ D → constantCoeff f ≠ 0) (q : R →ₗ[R] M) (hq : Function.Surjective q)
    (he : q.ker = J.map ((algebraMap S R).comp π.toRingHom))
    (ε : R →ₐ[ℂ] ℂ)
    (hI : RingHom.ker ε = (WGA.ptIdeal 0).map ((algebraMap S R).comp π.toRingHom))
    {x : σ → R} {w : σ → ℂ} (hx : Ideal.span (Set.range x) = RingHom.ker ε)
    {T : M →ₗ[ℂ] M} (hT : Scales x w T)
    {W : σ → TBasis →₀ ℤ} (hw : ∀ i, W i .deg = 0)
    (hJ : IsHomogeneousIdeal W J) (χ : (TBasis →₀ ℤ) → ℂ)
    (hχ : ∀ γ (n : ℕ), χ (γ + (n : ℤ) • Finsupp.single TBasis.deg 1) = χ γ)
    (hact : ∀ γ, ∀ f ∈ gradedPiece W γ,
      T (q (algebraMap S R (π f))) = χ γ • q (algebraMap S R (π f))) :
    jetTraces hx hT = hilbertPrefix (refineW TBasis.deg W) (tangentConeIdeal J)
      (Finsupp.applyAddHom TBasis.deg) χ := by
  funext n
  obtain ⟨hs,hk⟩ := polynomialJetMap_presentation D hπ hker hD q hq he hI n
  let : Module.Finite ℂ (Jets (RingHom.ker ε) M n) := finiteJets_of_point ε rfl n
  rw [jetTraces_eq_trace, ← truncDim_sum_eq_hilbertPrefix hw hJ χ hχ]
  refine trace_polynomial_jet hJ n _ hs hk _ χ ?_
  intro γ f hf
  change jetOperator hx hT n (jet (RingHom.ker ε) n (q (algebraMap S R (π f)))) =
    χ γ • jet (RingHom.ker ε) n (q (algebraMap S R (π f)))
  rw [jetOperator_jet, hact γ f hf, map_smul]

end
end UnionCorr.FilteredTrace
