import StanleyConj.UnionMacWeyl
import StanleyConj.SmoothOneHook

/-!
# The union tangent cone in the tangent space of the product

The chart numerator `kTC` includes the equations cutting the tangent space out
of the chart. We construct coordinates on that tangent space for every triple
and transport the scheme ideal of the cone to them. The two chart numerators
have the same extra Euler factors, before specializing the weights.

This supplies the comparison with `corrRestrK` needed for the equivariant
Macdonald coefficient without assuming an identification with a model cone.
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

noncomputable section

/-- Coordinates of the tangent space of the product of the three Hilbert schemes.
The chart maps present its coordinate ring, preserving plane weights and total
degree. No assumption about the support or the sizes of the triple is needed. -/
structure TangentCoordinates (μ ν lam : YoungDiagram) where
  Coord : Type
  [finite : Fintype Coord]
  [decEq : DecidableEq Coord]
  weight : Coord → TBasis →₀ ℤ
  degree : ∀ i, weight i .deg = 1
  restrict : MvPolynomial (TVar μ ν lam) ℂ →ₐ[ℂ] MvPolynomial Coord ℂ
  lift : MvPolynomial Coord ℂ →ₐ[ℂ] MvPolynomial (TVar μ ν lam) ℂ
  presentation : TSProof.IsPres (wT' μ ν lam) weight
    (tangentConeIdeal (chartIdealT μ ν lam)) restrict lift

attribute [instance] TangentCoordinates.finite TangentCoordinates.decEq

namespace TangentCoordinates

/-- The three single-chart presentations give tangent coordinates for every triple,
including empty partitions. -/
theorem nonempty (μ ν lam : YoungDiagram) : Nonempty (TangentCoordinates μ ν lam) := by
  obtain ⟨n, u, f, f', hf, hu⟩ := TSProof.exists_isPres_chart μ
  obtain ⟨m, v, g, g', hg, hv⟩ := TSProof.exists_isPres_chart ν
  obtain ⟨k, w, h, h', hh, hw⟩ := TSProof.exists_isPres_chart lam
  have hp := TSProof.isPres_sum hf (TSProof.isPres_sum hg hh)
  rw [← TSProof.tangentConeIdeal_chartIdealT] at hp
  have eq : Sum.elim (refineW TBasis.deg (chartWt μ))
      (Sum.elim (refineW TBasis.deg (chartWt ν)) (refineW TBasis.deg (chartWt lam))) =
        wT' μ ν lam := by
    funext i
    rcases i with i | i | i <;> rfl
  rw [eq] at hp
  have deg : ∀ {ρ : YoungDiagram} {r : ℕ} {a : Fin r → TBasis →₀ ℤ},
      (Finset.univ : Finset (Fin r)).val.map a = tangentWts ρ → ∀ i, a i .deg = 0 := by
    intro ρ r a ha i
    exact tangentWts_deg ρ _ (ha ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  refine ⟨{ Coord := Fin n ⊕ (Fin m ⊕ Fin k)
            weight := Sum.elim (refineW .deg u) (Sum.elim (refineW .deg v) (refineW .deg w))
            degree := ?_
            restrict := _
            lift := _
            presentation := hp }⟩
  rintro (i | i | i)
  · exact refineW_deg u (deg hu) i
  · exact refineW_deg v (deg hv) i
  · exact refineW_deg w (deg hw) i

variable {μ ν lam : YoungDiagram} (A : TangentCoordinates μ ν lam)

/-- The scheme ideal of the union tangent cone inside the ambient tangent space.
It is the image of the full chart tangent cone ideal, with no radical taken. -/
def coneIdeal : Ideal (MvPolynomial A.Coord ℂ) :=
  (tangentConeIdeal (unionIdeal μ ν lam)).map A.restrict

/-- The map from chart polynomials to tangent-space polynomials is surjective,
since the chosen lift is a right inverse. -/
theorem restrict_surjective : Function.Surjective A.restrict := by
  have h : A.restrict.comp A.lift = AlgHom.id ℂ _ :=
    MvPolynomial.algHom_ext A.presentation.2.2.1
  exact fun f => ⟨A.lift f, AlgHom.congr_fun h f⟩

/-- All equations of the tangent space vanish on the union tangent cone.
In particular restriction followed by lifting is the identity modulo its ideal. -/
theorem ker_le_cone : RingHom.ker A.restrict ≤ tangentConeIdeal (unionIdeal μ ν lam) := by
  let J := tangentConeIdeal (chartIdealT μ ν lam)
  have eq : (Ideal.Quotient.mkₐ ℂ J).comp (A.lift.comp A.restrict) =
      Ideal.Quotient.mkₐ ℂ J := by
    apply MvPolynomial.algHom_ext
    intro i
    exact (Ideal.Quotient.eq.mpr (A.presentation.2.2.2 i)).symm
  intro f hf
  apply StanleySmooth.tangentConeIdeal_mono (StanleySmooth.chartIdealT_le_unionIdeal μ ν lam)
  have he : Ideal.Quotient.mk J (A.lift (A.restrict f)) = Ideal.Quotient.mk J f :=
    AlgHom.congr_fun eq f
  rw [show A.restrict f = 0 from hf, map_zero, map_zero] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp he.symm

/-- In tangent coordinates the ideal is still homogeneous for the two plane
weights and the total degree. -/
theorem homogeneous : IsHomogeneousIdeal A.weight A.coneIdeal := by
  classical
  intro f hf γ
  rw [coneIdeal, ← SetLike.mem_coe, Ideal.map_eq_image_of_surjective _ A.restrict_surjective] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  have hc : weightedHomogeneousComponent A.weight γ (A.restrict g) =
      A.restrict (weightedHomogeneousComponent (wT' μ ν lam) γ g) :=
    KTheory.component_map _ _ A.restrict.toLinearMap
      (fun _ _ hp => StairTC.isWeightedHomogeneous_algHom _ A.presentation.1 hp) _ _
  rw [hc]
  exact Ideal.mem_map_of_mem _ (LinCone.tc_homogeneous μ ν lam g hg γ)

/-- Passing from the chart to the tangent space gives an equivariant isomorphism
on the coordinate rings of the union tangent cone. -/
theorem cone_equiv :
    ∃ e : (MvPolynomial (TVar μ ν lam) ℂ ⧸ tangentConeIdeal (unionIdeal μ ν lam)) ≃ₐ[ℂ]
      (MvPolynomial A.Coord ℂ ⧸ A.coneIdeal), IsEquivariant (wT' μ ν lam) A.weight e := by
  let π := (Ideal.Quotient.mkₐ ℂ A.coneIdeal).comp A.restrict
  have hπ : Function.Surjective π :=
    (Ideal.Quotient.mkₐ_surjective ℂ A.coneIdeal).comp A.restrict_surjective
  have he : tangentConeIdeal (unionIdeal μ ν lam) = RingHom.ker π := by
    have he' : RingHom.ker π = A.coneIdeal.comap A.restrict := by
      ext f
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [he', coneIdeal, Ideal.comap_map_of_surjective' _ A.restrict_surjective,
      sup_eq_left.mpr A.ker_le_cone]
  refine ⟨(Ideal.quotientEquivAlgOfEq ℂ he).trans
    (Ideal.quotientKerAlgEquivOfSurjective hπ), fun i => ⟨_, A.presentation.1 i, ?_⟩⟩
  rw [AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]
  rfl

/-- Every torus weight space of the cone coordinate ring has the same dimension
in the chart and in the ambient tangent space. -/
theorem hilb_eq :
    hilb (wT' μ ν lam) (tangentConeIdeal (unionIdeal μ ν lam)) = hilb A.weight A.coneIdeal := by
  obtain ⟨e, he⟩ := A.cone_equiv
  exact Window.hilb_eq_of_isEquivariant _ _
    (fun i => LinCone.ne_zero_of_deg (refineW_deg _ (wT_deg μ ν lam) i))
    (fun i => LinCone.ne_zero_of_deg (A.degree i)) _ _ A.homogeneous e he

open StairTC

/-- The multiset of chart weights contains the tangent weights. The degree-one
coordinate distinguishes a weight from other multiples of its linear form. -/
theorem weights_le :
    Finset.univ.val.map A.weight ≤ Finset.univ.val.map (wT' μ ν lam) := by
  have hd : ∀ v ∈ Finset.univ.val.map A.weight, v TBasis.deg = 1 := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hv
    exact A.degree i
  have hd' : ∀ v ∈ Finset.univ.val.map (wT' μ ν lam), v TBasis.deg = 1 := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hv
    exact refineW_deg _ (wT_deg μ ν lam) i
  have h := congrArg mdegF (StanleySmooth.altSumM_kPoly_of_isPres
    (refineW_deg _ (wT_deg μ ν lam)) A.degree A.presentation)
  change mdegF (altSumM (Finset.univ.val.map A.weight) (kTS μ ν lam)) =
    mdegF (altSumM (Finset.univ.val.map (wT' μ ν lam)) delta0) at h
  rw [mdegF_altSumM _ (fun v hv => LinCone.ne_zero_of_deg (hd v hv)) _ (kTS_finite μ ν lam),
    mdegF_altSumM _ (wT'_ne_zero μ ν lam) _ delta0_support_finite, mdegF_delta0, mul_one] at h
  exact LinCone.le_of_prod_lin_dvd hd hd' ⟨_, h.symm⟩

/-- The weights of the linear equations removed on passing to the tangent space. -/
def normalWeights : Multiset (TBasis →₀ ℤ) :=
  Finset.univ.val.map (wT' μ ν lam) - Finset.univ.val.map A.weight

/-- The chart K-polynomial is the intrinsic ambient numerator times the Euler
product of the removed equations, before any specialization. -/
theorem kTC_eq :
    kTC μ ν lam = altSumM A.normalWeights (kPoly A.weight A.coneIdeal) := by
  rw [kTC, kPoly_eq_altSum, altSum_eq_altSumM, A.hilb_eq, kPoly_eq_altSum, altSum_eq_altSumM,
    ← altSumM_add, normalWeights, tsub_add_cancel_of_le A.weights_le]

/-- The same Euler product is the numerator of the tangent space in the chart. -/
theorem kTS_eq : kTS μ ν lam = altSumM A.normalWeights delta0 := by
  have h := TSProof.hilb_eq_of_isPres
    (fun i => LinCone.ne_zero_of_deg (refineW_deg _ (wT_deg μ ν lam) i))
    (fun i => LinCone.ne_zero_of_deg (A.degree i)) A.presentation
  change hilb (wT' μ ν lam) (tangentConeIdeal (chartIdealT μ ν lam)) = hilb A.weight ⊥ at h
  have hb : kPoly A.weight ⊥ = delta0 := by
    funext γ
    rw [FreeAux.kPoly_bot _ (isPositive_of_deg _ A.degree) γ]
    simp only [delta0]
    congr
  rw [kTS, kPoly_eq_altSum, altSum_eq_altSumM, h, ← hb, kPoly_eq_altSum A.weight,
    altSum_eq_altSumM A.weight, ← altSumM_add, normalWeights, tsub_add_cancel_of_le A.weights_le]

/-- For matching sizes the tangent-space numerator evaluates to the relative
cone class of Claim K. This comparison uses no Macdonald identity. -/
theorem kEval_eq_corrRestrK (hs : lam.size = μ.size + ν.size) :
    kEval macQ macT⁻¹ (kPoly A.weight A.coneIdeal) = corrRestrK μ ν lam := by
  have ht := inv_ne_zero macT_ne_zero
  rw [corrRestrK, ite_eq_left hs, eq_div_iff (tangentSpaceKNonzero_of_kPoly tangentSpaceKPoly μ ν lam hs),
    A.kTC_eq, A.kTS_eq, kEval_altSumM _ _ macQ_ne_zero ht _ _ delta0_support_finite,
    kEval_delta0, mul_one, kEval_altSumM _ _ macQ_ne_zero ht _ _
      (kPoly_support_finite _ (isPositive_of_deg _ A.degree) _ A.homogeneous), mul_comm]

end TangentCoordinates

end

end UnionCorr
