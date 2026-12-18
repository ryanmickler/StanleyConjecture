import StanleyConj.UnionMacEquivariantCone
import StanleyConj.GeoClassWalls

/-!
# Tangent coordinates after a graded change of coordinates

Tangent coordinates `A` of a triple and a graded isomorphism `θ : ℂ[κ] ≅ ℂ[A.Coord]`, sending
each variable `k` to a polynomial of weight `w' k` and with inverse sending each coordinate `v` to
a polynomial of weight `A.weight v`, give tangent coordinates `A.changeCoords θ` with coordinates
`κ` and weights `w'`. Their cone ideal is the image of `A.coneIdeal` under `θ⁻¹`
(`changeCoords_coneIdeal`). This is used to construct coordinates of the tangent space of the core
in which the torus of `Y_n` acts diagonally (steps 3 and 4 of the construction in
`notes/geometric_symmetries/equivariant_macdonald.md`, §6.3).
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

namespace TangentCoordinates

variable {μ ν lam : YoungDiagram}

/-- Restriction followed by lifting is the identity on the tangent coordinates. -/
theorem restrict_lift (A : TangentCoordinates μ ν lam) (p : MvPolynomial A.Coord ℂ) :
    A.restrict (A.lift p) = p := by
  have h : A.restrict.comp A.lift = AlgHom.id ℂ _ :=
    MvPolynomial.algHom_ext A.presentation.2.2.1
  exact AlgHom.congr_fun h p

/-- **Tangent coordinates after a graded change of coordinates** `θ : ℂ[κ] ≅ ℂ[A.Coord]`: the
coordinates are `κ` with weights `w'`, the restriction is `θ⁻¹ ∘ A.restrict` and the lift is
`A.lift ∘ θ`. -/
def changeCoords (A : TangentCoordinates μ ν lam) {κ : Type} [Fintype κ] [DecidableEq κ]
    (w' : κ → TBasis →₀ ℤ) (hdeg : ∀ k, w' k TBasis.deg = 1)
    (θ : MvPolynomial κ ℂ ≃ₐ[ℂ] MvPolynomial A.Coord ℂ)
    (hθ' : ∀ v, IsWeightedHomogeneous w' (θ.symm (X v)) (A.weight v)) :
    TangentCoordinates μ ν lam where
  Coord := κ
  weight := w'
  degree := hdeg
  restrict := θ.symm.toAlgHom.comp A.restrict
  lift := A.lift.comp θ.toAlgHom
  presentation := by
    refine ⟨fun v => ?_, fun f hf => ?_, fun k => ?_, fun v => ?_⟩
    · exact StairTC.isWeightedHomogeneous_algHom θ.symm.toAlgHom hθ' (A.presentation.1 v)
    · simp only [AlgHom.comp_apply, A.presentation.2.1 f hf, map_zero]
    · show θ.symm (A.restrict (A.lift (θ (X k)))) = X k
      rw [restrict_lift, AlgEquiv.symm_apply_apply]
    · show X v - A.lift (θ (θ.symm (A.restrict (X v)))) ∈ _
      rw [AlgEquiv.apply_symm_apply]
      exact A.presentation.2.2.2 v

/-- The cone ideal after a change of coordinates is the image of the cone ideal under `θ⁻¹`. -/
theorem changeCoords_coneIdeal (A : TangentCoordinates μ ν lam) {κ : Type} [Fintype κ]
    [DecidableEq κ] (w' : κ → TBasis →₀ ℤ) (hdeg : ∀ k, w' k TBasis.deg = 1)
    (θ : MvPolynomial κ ℂ ≃ₐ[ℂ] MvPolynomial A.Coord ℂ)
    (hθ' : ∀ v, IsWeightedHomogeneous w' (θ.symm (X v)) (A.weight v)) :
    (A.changeCoords w' hdeg θ hθ').coneIdeal = A.coneIdeal.map θ.symm.toAlgHom := by
  rw [coneIdeal, coneIdeal, Ideal.map_mapₐ]
  rfl

open StairTC in
/-- **The weights of tangent coordinates are the weights of the tangent space**: the multiset of
the weights `A.weight` is `vtWts μ ν lam` refined by the total degree `1`. Both multisets satisfy
`∏ (1 - e^v) · 𝒦(V_T) = ∏_{wT'} (1 - e^v)` (`StanleySmooth.altSumM_kPoly_of_isPres`,
`tangentSpaceKPoly`); comparing multidegrees gives equal products of linear forms
(`LinCone.eq_of_prod_lin_eq`). -/
theorem weights_eq_vtWts (A : TangentCoordinates μ ν lam) :
    Finset.univ.val.map A.weight = (vtWts μ ν lam).map addDeg := by
  have hd1 : ∀ v ∈ Finset.univ.val.map A.weight, v TBasis.deg = 1 := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hv
    exact A.degree i
  have hd2 : ∀ v ∈ (vtWts μ ν lam).map addDeg, v TBasis.deg = 1 := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hv
    simp [addDeg, (vtWts_mem μ ν lam u hu).1]
  have hd3 : ∀ v ∈ Finset.univ.val.map (wT' μ ν lam), v TBasis.deg = 1 := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hv
    exact refineW_deg _ (wT_deg μ ν lam) i
  have h1 := congrArg mdegF (StanleySmooth.altSumM_kPoly_of_isPres
    (refineW_deg _ (wT_deg μ ν lam)) A.degree A.presentation)
  change mdegF (altSumM (Finset.univ.val.map A.weight) (kTS μ ν lam)) =
    mdegF (altSumM (Finset.univ.val.map (wT' μ ν lam)) delta0) at h1
  have h2 := congrArg mdegF (tangentSpaceKPoly μ ν lam)
  rw [mdegF_altSumM _ (fun v hv => LinCone.ne_zero_of_deg (hd1 v hv)) _
      (kTS_finite μ ν lam),
    mdegF_altSumM _ (wT'_ne_zero μ ν lam) _ delta0_support_finite, mdegF_delta0,
    mul_one] at h1
  rw [mdegF_altSumM _ (fun v hv => LinCone.ne_zero_of_deg (hd2 v hv)) _
      (kTS_finite μ ν lam),
    mdegF_altSumM _ (wT'_ne_zero μ ν lam) _ delta0_support_finite, mdegF_delta0,
    mul_one] at h2
  have hW : ((Finset.univ.val.map (wT' μ ν lam)).map lin).prod ≠ 0 := by
    rw [Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
    rintro ⟨v, hv, h0⟩
    exact ClassWalls.lin_ne_zero_of_apply v TBasis.deg (by rw [hd3 v hv]; exact one_ne_zero) h0
  have hm : mdegF (kTS μ ν lam) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact hW h1.symm
  exact LinCone.eq_of_prod_lin_eq hd1 hd2 (mul_right_cancel₀ hm (h1.trans h2.symm))

end TangentCoordinates

end

end UnionCorr
