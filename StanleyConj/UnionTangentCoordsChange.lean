import StanleyConj.UnionMacEquivariantCone

/-!
# Tangent coordinates after a graded change of coordinates

Tangent coordinates `A` of a triple and a graded isomorphism `θ : ℂ[κ] ≅ ℂ[A.Coord]`, sending
each variable `k` to a polynomial of weight `w' k` and with inverse sending each coordinate `v` to
a polynomial of weight `A.weight v`, give tangent coordinates `A.changeCoords θ` with coordinates
`κ` and weights `w'`. Their cone ideal is the image of `A.coneIdeal` under `θ⁻¹`
(`changeCoords_coneIdeal`). This is used to construct coordinates of the tangent space of the core
in which the torus of `Y_n` acts diagonally (`notes/inprogress/equivariant_core/progress.md`,
step 4).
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

end TangentCoordinates

end

end UnionCorr
