import StanleyConj.GenKTTTheorem
import StanleyConj.GenConeCoords

/-!
# Horizontal product isomorphism in Hilbert tangent coordinates

`GenKTTHorizontalProduct` identifies the cone ring of a row union with the ring of the product of
the two child cones, in chart coordinates. This file transfers the isomorphism to any ambient
tangent coordinates of the three triples. The passage between chart and ambient coordinates is
equivariant for the torus of the plane, so horizontal weights are preserved.
-/

namespace UnionCorr.KTT
open MvPolynomial Geo

/-- An isomorphism that is equivariant for the plane weights is horizontal, provided that every
variable on both sides has dilation degree one. -/
theorem horizontal_of_equivariant {σ τ : Type}
    {v : σ → PlaneDegree} {w : τ → PlaneDegree}
    {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)}
    {e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)}
    (he : IsEquivariant v w e) (hv : ∀ i, v i .deg = 1) (hw : ∀ j, w j .deg = 1) :
    HorizontalIso (fun i => v i .e1) (fun j => w j .e1) e := by
  intro i
  obtain ⟨f,hf,h⟩ := he i
  refine ⟨f,ConeCoords.isHomogeneous_one_of_isWeightedHomogeneous hw hf (hv i),?_,h⟩
  intro m hm
  have ha : Finsupp.weight (fun j => w j .e1) m = Finsupp.weight w m .e1 := by
    simp only [Finsupp.weight_apply,Finsupp.sum,Finsupp.finsetSum_apply,Finsupp.nsmul_apply]
  rw [ha,hf hm]

variable {T A B : Triple}

/-- Let the rows of `T` be the rows of `A` and `B` together. Suppose `A` and `B` have matching
sizes and monomial points on their union correspondences, and that the tangent dimension of `T`
is the sum of those of `A` and `B`. For any ambient coordinates of the three triples, there is
a horizontal isomorphism from the cone ring of `T` to the ring of the product of the cones of
`A` and `B`. -/
theorem RowUnion.ambientProduct (h : RowUnion T [A,B])
    (ha : A.onUnionOfSize) (hb : B.onUnionOfSize)
    (ht : T.tangentDim = A.tangentDim + B.tangentDim)
    (P : Ambient T) (Q : Ambient A) (R : Ambient B) :
    ∃ e : (MvPolynomial P.Coord ℂ ⧸ P.coneIdeal) ≃ₐ[ℂ]
      (MvPolynomial (Q.Coord ⊕ R.Coord) ℂ ⧸ prodIdeal Q.coneIdeal R.coneIdeal),
      HorizontalIso (fun i => P.weight i .e1)
        (Sum.elim (fun i => Q.weight i .e1) (fun i => R.weight i .e1)) e := by
  obtain ⟨e,he⟩ := h.horizontalProduct ha hb ht
  obtain ⟨p,hp⟩ := P.cone_equiv
  obtain ⟨q,hq⟩ := Q.cone_equiv
  obtain ⟨r,hr⟩ := R.cone_equiv
  have hp' := horizontal_of_equivariant (equivariant_symm hp P.homogeneous)
    P.degree T.graded_degree
  have hq' := horizontal_of_equivariant hq A.graded_degree Q.degree
  have hr' := horizontal_of_equivariant hr B.graded_degree R.degree
  rw [T.graded_horizontal] at hp'
  rw [A.graded_horizontal] at hq'
  rw [B.graded_horizontal] at hr'
  obtain ⟨F,hF⟩ := hq'.prod hr'
  exact ⟨_,(hp'.trans he).trans hF⟩

end UnionCorr.KTT
