import StanleyConj.GenKTTConeProduct
import StanleyConj.GenKTTDisjointHorizontal

/-!
# The horizontal product of the union cones

`GenKTTConeProduct` composes three isomorphisms of cone rings: the transport to a point with
disjoint supports, the product decomposition there, and the vertical translation of the first
child back to the origin. By §6 of `notes/geometric_ktt/horn_separation.md`, all three commute
with horizontal scaling. This file proves that their composite sends each variable to the class of
a linear form of the same horizontal weight.
-/

namespace UnionCorr.KTT

open MvPolynomial

variable {T A B : Triple} {p q : T.V → ℂ}

/-- A `ConeTransport` between `p` and `q` induces a horizontal isomorphism from the coordinate
ring of the tangent cone at `q` to that of the tangent cone at `p`. -/
theorem ConeTransport.horizontalQuotient (E : ConeTransport T p q) :
    ∃ e : (MvPolynomial T.V ℂ ⧸ T.coneAt q) ≃ₐ[ℂ]
      (MvPolynomial T.V ℂ ⧸ T.coneAt p), HorizontalIso T.horizontal T.horizontal e := by
  have he : T.coneAt q = (T.coneAt p).comap E.pull.toAlgHom := by
    ext f
    exact (E.equations f).symm
  obtain ⟨e, h⟩ := exists_quotEquiv _ _ E.pull.toAlgHom he E.pull.surjective
  exact ⟨e, fun i => ⟨_, E.linear i, E.horizontal i, h (X i)⟩⟩

/-- Let the rows of `T` be the rows of `A` and `B` together. Suppose `A` and `B` have matching
sizes and monomial points on their union correspondences, and that the tangent dimension of `T`
is the sum of those of `A` and `B`. Then there is a horizontal isomorphism from the coordinate
ring of the tangent cone of `T` to that of the product of the tangent cones of `A` and `B`. The
cones are taken at the monomial points. -/
theorem RowUnion.horizontalProduct (h : RowUnion T [A,B])
    (ha : A.onUnionOfSize) (hb : B.onUnionOfSize)
    (he : T.tangentDim = A.tangentDim + B.tangentDim) :
    ∃ e : (MvPolynomial T.V ℂ ⧸ T.tc) ≃ₐ[ℂ]
      (MvPolynomial (A.V ⊕ B.V) ℂ ⧸ prodIdeal A.tc B.tc),
      HorizontalIso T.horizontal (Sum.elim A.horizontal B.horizontal) e := by
  obtain ⟨z, hz, J, ⟨E⟩⟩ := h.coneTransport ha hb he
  obtain ⟨e, he⟩ := E.horizontalQuotient
  obtain ⟨f, hf⟩ := J.horizontal ha hb hz
  obtain ⟨g, hg⟩ := A.displacedConeTransport.horizontalQuotient
  have hi : HorizontalIso B.horizontal B.horizontal
      (AlgEquiv.refl (R := ℂ) (A₁ := MvPolynomial B.V ℂ ⧸ B.coneAt 0)) :=
    fun i => ⟨X i, isHomogeneous_X ℂ i, isWeightedHomogeneous_X ℂ B.horizontal i, rfl⟩
  obtain ⟨u, hu⟩ := hg.prod hi
  rw [show T.tc = T.coneAt 0 from (tcAt_zero _).symm,
    show A.tc = A.coneAt 0 from (tcAt_zero _).symm,
    show B.tc = B.coneAt 0 from (tcAt_zero _).symm]
  exact ⟨_, (he.trans hf).trans hu⟩

end UnionCorr.KTT
