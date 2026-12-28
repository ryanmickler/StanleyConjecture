import StanleyConj.GenKTTAction
import StanleyConj.GenKTTDilation
import StanleyConj.GenKTTProduct
import StanleyConj.GenKTTProductIso
import StanleyConj.GenKTTRename

/-!
# Comparison with the stable Geometric KTT statement

Parts (b) and (c) of Statement 1.2, in the forms `ConeProdIso` and `TwistedStableIso` of `GenKTT`,
follow from the simultaneous coordinates of (1) in `notes/geometric_ktt/gktt_weights.md`. Both
isomorphisms factor through an intermediate ring: the coordinate ring of the product of the cones
of `A` and `B` in their ambient spaces. This ring has two gradings, by the weights transported
from `T` and by the children's own weights. They have the same dilation degrees and horizontal
weights, and their vertical weights differ by the correction `gamma`. No free variables have to be
added on either side of the twisted isomorphism.
-/

open MvPolynomial Geo

noncomputable section
namespace UnionCorr.KTT.SplitCoordinates

variable {T A B : Triple} (S : SplitCoordinates T A B)

/-- The coordinates on the product of the ambient spaces of `A` and `B`. -/
abbrev Variables := S.left.Coord ⊕ S.right.Coord

/-- The ideal of the product of the cones of `A` and `B`. The quotient by this ideal is the
intermediate ring. -/
abbrev equationsIdeal : Ideal (MvPolynomial S.Variables ℂ) :=
  prodIdeal S.left.coneIdeal S.right.coneIdeal

/-- The coordinate ring of the cone of `T` in its chart is isomorphic to the intermediate ring.
The isomorphism is equivariant for the weights of `T` on one side and the transported weights
on the other. It passes from the chart to the ambient space of `T` and then renames the
variables along `join`. -/
theorem from_parent :
    ∃ e : (MvPolynomial T.V ℂ ⧸ T.tc) ≃ₐ[ℂ] (MvPolynomial S.Variables ℂ ⧸ S.equationsIdeal),
      IsEquivariant T.graded S.transported e := by
  obtain ⟨f, hf⟩ := S.parent.cone_equiv
  have h := equivariant_rename S.join S.parent.weight S.parent.coneIdeal
  rw [S.equations] at h
  obtain ⟨g, hg⟩ := h
  exact ⟨f.trans g, isEquivariant_trans hf hg⟩

/-- The intermediate ring is isomorphic to the coordinate ring of the product of the cones of
`A` and `B` in their charts. The isomorphism is equivariant for the children's own weights on
both sides. -/
theorem to_children :
    ∃ e : (MvPolynomial S.Variables ℂ ⧸ S.equationsIdeal) ≃ₐ[ℂ]
        (MvPolynomial (A.V ⊕ B.V) ℂ ⧸ prodIdeal A.tc B.tc),
      IsEquivariant S.centred (Sum.elim A.graded B.graded) e := by
  classical
  obtain ⟨f, hf⟩ := S.left.cone_equiv
  obtain ⟨g, hg⟩ := S.right.cone_equiv
  obtain ⟨e, he⟩ := equivariant_prod hf hg
  exact ⟨e.symm, equivariant_symm he
    (isHomogeneousIdeal_prodIdeal _ _ _ _ S.left.homogeneous S.right.homogeneous)⟩

/-- The transported weights and the children's own weights have the same dilation components. -/
theorem same_dilation :
    (fun i => dilation (S.transported i)) = (fun i => dilation (S.centred i)) := by
  funext i
  change Finsupp.single TBasis.deg (S.transported i .deg) =
    Finsupp.single TBasis.deg (S.centred i .deg)
  cases i <;> simp [transported, centred, TangentCoordinates.degree]

include S in
/-- **Statement 1.2(b) from simultaneous coordinates.** There is a linear isomorphism of the
tangent cone of `T` with the product of the tangent cones of `A` and `B`. The proof composes
`from_parent` and `to_children` as graded maps for the dilation degree, on which the two
gradings of the intermediate ring agree. -/
theorem coneProdIso : ConeProdIso T A B := by
  obtain ⟨e, he⟩ := S.from_parent
  obtain ⟨f, hf⟩ := S.to_children
  have h := equivariant_restrict he dilation
  rw [S.same_dilation] at h
  refine ⟨e.trans f, linear_of_degree (isEquivariant_trans h (equivariant_restrict hf dilation))
    (fun i => ?_) ?_⟩
  · simp [dilation, T.graded_degree]
  · rintro (i | j) <;> simp [dilation, Triple.graded_degree]

/-- If the monomial points of `A` and `B` lie on their union correspondences, the product ideal
is homogeneous for the integer weights `gamma`. The one-parameter group with these weights
therefore preserves the product of the two cones as a scheme. -/
theorem gamma_homogeneous (hA : A.OnU) (hB : B.OnU) :
    IsHomogeneousIdeal (fun i => Finsupp.single () (S.gamma i)) S.equationsIdeal := by
  classical
  have he : (fun i => Finsupp.single () (S.gamma i)) =
      Sum.elim (fun i => Finsupp.single () (S.gamma (.inl i)))
        (fun i => Finsupp.single () (S.gamma (.inr i))) := by
    funext i
    cases i <;> rfl
  rw [he]
  exact isHomogeneousIdeal_prodIdeal _ _ _ _
    (S.gamma_left_homogeneous hB) (S.gamma_right_homogeneous hA)

/-- After forgetting the dilation degree, the transported weight is the child's own weight plus
`gamma` times `ε₂`. This is the form of the twist in `TwistedStableIso`. -/
theorem drop_transported : (fun i => dropDeg (S.transported i)) =
    fun i => dropDeg (S.centred i) + S.gamma i • wt2 0 1 := by
  funext i
  rw [S.transported_eq, map_add, map_zsmul]
  have h : dropDeg (wt2 0 1) = wt2 0 1 := by
    ext b
    cases b <;> simp [dropDeg, Finsupp.eraseAddHom, wt2]
  rw [h]

include S in
/-- **Statement 1.2(c) from simultaneous coordinates.** If the monomial points of `A` and `B`
lie on their union correspondences, then `TwistedStableIso T A B` holds. The proof takes the
product ideal as the common ideal and `gamma` as the twist, and adds no free variables. -/
theorem twistedStableIso (hA : A.OnU) (hB : B.OnU) : TwistedStableIso T A B := by
  classical
  obtain ⟨e, he⟩ := S.from_parent
  obtain ⟨f, hf⟩ := S.to_children
  obtain ⟨u, hu⟩ := equivariant_stab_zero T.graded T.tc
  obtain ⟨v, hv⟩ := equivariant_to_stab_zero (Sum.elim A.graded B.graded) (prodIdeal A.tc B.tc)
  have hu' := isEquivariant_trans hu he
  have hv' := isEquivariant_trans hf hv
  refine ⟨S.Variables, inferInstance, S.equationsIdeal, fun i => dropDeg (S.centred i),
    S.gamma, 0, 0, Fin.elim0, Fin.elim0, u.trans e, f.trans v,
    cone_of_degree S.product_homogeneous (fun i => S.parent.degree (S.join i)),
    S.gamma_homogeneous hA hB, linear_of_degree hu' ?_ ?_, linear_of_degree hv' ?_ ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact T.graded_degree i
    · exact Fin.elim0 j
  · exact fun i => S.parent.degree _
  · rintro (i | j)
    · exact S.left.degree i
    · exact S.right.degree j
  · rintro ((i | j) | k)
    · exact A.graded_degree i
    · exact B.graded_degree j
    · exact Fin.elim0 k
  · have h := equivariant_restrict hu' dropDeg
    have ht : (fun i => dropDeg (Sum.elim T.graded Fin.elim0 i)) =
        Sum.elim T.w (Fin.elim0 : Fin 0 → PlaneDegree) := by
      funext i
      cases i with
      | inl j => exact congrFun T.drop_graded j
      | inr j => exact Fin.elim0 j
    rwa [ht, S.drop_transported] at h
  · have h := equivariant_restrict hv' dropDeg
    have ht : (fun i => dropDeg (Sum.elim (Sum.elim A.graded B.graded) Fin.elim0 i)) =
        Sum.elim (Sum.elim A.w B.w) (Fin.elim0 : Fin 0 → PlaneDegree) := by
      funext i
      rcases i with ((j | j) | j)
      · exact congrFun A.drop_graded j
      · exact congrFun B.drop_graded j
      · exact Fin.elim0 j
    rwa [ht] at h

end UnionCorr.KTT.SplitCoordinates
