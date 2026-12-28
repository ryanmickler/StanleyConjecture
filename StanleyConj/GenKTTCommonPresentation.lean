import StanleyConj.GenKTTComparison

/-!
# Twisted equivariance from a common presentation

This file proves the conclusion of Statement 1.2(c) of `ktt_tangent_cones_note.tex` (unpublished,
8 December 2026) from one ring with two gradings. The ring is a quotient of a polynomial ring in
finitely many variables. It must be isomorphic to the cone ring of the parent for one grading and
to the ring of the product of the child cones for the other. This is the comparison of the two
actions in `notes/geometric_ktt/gktt_weights.md`, §1, equation (1). The presentation may have
linear equations, and its variables need not separate into two sets for the two children.
-/

open MvPolynomial Geo

namespace UnionCorr.KTT

/-- When the horizontal weights agree, forgetting dilation leaves exactly
the difference of the vertical exponents as the correction. -/
private theorem dropDeg_vertical_correction (v w : PlaneDegree) (hx : v .e1 = w .e1) :
    dropDeg v = dropDeg w + (v .e2 - w .e2) • wt2 0 1 := by
  ext b
  cases b <;> simp [dropDeg, Finsupp.eraseAddHom, wt2, hx]

/-- Restricting the joint grading of the two actions to their vertical
difference grades the common ideal, without assumptions on its generators. -/
private theorem vertical_correction_homogeneous {U : Type} [Fintype U] [DecidableEq U]
    {K : Ideal (MvPolynomial U ℂ)} {v w : U → PlaneDegree}
    (hv : IsHomogeneousIdeal v K) (hw : IsHomogeneousIdeal w K) :
    IsHomogeneousIdeal (fun i => Finsupp.single () (v i .e2 - w i .e2)) K := by
  have h := StairTC.isHomogeneousIdeal_comp (fun i => jointWeight (w i) (v i))
    ((Finsupp.singleAddHom ()).comp (verticalDifference original shifted)) K
    (joint_homogeneous hw hv)
  simpa only [verticalDifference, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply,
    original_jointWeight, shifted_jointWeight, Finsupp.singleAddHom_apply,
    Finsupp.applyAddHom_apply, Finsupp.sub_apply] using h

/-- Let `K` be an ideal in finitely many variables with two families of weights `v` and `w`.
Suppose the quotient by `K` is isomorphic to the cone ring of `T`, equivariantly for `v`, and
to the ring of the product of the cones of `A` and `B`, equivariantly for `w`. If every
variable has dilation degree one in both gradings and the horizontal weights of `v` and `w`
agree, then `TwistedStableIso T A B` holds.

The ideal `K` is homogeneous for both gradings, because the two target ideals are. The twist is
the difference of the vertical weights of `v` and `w`, and the proof adds no free variables. -/
theorem twistedStableIso_of_commonPresentation {T A B : Triple} {U : Type} [Fintype U]
    {K : Ideal (MvPolynomial U ℂ)} {v w : U → PlaneDegree}
    (hv : ∀ i, v i .deg = 1) (hw : ∀ i, w i .deg = 1) (hx : ∀ i, v i .e1 = w i .e1)
    {e : (MvPolynomial U ℂ ⧸ K) ≃ₐ[ℂ] (MvPolynomial T.V ℂ ⧸ T.tc)}
    {f : (MvPolynomial U ℂ ⧸ K) ≃ₐ[ℂ]
      (MvPolynomial (A.V ⊕ B.V) ℂ ⧸ prodIdeal A.tc B.tc)}
    (he : IsEquivariant v T.graded e) (hf : IsEquivariant w (Sum.elim A.graded B.graded) f) :
    TwistedStableIso T A B := by
  classical
  have hT : IsHomogeneousIdeal T.graded T.tc := LinCone.tc_homogeneous T.1 T.2.1 T.2.2
  have hAB : IsHomogeneousIdeal (Sum.elim A.graded B.graded) (prodIdeal A.tc B.tc) :=
    isHomogeneousIdeal_prodIdeal A.graded B.graded A.tc B.tc
      (LinCone.tc_homogeneous A.1 A.2.1 A.2.2) (LinCone.tc_homogeneous B.1 B.2.1 B.2.2)
  have he' := equivariant_symm he hT
  have hKv : IsHomogeneousIdeal v K := (equivariant_symm_iff he' hT).mp he
  have hKw : IsHomogeneousIdeal w K :=
    (equivariant_symm_iff (equivariant_symm hf hAB) hAB).mp hf
  let γ (i : U) := v i .e2 - w i .e2
  have hγ := vertical_correction_homogeneous hKv hKw
  obtain ⟨l, hl⟩ := equivariant_stab_zero T.graded T.tc
  obtain ⟨r, hr⟩ := equivariant_to_stab_zero (Sum.elim A.graded B.graded) (prodIdeal A.tc B.tc)
  have h₁ := isEquivariant_trans hl he'
  have h₂ := isEquivariant_trans hf hr
  refine ⟨U, inferInstance, K, fun i => dropDeg (w i), γ, 0, 0, Fin.elim0, Fin.elim0,
    l.trans e.symm, f.trans r, cone_of_degree hKv hv, hγ,
    linear_of_degree h₁ ?_ hv, linear_of_degree h₂ hw ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact T.graded_degree i
    · exact Fin.elim0 j
  · rintro ((i | j) | k)
    · exact A.graded_degree i
    · exact B.graded_degree j
    · exact Fin.elim0 k
  · have h := equivariant_restrict h₁ dropDeg
    have hT' : (fun i => dropDeg (Sum.elim T.graded Fin.elim0 i)) =
        Sum.elim T.w (Fin.elim0 : Fin 0 → PlaneDegree) := by
      funext i
      rcases i with i | j
      · exact congrFun T.drop_graded i
      · exact Fin.elim0 j
    have htwist : (fun i => dropDeg (v i)) =
        fun i => dropDeg (w i) + γ i • wt2 0 1 :=
      funext fun i => dropDeg_vertical_correction _ _ (hx i)
    rwa [hT', htwist] at h
  · have h := equivariant_restrict h₂ dropDeg
    have hAB' : (fun i => dropDeg (Sum.elim (Sum.elim A.graded B.graded) Fin.elim0 i)) =
        Sum.elim (Sum.elim A.w B.w) (Fin.elim0 : Fin 0 → PlaneDegree) := by
      funext i
      rcases i with (i | j) | k
      · exact congrFun A.drop_graded i
      · exact congrFun B.drop_graded j
      · exact Fin.elim0 k
    rwa [hAB'] at h

end UnionCorr.KTT
