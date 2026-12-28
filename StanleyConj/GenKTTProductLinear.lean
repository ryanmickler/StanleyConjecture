import StanleyConj.GenTangentCone
import StanleyConj.WGAFlatTensor
import StanleyConj.WGAAssembly

/-!
# Composition and products of linear quotient isomorphisms

An isomorphism of quotients of polynomial rings is *horizontal* if it sends each variable to
the class of a linear form of the same horizontal weight (`HorizontalIso`). The isomorphisms of
cone rings in §6 of `notes/geometric_ktt/horn_separation.md` have this property. This file proves
that it is preserved by composition and by products. The ideals need not be homogeneous. The same
statements for linear isomorphisms, without weights, are the case of zero weights.
-/

open MvPolynomial Geo

namespace UnionCorr

variable {σ τ υ κ : Type*}
  {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)}
  {K : Ideal (MvPolynomial υ ℂ)} {M : Ideal (MvPolynomial κ ℂ)}
  {e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)}

namespace KTT

/-- A quotient isomorphism is horizontal if each variable maps to the class of a linear form of
the same horizontal weight. The two families of integer weights are `v` and `w`. -/
def HorizontalIso (v : σ → ℤ) (w : τ → ℤ)
    (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)) : Prop :=
  ∀ i : σ, ∃ g : MvPolynomial τ ℂ, g.IsHomogeneous 1 ∧ g.IsWeightedHomogeneous w (v i) ∧
    e (Ideal.Quotient.mk I (X i)) = Ideal.Quotient.mk J g

variable {v : σ → ℤ} {w : τ → ℤ} {x : υ → ℤ} {y : κ → ℤ}

/-- A horizontal isomorphism is linear. -/
theorem HorizontalIso.linear (he : HorizontalIso v w e) : IsLinearIso e := by
  intro i
  obtain ⟨g, hg, _, hi⟩ := he i
  exact ⟨g, hg, hi⟩

/-- With zero weights every linear quotient isomorphism is horizontal. -/
theorem HorizontalIso.of_linear (he : IsLinearIso e) : HorizontalIso 0 0 e := by
  intro i
  obtain ⟨g, hg, hi⟩ := he i
  refine ⟨g, hg, ?_, hi⟩
  intro m _
  simp [Finsupp.weight_apply]

/-- The composite of two horizontal isomorphisms is horizontal. -/
theorem HorizontalIso.trans {f : (MvPolynomial τ ℂ ⧸ J) ≃ₐ[ℂ] (MvPolynomial υ ℂ ⧸ K)}
    (he : HorizontalIso v w e) (hf : HorizontalIso w x f) :
    HorizontalIso v x (e.trans f) := by
  choose g hg hw heq using hf
  intro i
  obtain ⟨p, hp, hv, hi⟩ := he i
  refine ⟨aeval g p, ?_, isWeightedHomogeneous_aeval hv g hw, ?_⟩
  · exact isWeightedHomogeneous_aeval (w := (1 : τ → ℕ)) (w' := (1 : υ → ℕ)) hp g hg
  · rw [AlgEquiv.trans_apply, hi, algEquiv_mk_eq_aeval f g heq]

/-- Two horizontal isomorphisms induce a horizontal isomorphism between the coordinate rings of
the products, for the combined weights. The map constructed is the tensor product of the two
given maps. -/
theorem HorizontalIso.prod {f : (MvPolynomial υ ℂ ⧸ K) ≃ₐ[ℂ] (MvPolynomial κ ℂ ⧸ M)}
    (he : HorizontalIso v w e) (hf : HorizontalIso x y f) :
    ∃ F : (MvPolynomial (σ ⊕ υ) ℂ ⧸ prodIdeal I K) ≃ₐ[ℂ]
        (MvPolynomial (τ ⊕ κ) ℂ ⧸ prodIdeal J M),
      HorizontalIso (Sum.elim v x) (Sum.elim w y) F := by
  rw [show prodIdeal I K = WGA.idealK I K from rfl,
    show prodIdeal J M = WGA.idealK J M from rfl]
  let A := (WGA.tensorEquiv I K).restrictScalars ℂ
  let B := (WGA.tensorEquiv J M).restrictScalars ℂ
  refine ⟨(A.trans (Algebra.TensorProduct.congr e f)).trans B.symm, ?_⟩
  rintro (i | j)
  · obtain ⟨p, hp, hw, hi⟩ := he i
    refine ⟨rename Sum.inl p, hp.rename_isHomogeneous,
      ProductAux.isWeightedHomogeneous_rename _ _ hw, ?_⟩
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, AlgEquiv.trans_apply,
      ← rename_X Sum.inl i, AlgEquiv.restrictScalars_apply, AlgEquiv.restrictScalars_apply,
      WGA.tensorEquiv_mk_inl, WGA.tensorEquiv_mk_inl]
    simp [hi]
  · obtain ⟨q, hq, hy, hj⟩ := hf j
    refine ⟨rename Sum.inr q, hq.rename_isHomogeneous,
      ProductAux.isWeightedHomogeneous_rename _ _ hy, ?_⟩
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, AlgEquiv.trans_apply,
      ← rename_X Sum.inr j, AlgEquiv.restrictScalars_apply, AlgEquiv.restrictScalars_apply,
      WGA.tensorEquiv_mk_inr, WGA.tensorEquiv_mk_inr]
    simp [hj]

end KTT

open KTT

/-- The composite of two linear quotient isomorphisms is linear. -/
theorem IsLinearIso.trans {f : (MvPolynomial τ ℂ ⧸ J) ≃ₐ[ℂ] (MvPolynomial υ ℂ ⧸ K)}
    (he : IsLinearIso e) (hf : IsLinearIso f) : IsLinearIso (e.trans f) :=
  ((HorizontalIso.of_linear he).trans (HorizontalIso.of_linear hf)).linear

/-- Two linear quotient isomorphisms induce a linear isomorphism on the
coordinate rings of their scheme products. -/
theorem IsLinearIso.prod {f : (MvPolynomial υ ℂ ⧸ K) ≃ₐ[ℂ] (MvPolynomial κ ℂ ⧸ M)}
    (he : IsLinearIso e) (hf : IsLinearIso f) :
    ∃ F : (MvPolynomial (σ ⊕ υ) ℂ ⧸ prodIdeal I K) ≃ₐ[ℂ]
        (MvPolynomial (τ ⊕ κ) ℂ ⧸ prodIdeal J M), IsLinearIso F := by
  obtain ⟨F, hF⟩ := (HorizontalIso.of_linear he).prod (HorizontalIso.of_linear hf)
  exact ⟨F, hF.linear⟩

end UnionCorr
