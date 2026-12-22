import StanleyConj.WindowDefs
import StanleyConj.GenGrMaps

/-!
# Tools for the window corollaries

Facts of commutative algebra about Hilbert functions, tangent cones and `K`-polynomials under a
renaming of the coordinates, used in `WindowCor.lean`, `TangentSpaceProof.lean`,
`ZetaReversal.lean` and other files. They are elementary, with no source.

* `GrMaps.hilb_eq`: cone rings related by a pair of graded maps (`GenGrMaps.lean`) have the same
  Hilbert function.
* `hilb_eq_of_isEquivariant`: an isomorphism `ℂ[σ]/I ≃ ℂ[τ]/J` sending each coordinate to a
  polynomial of the same weight, for nonzero weights and `J` homogeneous, gives equal Hilbert
  functions.
* `tangentConeIdeal_comap_renameEquiv`: the tangent cone commutes with a renaming of the
  coordinates by a bijection.
* `comap_map_rename_inl`: the extension of an ideal by free coordinates contracts to the ideal.
* `kPoly_comap_renameEquiv`: the `K`-polynomial under a renaming of the coordinates.
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

namespace Window

namespace ToolsAux

/-- The map `(ℂ[σ]/I)_γ → (ℂ[τ]/J)_γ` induced by a graded algebra map `Φ` with `Φ(I) ⊆ J`. -/
def gradedMap {σ τ G : Type*} (wσ : σ → G →₀ ℤ) (wτ : τ → G →₀ ℤ)
    (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ))
    (Φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (hΦ : ∀ v, IsWeightedHomogeneous wτ (Φ (X v)) (wσ v)) (hΦI : ∀ f ∈ I, Φ f ∈ J)
    (γ : G →₀ ℤ) :
    (gradedPiece wσ γ ⧸ (I.restrictScalars ℂ).comap (gradedPiece wσ γ).subtype) →ₗ[ℂ]
      (gradedPiece wτ γ ⧸ (J.restrictScalars ℂ).comap (gradedPiece wτ γ).subtype) :=
  Submodule.mapQ _ _
    (Φ.toLinearMap.restrict fun f (hf : f ∈ gradedPiece wσ γ) =>
      (StairTC.isWeightedHomogeneous_algHom Φ hΦ hf : Φ f ∈ gradedPiece wτ γ))
    fun _ hf => hΦI _ hf

/-- `gradedMap` on the class of `f` is the class of `Φ f`. -/
theorem gradedMap_mk {σ τ G : Type*} (wσ : σ → G →₀ ℤ) (wτ : τ → G →₀ ℤ)
    (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ))
    (Φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (hΦ : ∀ v, IsWeightedHomogeneous wτ (Φ (X v)) (wσ v)) (hΦI : ∀ f ∈ I, Φ f ∈ J)
    (γ : G →₀ ℤ) (f : gradedPiece wσ γ) :
    gradedMap wσ wτ I J Φ hΦ hΦI γ (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ⟨Φ f, StairTC.isWeightedHomogeneous_algHom Φ hΦ f.2⟩ :=
  rfl

/-- Renaming the coordinates preserves the total degree of a monomial. -/
theorem degree_mapDomain {σ τ : Type*} (e : σ → τ) (d : σ →₀ ℕ) :
    (Finsupp.mapDomain e d).degree = d.degree :=
  show (Finsupp.mapDomain e d).sum (fun _ n => n) = d.sum (fun _ n => n) from
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

/-- Renaming the coordinates by an injective map preserves the least degree of a monomial. -/
theorem lowDeg_rename {σ τ : Type*} (e : σ → τ) (he : Function.Injective e)
    (f : MvPolynomial σ ℂ) : lowDeg (rename e f) = lowDeg f := by
  classical
  have h : Finsupp.degree ∘ Finsupp.mapDomain e = (Finsupp.degree : (σ →₀ ℕ) → ℕ) :=
    funext (degree_mapDomain e)
  unfold lowDeg
  simp only [support_rename_of_injective he, Finset.image_image, h, Finset.image_nonempty]

/-- Renaming the coordinates by an injective map commutes with taking the form of least degree. -/
theorem lowForm_rename {σ τ : Type*} (e : σ → τ) (he : Function.Injective e)
    (f : MvPolynomial σ ℂ) : lowForm (rename e f) = rename e (lowForm f) := by
  unfold lowForm
  rw [lowDeg_rename e he]
  exact KTheory.component_map (1 : σ → ℕ) (1 : τ → ℕ) (rename e).toLinearMap
    (fun _ _ h => IsHomogeneous.rename_isHomogeneous h) f (lowDeg f)

/-- Renaming by `e` and then by `e.symm` is the identity. -/
theorem rename_symm_rename {σ τ : Type*} (e : σ ≃ τ) (f : MvPolynomial σ ℂ) :
    rename e.symm (rename e f) = f :=
  (renameEquiv ℂ e).symm_apply_apply f

/-- Renaming by `e.symm` and then by `e` is the identity. -/
theorem rename_rename_symm {σ τ : Type*} (e : σ ≃ τ) (g : MvPolynomial τ ℂ) :
    rename e (rename e.symm g) = g :=
  (renameEquiv ℂ e).apply_symm_apply g

end ToolsAux

open ToolsAux

/-- Cone rings related by a pair of graded maps have the same Hilbert function: the maps induce
inverse isomorphisms of the graded pieces. -/
theorem _root_.UnionCorr.GrMaps.hilb_eq {σ τ : Type*} {wσ : σ → TBasis →₀ ℤ}
    {wτ : τ → TBasis →₀ ℤ} {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)}
    (P : GrMaps wσ wτ I J) : hilb wσ I = hilb wτ J := by
  funext γ
  unfold hilb
  refine (LinearEquiv.ofLinear (gradedMap wσ wτ I J P.fwd P.fwd_hom P.fwd_mem γ)
    (gradedMap wτ wσ J I P.bwd P.bwd_hom P.bwd_mem γ) ?_ ?_).finrank_eq
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun g => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply, gradedMap_mk]
    rw [Submodule.Quotient.eq]
    exact P.fwd_bwd g
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun f => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply, gradedMap_mk]
    rw [Submodule.Quotient.eq]
    exact P.bwd_fwd f

/-- Let `wσ`, `wτ` be nonzero weights of the coordinates and `J` homogeneous for `wτ`. An algebra
isomorphism `ℂ[σ]/I ≃ ℂ[τ]/J` that sends each coordinate to a polynomial of the same weight
gives equal Hilbert functions: `hilb wσ I = hilb wτ J`. -/
theorem hilb_eq_of_isEquivariant {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] (wσ : σ → TBasis →₀ ℤ) (wτ : τ → TBasis →₀ ℤ) (hσ : ∀ v, wσ v ≠ 0)
    (hτ : ∀ u, wτ u ≠ 0) (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ))
    (hJ : IsHomogeneousIdeal wτ J)
    (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)) (he : IsEquivariant wσ wτ e) :
    hilb wσ I = hilb wτ J :=
  (GrMaps.nonempty_of_equiv hσ hτ hJ e he).some.hilb_eq

/-- For a bijection `e` of the coordinates, the tangent cone ideal of the preimage of `J` under
the renaming by `e` is the preimage of the tangent cone ideal of `J`. -/
theorem tangentConeIdeal_comap_renameEquiv {σ τ : Type*} (e : σ ≃ τ)
    (J : Ideal (MvPolynomial τ ℂ)) :
    tangentConeIdeal (J.comap (rename e)) = (tangentConeIdeal J).comap (rename e) := by
  apply le_antisymm
  · rw [tangentConeIdeal, Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, ← lowForm_rename e e.injective]
    exact Ideal.subset_span ⟨rename e f, hf, rfl⟩
  · have hmap : (tangentConeIdeal J).map (rename e.symm) ≤
        tangentConeIdeal (J.comap (rename e)) := by
      rw [tangentConeIdeal, Ideal.map_span, tangentConeIdeal, Ideal.span_le]
      rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      refine Ideal.subset_span ⟨rename e.symm g, ?_, (lowForm_rename _ e.symm.injective g)⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, rename_rename_symm]
      exact hg
    intro f hf
    rw [Ideal.mem_comap] at hf
    have h := hmap (Ideal.mem_map_of_mem (rename e.symm) hf)
    rwa [rename_symm_rename] at h

/-- The extension of an ideal `J` of `ℂ[α]` to `ℂ[α ⊕ β]` (free coordinates `β` added),
contracted back to `ℂ[α]`, is `J`. -/
theorem comap_map_rename_inl {α β : Type*} (J : Ideal (MvPolynomial α ℂ)) :
    (J.map (rename (Sum.inl : α → α ⊕ β))).comap (rename Sum.inl) = J := by
  refine le_antisymm ?_ Ideal.le_comap_map
  let φ : MvPolynomial (α ⊕ β) ℂ →ₐ[ℂ] MvPolynomial α ℂ := aeval (Sum.elim X 0)
  have hφ : ∀ f, φ (rename Sum.inl f) = f := by
    have h : φ.comp (rename Sum.inl) = AlgHom.id ℂ _ := by
      apply MvPolynomial.algHom_ext
      intro a
      simp [φ]
    intro f
    exact AlgHom.congr_fun h f
  have hle : J.map (rename (Sum.inl : α → α ⊕ β)) ≤ J.comap φ := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, Ideal.mem_comap, hφ]
    exact hf
  intro f hf
  rw [Ideal.mem_comap] at hf
  have h := hle hf
  rwa [Ideal.mem_comap, hφ] at h

/-- For a bijection `e : σ ≃ τ` of the coordinates, the `K`-polynomial of the preimage of `J`
under the renaming by `e`, for the weights `w ∘ e`, is the `K`-polynomial of `J` for `w`. -/
theorem kPoly_comap_renameEquiv {σ τ G : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] (e : σ ≃ τ) (w : τ → G →₀ ℤ) (J : Ideal (MvPolynomial τ ℂ)) :
    kPoly (fun x => w (e x)) (J.comap (rename e)) = kPoly w J := by
  have h : (J.comap (rename e)).map (renameEquiv ℂ e) = J := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      exact hf
    · intro g hg
      rw [← rename_rename_symm e g]
      refine Ideal.mem_map_of_mem (renameEquiv ℂ e) ?_
      rw [Ideal.mem_comap, rename_rename_symm]
      exact hg
  rw [← KWReverse.kPoly_map_rename e w (J.comap (rename e)), h]

end Window

end

end UnionCorr
