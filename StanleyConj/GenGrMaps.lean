import StanleyConj.UnionTCEquiv

/-!
# Graded maps between cone rings

An equivariant isomorphism `ℂ[σ]/I ≃ ℂ[τ]/J` of the kind given by the tangent-cone theorems of
the library lifts to algebra maps `fwd : ℂ[σ] → ℂ[τ]` and `bwd : ℂ[τ] → ℂ[σ]` that send each
coordinate to a homogeneous polynomial of its weight and are inverse to each other modulo `I` and
`J` (`StairTC.exists_maps_of_equiv`). `GrMaps wσ wτ I J` records such a pair. Unlike isomorphisms
of quotients, these pairs extend directly by free variables and compose directly, which is how the
chain of tangent-cone isomorphisms at an L-shaped triple is assembled (`Zeta.lShapedChain`,
`ZetaClass.lean`). The file is elementary and uses no external source.

* `GrMaps`: the structure; `GrMaps.symm`, `GrMaps.trans`, `GrMaps.ofEq`.
* `GrMaps.nonempty_of_equiv`: the pair given by an equivariant isomorphism.
* `GrMaps.sumFree`: the extension by free variables of a common weight.
* `GrMaps.rename`: the transport along a bijection of the variables, and `GrMaps.assocFree`,
  the reassociation of free variables.
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

/-- An algebra endomorphism that fixes every coordinate modulo an ideal `K` fixes every
polynomial modulo `K`. -/
theorem sub_mem_of_algHom_X {σ : Type*} (χ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ)
    (K : Ideal (MvPolynomial σ ℂ)) (h : ∀ v, χ (X v) - X v ∈ K) (f : MvPolynomial σ ℂ) :
    χ f - f ∈ K := by
  have e : (Ideal.Quotient.mkₐ ℂ K).comp χ = Ideal.Quotient.mkₐ ℂ K := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq.mpr (h v)
  have := AlgHom.congr_fun e f
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  exact Ideal.Quotient.eq.mp this

/-- **Graded maps between the cone rings `ℂ[σ]/I` and `ℂ[τ]/J`.** Algebra maps `fwd` and `bwd`
that send each coordinate to a polynomial homogeneous of the coordinate's weight, send `I` into
`J` and `J` into `I`, and are inverse to each other modulo `I` and `J`. They induce an
isomorphism `ℂ[σ]/I ≃ ℂ[τ]/J` that is equivariant for the weights `wσ` and `wτ`. -/
structure GrMaps {σ τ : Type*} (wσ : σ → TBasis →₀ ℤ) (wτ : τ → TBasis →₀ ℤ)
    (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ)) where
  /-- The map from `ℂ[σ]` to `ℂ[τ]`. -/
  fwd : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ
  /-- The map from `ℂ[τ]` to `ℂ[σ]`. -/
  bwd : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ
  fwd_hom : ∀ v, IsWeightedHomogeneous wτ (fwd (X v)) (wσ v)
  bwd_hom : ∀ u, IsWeightedHomogeneous wσ (bwd (X u)) (wτ u)
  fwd_mem : ∀ f ∈ I, fwd f ∈ J
  bwd_mem : ∀ g ∈ J, bwd g ∈ I
  bwd_fwd : ∀ f, bwd (fwd f) - f ∈ I
  fwd_bwd : ∀ g, fwd (bwd g) - g ∈ J

namespace GrMaps

variable {σ τ υ : Type*} {wσ : σ → TBasis →₀ ℤ} {wτ : τ → TBasis →₀ ℤ} {wυ : υ → TBasis →₀ ℤ}
  {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)} {K : Ideal (MvPolynomial υ ℂ)}

/-- The same pair in the other direction. -/
def symm (P : GrMaps wσ wτ I J) : GrMaps wτ wσ J I where
  fwd := P.bwd
  bwd := P.fwd
  fwd_hom := P.bwd_hom
  bwd_hom := P.fwd_hom
  fwd_mem := P.bwd_mem
  bwd_mem := P.fwd_mem
  bwd_fwd := P.fwd_bwd
  fwd_bwd := P.bwd_fwd

/-- The composite of two pairs. -/
def trans (P : GrMaps wσ wτ I J) (Q : GrMaps wτ wυ J K) : GrMaps wσ wυ I K where
  fwd := Q.fwd.comp P.fwd
  bwd := P.bwd.comp Q.bwd
  fwd_hom v := StairTC.isWeightedHomogeneous_algHom Q.fwd Q.fwd_hom (P.fwd_hom v)
  bwd_hom u := StairTC.isWeightedHomogeneous_algHom P.bwd P.bwd_hom (Q.bwd_hom u)
  fwd_mem f hf := Q.fwd_mem _ (P.fwd_mem f hf)
  bwd_mem g hg := P.bwd_mem _ (Q.bwd_mem g hg)
  bwd_fwd f := by
    have h := P.bwd_mem _ (Q.bwd_fwd (P.fwd f))
    rw [map_sub] at h
    have := I.add_mem h (P.bwd_fwd f)
    simpa only [AlgHom.comp_apply, sub_add_sub_cancel] using this
  fwd_bwd g := by
    have h := Q.fwd_mem _ (P.fwd_bwd (Q.bwd g))
    rw [map_sub] at h
    have := K.add_mem h (Q.fwd_bwd g)
    simpa only [AlgHom.comp_apply, sub_add_sub_cancel] using this

/-- The identity, between quotients by equal ideals. -/
def ofEq {I' : Ideal (MvPolynomial σ ℂ)} (h : I = I') : GrMaps wσ wσ I I' where
  fwd := AlgHom.id ℂ _
  bwd := AlgHom.id ℂ _
  fwd_hom v := isWeightedHomogeneous_X ℂ wσ v
  bwd_hom v := isWeightedHomogeneous_X ℂ wσ v
  fwd_mem f hf := h ▸ hf
  bwd_mem f hf := h ▸ hf
  bwd_fwd f := by simp
  fwd_bwd f := by simp

/-- The same pair for propositionally equal weights. -/
def castW {wσ' : σ → TBasis →₀ ℤ} {wτ' : τ → TBasis →₀ ℤ} (P : GrMaps wσ wτ I J)
    (h1 : wσ = wσ') (h2 : wτ = wτ') : GrMaps wσ' wτ' I J :=
  h1 ▸ h2 ▸ P

/-- An equivariant isomorphism of quotients, with nonzero weights and `J` homogeneous, gives a
pair of graded maps (`StairTC.exists_maps_of_equiv`). -/
theorem nonempty_of_equiv [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (hσ : ∀ v, wσ v ≠ 0) (hτ : ∀ u, wτ u ≠ 0)
    (hJ : IsHomogeneousIdeal wτ J) (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J))
    (he : IsEquivariant wσ wτ e) : Nonempty (GrMaps wσ wτ I J) := by
  obtain ⟨-, Φ, Ψ, hΦ, hΨ, -, -, h1, h2, h3, h4, -⟩ :=
    StairTC.exists_maps_of_equiv wσ wτ hσ hτ I J hJ e he
  exact ⟨⟨Φ, Ψ, hΦ, hΨ, h1, h2, h3, h4⟩⟩

/-! ## Free variables -/

section Free

variable {κ : Type*} (wκ : κ → TBasis →₀ ℤ)

/-- Renaming into the left summand preserves weighted homogeneity for `Sum.elim w w'`. -/
theorem isWeightedHomogeneous_rename_inl {α β : Type*} {w : α → TBasis →₀ ℤ}
    (w' : β → TBasis →₀ ℤ) {f : MvPolynomial α ℂ} {m : TBasis →₀ ℤ}
    (hf : IsWeightedHomogeneous w f m) :
    IsWeightedHomogeneous (Sum.elim w w') (MvPolynomial.rename Sum.inl f) m :=
  StairTC.isWeightedHomogeneous_algHom (MvPolynomial.rename Sum.inl)
    (fun v => by rw [rename_X]; exact isWeightedHomogeneous_X ℂ _ _) hf

/-- The extension of an algebra map by the identity on free variables `κ`. -/
def extFree (Φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ) :
    MvPolynomial (σ ⊕ κ) ℂ →ₐ[ℂ] MvPolynomial (τ ⊕ κ) ℂ :=
  aeval (Sum.elim (fun v => rename Sum.inl (Φ (X v))) fun k => X (Sum.inr k))

theorem extFree_X_inl (Φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ) (v : σ) :
    extFree (κ := κ) Φ (X (Sum.inl v)) = rename Sum.inl (Φ (X v)) := by
  simp [extFree]

theorem extFree_X_inr (Φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ) (k : κ) :
    extFree Φ (X (Sum.inr k) : MvPolynomial (σ ⊕ κ) ℂ) = X (Sum.inr k) := by
  simp [extFree]

theorem extFree_comp_rename (Φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ) :
    (extFree (κ := κ) Φ).comp (rename Sum.inl) = (rename Sum.inl).comp Φ := by
  apply MvPolynomial.algHom_ext
  intro v
  simp [extFree]

theorem extFree_rename (Φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ) (f : MvPolynomial σ ℂ) :
    extFree (κ := κ) Φ (rename Sum.inl f) = rename Sum.inl (Φ f) :=
  AlgHom.congr_fun (extFree_comp_rename Φ) f

theorem extFree_comp (Φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (Ψ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial υ ℂ) :
    (extFree (κ := κ) Ψ).comp (extFree Φ) = extFree (Ψ.comp Φ) := by
  apply MvPolynomial.algHom_ext
  rintro (v | k)
  · simp only [AlgHom.comp_apply, extFree_X_inl, extFree_rename]
  · simp only [AlgHom.comp_apply, extFree_X_inr]

theorem map_le_of_extFree (Φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ) (hΦ : ∀ f ∈ I, Φ f ∈ J)
    (f : MvPolynomial (σ ⊕ κ) ℂ) (hf : f ∈ I.map (rename Sum.inl)) :
    extFree Φ f ∈ J.map (rename (Sum.inl : τ → τ ⊕ κ)) := by
  have hle : I.map (rename (Sum.inl : σ → σ ⊕ κ)) ≤
      (J.map (rename (Sum.inl : τ → τ ⊕ κ))).comap (extFree Φ) := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, Ideal.mem_comap, ← AlgHom.coe_toRingHom, ← AlgHom.coe_toRingHom,
      AlgHom.coe_toRingHom, AlgHom.coe_toRingHom, extFree_rename]
    exact Ideal.mem_map_of_mem _ (hΦ g hg)
  exact hle hf

/-- **Extension by free variables.** A pair of graded maps for `I` and `J` extends, by the
identity on free variables `κ` of weights `wκ`, to a pair for the extensions of `I` and `J`. -/
def sumFree (P : GrMaps wσ wτ I J) :
    GrMaps (Sum.elim wσ wκ) (Sum.elim wτ wκ) (I.map (rename Sum.inl))
      (J.map (rename (Sum.inl : τ → τ ⊕ κ))) where
  fwd := extFree P.fwd
  bwd := extFree P.bwd
  fwd_hom := by
    rintro (v | k)
    · rw [extFree_X_inl]
      exact isWeightedHomogeneous_rename_inl wκ (P.fwd_hom v)
    · rw [extFree_X_inr]
      exact isWeightedHomogeneous_X ℂ _ _
  bwd_hom := by
    rintro (u | k)
    · rw [extFree_X_inl]
      exact isWeightedHomogeneous_rename_inl wκ (P.bwd_hom u)
    · rw [extFree_X_inr]
      exact isWeightedHomogeneous_X ℂ _ _
  fwd_mem := map_le_of_extFree P.fwd P.fwd_mem
  bwd_mem := map_le_of_extFree P.bwd P.bwd_mem
  bwd_fwd := by
    refine sub_mem_of_algHom_X ((extFree P.bwd).comp (extFree P.fwd)) _ ?_
    rintro (v | k)
    · rw [extFree_comp, extFree_X_inl, show (X (Sum.inl v) : MvPolynomial (σ ⊕ κ) ℂ) =
        MvPolynomial.rename Sum.inl (X v) from (rename_X _ _).symm, ← map_sub]
      exact Ideal.mem_map_of_mem _ (P.bwd_fwd (X v))
    · simp [extFree_X_inr]
  fwd_bwd := by
    refine sub_mem_of_algHom_X ((extFree P.fwd).comp (extFree P.bwd)) _ ?_
    rintro (u | k)
    · rw [extFree_comp, extFree_X_inl, show (X (Sum.inl u) : MvPolynomial (τ ⊕ κ) ℂ) =
        MvPolynomial.rename Sum.inl (X u) from (rename_X _ _).symm, ← map_sub]
      exact Ideal.mem_map_of_mem _ (P.fwd_bwd (X u))
    · simp [extFree_X_inr]

end Free

/-! ## Renaming the variables -/

/-- **Transport along a bijection of the variables.** For `e : σ ≃ σ'`, renaming gives a pair
between `I` and its image `I.map (rename e)`, for the weights `wσ` and `wσ ∘ e.symm`. -/
def rename {σ' : Type*} (e : σ ≃ σ') : GrMaps wσ (wσ ∘ e.symm) I (I.map (MvPolynomial.rename e)) where
  fwd := MvPolynomial.rename e
  bwd := MvPolynomial.rename e.symm
  fwd_hom v := by
    rw [rename_X]
    have := isWeightedHomogeneous_X ℂ (wσ ∘ e.symm) (e v)
    simpa using this
  bwd_hom u := by
    rw [rename_X]
    exact isWeightedHomogeneous_X ℂ wσ (e.symm u)
  fwd_mem f hf := Ideal.mem_map_of_mem _ hf
  bwd_mem g hg := by
    have hle : I.map (MvPolynomial.rename e) ≤ I.comap (MvPolynomial.rename e.symm) := by
      rw [Ideal.map_le_iff_le_comap]
      intro f hf
      rw [Ideal.mem_comap, Ideal.mem_comap]
      simpa [rename_rename] using hf
    exact hle hg
  bwd_fwd f := by simp
  fwd_bwd g := by simp

/-- **Reassociating free variables.** A pair whose target is `K × ℂ^β × ℂ^γ`, written over
`(α ⊕ β) ⊕ γ`, gives a pair with target written over `α ⊕ (β ⊕ γ)`. -/
def assocFree {α β γ : Type*} {wa : α → TBasis →₀ ℤ} {wb : β → TBasis →₀ ℤ}
    {wc : γ → TBasis →₀ ℤ} {K : Ideal (MvPolynomial α ℂ)}
    (P : GrMaps wσ (Sum.elim (Sum.elim wa wb) wc) I
      ((K.map (MvPolynomial.rename (Sum.inl : α → α ⊕ β))).map
        (MvPolynomial.rename (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ γ)))) :
    GrMaps wσ (Sum.elim wa (Sum.elim wb wc)) I
      (K.map (MvPolynomial.rename (Sum.inl : α → α ⊕ (β ⊕ γ)))) :=
  ((P.trans (rename (Equiv.sumAssoc α β γ))).trans (ofEq (by
    rw [Ideal.map_mapₐ, Ideal.map_mapₐ, MvPolynomial.rename_comp_rename,
      MvPolynomial.rename_comp_rename]
    rfl))).castW rfl (by funext x; rcases x with x | x | x <;> rfl)

end GrMaps

end

end UnionCorr
