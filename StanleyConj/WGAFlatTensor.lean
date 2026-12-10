import StanleyConj.WGAFlatSetup

/-!
# Window germ note: `ℂ[α ⊕ β]/(𝔧 + 𝔠)` is flat over `ℂ[α]/𝔧`

For ideals `𝔧 ⊆ ℂ[α]` and `𝔠 ⊆ ℂ[β]` let `R = ℂ[α]/𝔧`, `R_0 = ℂ[β]/𝔠` and
`S_0 = ℂ[α ⊕ β]/K` with `K = idealK 𝔧 𝔠`, an `R`-algebra by `algRS`.

* `tensorEquiv`: the `R`-algebra isomorphism `S_0 ≅ R ⊗_ℂ R_0`, which sends the class of
  `rename Sum.inl g` to `g ⊗ 1` and the class of `rename Sum.inr h` to `1 ⊗ h`.
* `flat_RS`: `S_0` is flat over `R`, since `R ⊗_ℂ R_0` is a base change of the `ℂ`-vector space
  `R_0`.

This is used for the flatness of `C` over `A` in Lemma 4.2 (iii) of `window_germ_algebraic.tex`
(version of 8 December 2026, ours, unpublished), Remark `rem:nocompl`: `C` is flat over `A`, as a
localization of `A ⊗_ℂ R_0`, which is free over `A`.
-/

open MvPolynomial TensorProduct

namespace UnionCorr

namespace WGA

noncomputable section

variable {α β : Type*} (𝔧 : Ideal (MvPolynomial α ℂ)) (𝔠 : Ideal (MvPolynomial β ℂ))

/-- The `ℂ`-algebra map `ℂ[α ⊕ β] → ℂ[α]/𝔧 ⊗_ℂ ℂ[β]/𝔠` with `X (inl i) ↦ X i ⊗ 1` and
`X (inr j) ↦ 1 ⊗ X j`. -/
def tensorPoly :
    MvPolynomial (α ⊕ β) ℂ →ₐ[ℂ] (MvPolynomial α ℂ ⧸ 𝔧) ⊗[ℂ] (MvPolynomial β ℂ ⧸ 𝔠) :=
  aeval (Sum.elim (fun i => Ideal.Quotient.mk 𝔧 (X i) ⊗ₜ[ℂ] 1)
    (fun j => 1 ⊗ₜ[ℂ] Ideal.Quotient.mk 𝔠 (X j)))

theorem tensorPoly_comp_inl :
    (tensorPoly 𝔧 𝔠).comp (rename Sum.inl) =
      Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ ℂ 𝔧) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [tensorPoly]

theorem tensorPoly_comp_inr :
    (tensorPoly 𝔧 𝔠).comp (rename Sum.inr) =
      Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ ℂ 𝔠) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp [tensorPoly]

theorem tensorPoly_inl (g : MvPolynomial α ℂ) :
    tensorPoly 𝔧 𝔠 (rename Sum.inl g) = Ideal.Quotient.mk 𝔧 g ⊗ₜ 1 :=
  AlgHom.congr_fun (tensorPoly_comp_inl 𝔧 𝔠) g

theorem tensorPoly_inr (h : MvPolynomial β ℂ) :
    tensorPoly 𝔧 𝔠 (rename Sum.inr h) = 1 ⊗ₜ Ideal.Quotient.mk 𝔠 h :=
  AlgHom.congr_fun (tensorPoly_comp_inr 𝔧 𝔠) h

theorem idealK_le_ker_tensorPoly : idealK 𝔧 𝔠 ≤ RingHom.ker (tensorPoly 𝔧 𝔠) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change tensorPoly 𝔧 𝔠 (rename Sum.inl g) = 0
    rw [tensorPoly_inl, Ideal.Quotient.eq_zero_iff_mem.mpr hg, zero_tmul]
  · rw [Ideal.map_le_iff_le_comap]
    intro h hh
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change tensorPoly 𝔧 𝔠 (rename Sum.inr h) = 0
    rw [tensorPoly_inr, Ideal.Quotient.eq_zero_iff_mem.mpr hh, tmul_zero]

/-- The `ℂ`-algebra map `S_0 = ℂ[α ⊕ β]/K → ℂ[α]/𝔧 ⊗_ℂ ℂ[β]/𝔠` induced by `tensorPoly`. -/
def tensorFwd :
    (MvPolynomial (α ⊕ β) ℂ ⧸ idealK 𝔧 𝔠) →ₐ[ℂ]
      (MvPolynomial α ℂ ⧸ 𝔧) ⊗[ℂ] (MvPolynomial β ℂ ⧸ 𝔠) :=
  Ideal.Quotient.liftₐ _ (tensorPoly 𝔧 𝔠) (fun _ hg => idealK_le_ker_tensorPoly 𝔧 𝔠 hg)

theorem tensorFwd_mk (g : MvPolynomial (α ⊕ β) ℂ) :
    tensorFwd 𝔧 𝔠 (Ideal.Quotient.mk _ g) = tensorPoly 𝔧 𝔠 g :=
  rfl

theorem le_comap_idealK_inr : 𝔠 ≤ (idealK 𝔧 𝔠).comap (rename Sum.inr : _ →ₐ[ℂ] _) :=
  fun _ hh => Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hh)

/-- The map `R_0 = ℂ[β]/𝔠 → S_0 = ℂ[α ⊕ β]/K` induced by `ℂ[β] → ℂ[α ⊕ β]`. -/
def fiberMap : (MvPolynomial β ℂ ⧸ 𝔠) →ₐ[ℂ] (MvPolynomial (α ⊕ β) ℂ ⧸ idealK 𝔧 𝔠) :=
  Ideal.quotientMapₐ _ (rename Sum.inr) (le_comap_idealK_inr 𝔧 𝔠)

/-- The `R`-algebra map `R ⊗_ℂ R_0 → S_0`, `r ⊗ v ↦ r v`. -/
def tensorBwd :
    (MvPolynomial α ℂ ⧸ 𝔧) ⊗[ℂ] (MvPolynomial β ℂ ⧸ 𝔠) →ₐ[MvPolynomial α ℂ ⧸ 𝔧]
      (MvPolynomial (α ⊕ β) ℂ ⧸ idealK 𝔧 𝔠) :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (fiberMap 𝔧 𝔠) (fun _ _ => Commute.all _ _)

theorem tensorBwd_tmul (r : MvPolynomial α ℂ ⧸ 𝔧) (v : MvPolynomial β ℂ ⧸ 𝔠) :
    tensorBwd 𝔧 𝔠 (r ⊗ₜ v) =
      algebraMap (MvPolynomial α ℂ ⧸ 𝔧) (MvPolynomial (α ⊕ β) ℂ ⧸ idealK 𝔧 𝔠) r *
        fiberMap 𝔧 𝔠 v :=
  Algebra.TensorProduct.lift_tmul _ _ _ r v

theorem tensorBwd_fwd (s : MvPolynomial (α ⊕ β) ℂ ⧸ idealK 𝔧 𝔠) :
    tensorBwd 𝔧 𝔠 (tensorFwd 𝔧 𝔠 s) = s := by
  have h : ((tensorBwd 𝔧 𝔠).restrictScalars ℂ).comp (tensorFwd 𝔧 𝔠) = AlgHom.id ℂ _ := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    rintro (i | j)
    · simp [tensorFwd_mk, tensorPoly, tensorBwd_tmul, algebraMap_RS_mk]
    · simp [tensorFwd_mk, tensorPoly, tensorBwd_tmul, fiberMap]
  exact AlgHom.congr_fun h s

theorem tensorFwd_bwd (x : (MvPolynomial α ℂ ⧸ 𝔧) ⊗[ℂ] (MvPolynomial β ℂ ⧸ 𝔠)) :
    tensorFwd 𝔧 𝔠 (tensorBwd 𝔧 𝔠 x) = x := by
  have h : (tensorFwd 𝔧 𝔠).comp ((tensorBwd 𝔧 𝔠).restrictScalars ℂ) = AlgHom.id ℂ _ := by
    apply Algebra.TensorProduct.ext
    · apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      simp [tensorBwd_tmul, algebraMap_RS_mk, tensorFwd_mk, tensorPoly]
    · apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro j
      simp [tensorBwd_tmul, fiberMap, tensorFwd_mk, tensorPoly]
  exact AlgHom.congr_fun h x

/-- The `R`-algebra isomorphism `S_0 = ℂ[α ⊕ β]/K ≅ R ⊗_ℂ R_0` with `R = ℂ[α]/𝔧` and
`R_0 = ℂ[β]/𝔠`. -/
def tensorEquiv :
    (MvPolynomial (α ⊕ β) ℂ ⧸ idealK 𝔧 𝔠) ≃ₐ[MvPolynomial α ℂ ⧸ 𝔧]
      (MvPolynomial α ℂ ⧸ 𝔧) ⊗[ℂ] (MvPolynomial β ℂ ⧸ 𝔠) :=
  (AlgEquiv.ofBijective (tensorBwd 𝔧 𝔠)
    ⟨Function.LeftInverse.injective (tensorFwd_bwd 𝔧 𝔠),
      Function.RightInverse.surjective (tensorBwd_fwd 𝔧 𝔠)⟩).symm

theorem tensorEquiv_apply (s : MvPolynomial (α ⊕ β) ℂ ⧸ idealK 𝔧 𝔠) :
    tensorEquiv 𝔧 𝔠 s = tensorFwd 𝔧 𝔠 s := by
  rw [tensorEquiv, AlgEquiv.symm_apply_eq]
  exact (tensorBwd_fwd 𝔧 𝔠 s).symm

theorem tensorEquiv_mk_inl (g : MvPolynomial α ℂ) :
    tensorEquiv 𝔧 𝔠 (Ideal.Quotient.mk _ (rename Sum.inl g)) = Ideal.Quotient.mk 𝔧 g ⊗ₜ 1 := by
  rw [tensorEquiv_apply, tensorFwd_mk, tensorPoly_inl]

theorem tensorEquiv_mk_inr (h : MvPolynomial β ℂ) :
    tensorEquiv 𝔧 𝔠 (Ideal.Quotient.mk _ (rename Sum.inr h)) = 1 ⊗ₜ Ideal.Quotient.mk 𝔠 h := by
  rw [tensorEquiv_apply, tensorFwd_mk, tensorPoly_inr]

/-- `S_0 = ℂ[α ⊕ β]/K` is flat over `R = ℂ[α]/𝔧`. -/
theorem flat_RS {α β : Type*} (𝔧 : Ideal (MvPolynomial α ℂ)) (𝔠 : Ideal (MvPolynomial β ℂ)) :
    Module.Flat (MvPolynomial α ℂ ⧸ 𝔧) (MvPolynomial (α ⊕ β) ℂ ⧸ idealK 𝔧 𝔠) :=
  Module.Flat.of_linearEquiv (tensorEquiv 𝔧 𝔠).toLinearEquiv

end

end WGA

end UnionCorr
