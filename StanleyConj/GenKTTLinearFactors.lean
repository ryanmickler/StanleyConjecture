import StanleyConj.GenKTTLinearForms
import StanleyConj.GenKTTQuadrics

/-!
# Bases of linear forms on the two factors

Consider a basis of the linear forms on a product of two schemes, made up of linear forms in the
variables of the first factor and linear forms in the variables of the second. This file proves
that each of the two families is a basis of the linear forms on its own factor. The proof sets the
variables of the other factor to zero, so both schemes must contain the origin. Their ideals may
contain linear equations. The result is used for the simultaneous coordinates of
`notes/geometric_ktt/gktt_weights.md`, §§1 and 6.
-/

namespace UnionCorr.KTT

open MvPolynomial StairTC

/-- Suppose a coordinate projection descends to the quotient and retains
every variable of the factor. If it takes a spanning family of linear
forms into the span of the proposed linear forms, these span the factor. -/
private theorem span_linearForms_of_projection {σ δ ι η : Type}
    {I : Ideal (MvPolynomial σ ℂ)} {K : Ideal (MvPolynomial δ ℂ)}
    {v : η → MvPolynomial δ ℂ ⧸ K}
    (h : Submodule.span ℂ (Set.range v) = linearForms K)
    (p : ι → MvPolynomial σ ℂ) (hp : ∀ i, (p i).IsHomogeneous 1)
    (a : σ → δ) (r : MvPolynomial δ ℂ →ₐ[ℂ] MvPolynomial σ ℂ)
    (hr : K ≤ I.comap r) (ha : ∀ i, r (X (a i)) = X i)
    (hv : ∀ j, Ideal.quotientMapₐ I r hr (v j) ∈
      Submodule.span ℂ (Set.range fun i => Ideal.Quotient.mk I (p i))) :
    Submodule.span ℂ (Set.range fun i => Ideal.Quotient.mk I (p i)) = linearForms I := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact mem_linearForms_iff.mpr ⟨p i, hp i, rfl⟩
  · let W := Submodule.span ℂ (Set.range fun i => Ideal.Quotient.mk I (p i))
    have hs : linearForms K ≤ W.comap (Ideal.quotientMapₐ I r hr).toLinearMap := by
      rw [← h, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hv j
    rw [linearForms, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : Ideal.Quotient.mk K (X (a i)) ∈ linearForms K :=
      Submodule.subset_span ⟨a i, rfl⟩
    have hm : Ideal.Quotient.mk I (r (X (a i))) ∈ W := hs hi
    rwa [ha] at hm

/-- Suppose no polynomial in `I` or in `J` has a constant term. Let the classes of linear forms
`p i` in the first variables and `q j` in the second variables together be a basis of the
linear forms of the quotient by the product ideal. Then the classes of the `p i` are a basis of
the linear forms of `ℂ[σ]/I`, and the classes of the `q j` are a basis of the linear forms of
`ℂ[τ]/J`. The ideals need not be homogeneous or reduced. -/
theorem linearFactors {σ τ ι κ : Type} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)}
    (hi : ∀ f ∈ I, constantCoeff f = 0) (hj : ∀ f ∈ J, constantCoeff f = 0)
    (p : ι → MvPolynomial σ ℂ) (q : κ → MvPolynomial τ ℂ)
    (hp : ∀ i, (p i).IsHomogeneous 1) (hq : ∀ j, (q j).IsHomogeneous 1)
    (h : Submodule.span ℂ (Set.range (Sum.elim
      (fun i => Ideal.Quotient.mk (prodIdeal I J) (rename Sum.inl (p i)))
      (fun j => Ideal.Quotient.mk (prodIdeal I J) (rename Sum.inr (q j))))) =
      linearForms (prodIdeal I J))
    (hl : LinearIndependent ℂ (Sum.elim
      (fun i => Ideal.Quotient.mk (prodIdeal I J) (rename Sum.inl (p i)))
      (fun j => Ideal.Quotient.mk (prodIdeal I J) (rename Sum.inr (q j))))) :
    (Submodule.span ℂ (Set.range fun i => Ideal.Quotient.mk I (p i)) = linearForms I ∧
      LinearIndependent ℂ (fun i => Ideal.Quotient.mk I (p i))) ∧
    (Submodule.span ℂ (Set.range fun j => Ideal.Quotient.mk J (q j)) = linearForms J ∧
      LinearIndependent ℂ (fun j => Ideal.Quotient.mk J (q j))) := by
  have hL : prodIdeal I J ≤ I.comap restrictInl := by
    rw [prodIdeal, sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    constructor
    · intro f hf
      rwa [Ideal.mem_comap, Ideal.mem_comap, restrictInl, aeval_rename,
        Sum.elim_comp_inl, aeval_X_left_apply]
    · intro f hf
      rw [Ideal.mem_comap, Ideal.mem_comap, restrictInl, aeval_rename,
        Sum.elim_comp_inr, aeval_zero, hj f hf, map_zero]
      exact I.zero_mem
  have hR : prodIdeal I J ≤ J.comap restrictInr := by
    rw [prodIdeal, sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    constructor
    · intro f hf
      rw [Ideal.mem_comap, Ideal.mem_comap, restrictInr, aeval_rename,
        Sum.elim_comp_inl, aeval_zero, hi f hf, map_zero]
      exact J.zero_mem
    · intro f hf
      rwa [Ideal.mem_comap, Ideal.mem_comap, restrictInr, aeval_rename,
        Sum.elim_comp_inr, aeval_X_left_apply]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · apply span_linearForms_of_projection h p hp Sum.inl restrictInl hL (by simp [restrictInl])
    rintro (i | j)
    · simp only [Sum.elim_inl, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk,
        restrictInl, aeval_rename, Sum.elim_comp_inl, aeval_X_left_apply]
      exact Submodule.subset_span ⟨i, rfl⟩
    · have hz := constantCoeff_eq_zero_of_isWeightedHomogeneous (hq j) (by decide)
      simp only [Sum.elim_inr, Ideal.quotient_map_mkₐ, restrictInl, aeval_rename,
        Sum.elim_comp_inr, aeval_zero, hz, map_zero]
      exact Submodule.zero_mem _
  · have hI : I ≤ (prodIdeal I J).comap (rename Sum.inl) :=
      Ideal.map_le_iff_le_comap.mp le_sup_left
    exact LinearIndependent.of_comp (Ideal.quotientMapₐ _ _ hI).toLinearMap
      (hl.comp Sum.inl Sum.inl_injective)
  · apply span_linearForms_of_projection h q hq Sum.inr restrictInr hR (by simp [restrictInr])
    rintro (i | j)
    · have hz := constantCoeff_eq_zero_of_isWeightedHomogeneous (hp i) (by decide)
      simp only [Sum.elim_inl, Ideal.quotient_map_mkₐ, restrictInr, aeval_rename,
        Sum.elim_comp_inl, aeval_zero, hz, map_zero]
      exact Submodule.zero_mem _
    · simp only [Sum.elim_inr, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk,
        restrictInr, aeval_rename, Sum.elim_comp_inr, aeval_X_left_apply]
      exact Submodule.subset_span ⟨j, rfl⟩
  · have hJ : J ≤ (prodIdeal I J).comap (rename Sum.inr) :=
      Ideal.map_le_iff_le_comap.mp le_sup_right
    exact LinearIndependent.of_comp (Ideal.quotientMapₐ _ _ hJ).toLinearMap
      (hl.comp Sum.inr Sum.inr_injective)

end UnionCorr.KTT
