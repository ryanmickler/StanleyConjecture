import StanleyConj.WindowCor
import StanleyConj.GenTangentCone

/-!
# Classes of tangent cones from equivariant isomorphisms

This file proves that the class of a cone is determined by its Hilbert function and compares the
classes along a chain of equivariant isomorphisms. The lemmas are general, for every triple, and
elementary, and no source is used. They are used in the proof of `classStrip_of`
(`ZetaClass.lean`).

* `PW w`: the product of the weights of the coordinates, refined by the total degree.
* `class_of_hilb_eq`: two cones with the same Hilbert function in the grading by `𝕋` and the total
  degree have `∏_τ w · [I] = ∏_σ w · [J]`.
* `dropDeg`, `isEquivariant_refine`: an isomorphism that is linear and `𝕋`-equivariant is
  equivariant for `𝕋` and the total degree.
* `class_step`, `class_step_lin`: one step of a chain of isomorphisms of cones with tangent cones
  times affine spaces.
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

open Classical StairTC

noncomputable section

set_option linter.unusedSectionVars false

variable {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-! ## Products of refined weights -/

/-- The product of the weights of the coordinates, refined by the total degree. -/
def PW (w : σ → TBasis →₀ ℤ) : MvPolynomial TBasis ℚ := ∏ v, lin (refineW TBasis.deg w v)

/-- `PW w` is the product of the linear forms of the multiset of the refined weights of the
coordinates. -/
theorem PW_eq (w : σ → TBasis →₀ ℤ) :
    PW w = (((Finset.univ : Finset σ).val.map (refineW TBasis.deg w)).map lin).prod := by
  rw [PW, Finset.prod, Multiset.map_map]
  rfl

/-- If no weight `w v` has a total-degree part, then `PW w ≠ 0`. -/
theorem PW_ne_zero (w : σ → TBasis →₀ ℤ) (h : ∀ v, w v TBasis.deg = 0) : PW w ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ =>
    Identification.lin_ne_zero (Window.refineW_ne_zero w h v)

/-- For weights on a disjoint union `σ ⊕ τ`, `PW` is the product of `PW` on `σ` and on `τ`. -/
theorem PW_sum (wa : σ → TBasis →₀ ℤ) (wb : τ → TBasis →₀ ℤ) :
    PW (Sum.elim wa wb) = PW wa * PW wb := by
  rw [PW, Fintype.prod_sum_type]
  rfl

/-! ## Classes from Hilbert functions -/

/-- Two cones with the same Hilbert function, in the grading by `𝕋` and the total degree:
`∏_τ w · [I] = ∏_σ w · [J]`. -/
theorem class_of_hilb_eq (wσ : σ → TBasis →₀ ℤ) (wτ : τ → TBasis →₀ ℤ)
    (hσ : ∀ v, wσ v TBasis.deg = 0) (hτ : ∀ u, wτ u TBasis.deg = 0)
    (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ))
    (hI : IsHomogeneousIdeal (refineW TBasis.deg wσ) I)
    (hJ : IsHomogeneousIdeal (refineW TBasis.deg wτ) J)
    (h : hilb (refineW TBasis.deg wσ) I = hilb (refineW TBasis.deg wτ) J) :
    PW wτ * mdeg (refineW TBasis.deg wσ) I = PW wσ * mdeg (refineW TBasis.deg wτ) J := by
  have hA : altSumM ((Finset.univ : Finset τ).val.map (refineW TBasis.deg wτ))
        (kPoly (refineW TBasis.deg wσ) I) =
      altSumM ((Finset.univ : Finset σ).val.map (refineW TBasis.deg wσ))
        (kPoly (refineW TBasis.deg wτ) J) := by
    rw [kPoly_eq_altSum, kPoly_eq_altSum, altSum_eq_altSumM, altSum_eq_altSumM, ← altSumM_add,
      ← altSumM_add, add_comm, h]
  have e1 := congrArg mdegF hA
  rw [mdegF_altSumM _ (Window.multiset_refine_ne_zero _ hτ) _
      (kPoly_support_finite _ (isPositive_of_deg _ (refineW_deg _ hσ)) _ hI),
    mdegF_altSumM _ (Window.multiset_refine_ne_zero _ hσ) _
      (kPoly_support_finite _ (isPositive_of_deg _ (refineW_deg _ hτ)) _ hJ)] at e1
  rw [PW_eq, PW_eq]
  exact e1

/-! ## Linear and `𝕋`-equivariant gives equivariant for `𝕋` and the total degree -/

/-- Forgetting the total degree. -/
def dropDeg : (TBasis →₀ ℤ) →+ (TBasis →₀ ℤ) := Finsupp.eraseAddHom TBasis.deg

theorem dropDeg_refineW (w : τ → TBasis →₀ ℤ) (h0 : ∀ u, w u TBasis.deg = 0) :
    (fun m => dropDeg (refineW TBasis.deg w m)) = w := by
  funext m
  ext b
  by_cases hb : b = TBasis.deg
  · subst hb
    simp [dropDeg, Finsupp.eraseAddHom, h0 m]
  · simp [dropDeg, Finsupp.eraseAddHom, refineW, Finsupp.erase_ne hb, Finsupp.single_apply,
      Ne.symm hb]

/-- If no weight `w u` has a total-degree part and `J` is homogeneous for `w` refined by the total
degree, then `J` is homogeneous for `w`. -/
theorem isHomogeneousIdeal_of_refine (w : τ → TBasis →₀ ℤ) (h0 : ∀ u, w u TBasis.deg = 0)
    (J : Ideal (MvPolynomial τ ℂ)) (hJ : IsHomogeneousIdeal (refineW TBasis.deg w) J) :
    IsHomogeneousIdeal w J := by
  have h := isHomogeneousIdeal_comp (refineW TBasis.deg w) dropDeg J hJ
  rwa [dropDeg_refineW w h0] at h

/-- An isomorphism that maps each coordinate to the class of a linear form and to the class of a
polynomial of the same `𝕋`-weight maps it to the class of a linear form of that weight, when the
target ideal is `𝕋`-homogeneous. -/
theorem isEquivariant_refine (wσ : σ → TBasis →₀ ℤ) (wτ : τ → TBasis →₀ ℤ)
    {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)} (hJ : IsHomogeneousIdeal wτ J)
    (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)) (hl : IsLinearIso e)
    (he : IsEquivariant wσ wτ e) :
    IsEquivariant (refineW TBasis.deg wσ) (refineW TBasis.deg wτ) e := by
  intro v
  obtain ⟨g1, hg1, h1⟩ := hl v
  obtain ⟨g2, hg2, h2⟩ := he v
  refine ⟨weightedHomogeneousComponent wτ (wσ v) g1, ?_, ?_⟩
  · intro d hd
    rw [coeff_weightedHomogeneousComponent] at hd
    split_ifs at hd with hw
    · have hdeg : d.degree = 1 := by
        have h := hg1 hd
        rwa [show (1 : τ → ℕ) = fun _ => 1 from rfl, weight_one_eq_degree] at h
      rw [weight_refineW, hw, hdeg, refineW]
      simp
    · exact absurd rfl hd
  · have h12 : g1 - g2 ∈ J := Ideal.Quotient.eq.mp (h1.symm.trans h2)
    have hc := hJ _ h12 (wσ v)
    rw [map_sub, hg2.weightedHomogeneousComponent_same] at hc
    rw [h1, Ideal.Quotient.eq]
    have := J.sub_mem h12 hc
    convert this using 1
    ring

/-! ## One step of the chain -/

/-- An isomorphism of the coordinate ring of a cone `I` with that of `TC(K) × ℂ^δ`, equivariant
for `𝕋` and the total degree: `I` is homogeneous, and `∏_γ w ∏_δ w · [I] = ∏_σ w · [TC(K)]`. -/
theorem class_step {γ δ : Type*} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (wσ : σ → TBasis →₀ ℤ) (wc : γ → TBasis →₀ ℤ) (wd : δ → TBasis →₀ ℤ)
    (hσ : ∀ v, wσ v TBasis.deg = 0) (hc : ∀ v, wc v TBasis.deg = 0)
    (hd : ∀ v, wd v TBasis.deg = 0)
    (I : Ideal (MvPolynomial σ ℂ)) (K : Ideal (MvPolynomial γ ℂ))
    (hK : IsHomogeneousIdeal (refineW TBasis.deg wc) (tangentConeIdeal K))
    (J : Ideal (MvPolynomial (γ ⊕ δ) ℂ)) (hJK : J = tangentConeIdeal (K.map (rename Sum.inl)))
    (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial (γ ⊕ δ) ℂ ⧸ J))
    (he : IsEquivariant (refineW TBasis.deg wσ) (refineW TBasis.deg (Sum.elim wc wd)) e) :
    IsHomogeneousIdeal (refineW TBasis.deg wσ) I ∧
      PW wc * PW wd * mdeg (refineW TBasis.deg wσ) I =
        PW wσ * mdeg (refineW TBasis.deg wc) (tangentConeIdeal K) := by
  subst hJK
  have hcd : ∀ v, Sum.elim wc wd v TBasis.deg = 0 := by
    rintro (v | v)
    exacts [hc v, hd v]
  have hsum : refineW TBasis.deg (Sum.elim wc wd) =
      Sum.elim (refineW TBasis.deg wc) (refineW TBasis.deg wd) := by
    funext v; rcases v with v | v <;> rfl
  have hJ : IsHomogeneousIdeal (refineW TBasis.deg (Sum.elim wc wd))
      (tangentConeIdeal (K.map (rename Sum.inl))) := by
    rw [tangentConeIdeal_map_rename_inl, hsum]
    exact isHomogeneousIdeal_map_rename_inl _ _ _ hK
  have hI := (exists_maps_of_equiv _ _ (Window.refineW_ne_zero _ hσ)
    (Window.refineW_ne_zero _ hcd) _ _ hJ e he).1
  have hH := Window.hilb_eq_of_isEquivariant _ _ (Window.refineW_ne_zero _ hσ)
    (Window.refineW_ne_zero _ hcd) _ _ hJ e he
  have hcl := class_of_hilb_eq wσ (Sum.elim wc wd) hσ hcd _ _ hI hJ hH
  have hm : mdeg (refineW TBasis.deg (Sum.elim wc wd))
      (tangentConeIdeal (K.map (rename Sum.inl))) =
      mdeg (refineW TBasis.deg wc) (tangentConeIdeal K) := by
    rw [tangentConeIdeal_map_rename_inl, hsum, mdeg_eq_mdegF,
      kPoly_map_rename_inl _ _ (isPositive_of_deg _ (by
        rintro (v | v)
        · exact refineW_deg _ hc v
        · exact refineW_deg _ hd v)) _ hK]
    rfl
  rw [PW_sum, hm] at hcl
  exact ⟨hI, hcl⟩

/-- `class_step` for an isomorphism that is linear and `𝕋`-equivariant. -/
theorem class_step_lin {γ δ : Type*} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (wσ : σ → TBasis →₀ ℤ) (wc : γ → TBasis →₀ ℤ) (wd : δ → TBasis →₀ ℤ)
    (hσ : ∀ v, wσ v TBasis.deg = 0) (hc : ∀ v, wc v TBasis.deg = 0)
    (hd : ∀ v, wd v TBasis.deg = 0)
    (I : Ideal (MvPolynomial σ ℂ)) (K : Ideal (MvPolynomial γ ℂ))
    (hK : IsHomogeneousIdeal (refineW TBasis.deg wc) (tangentConeIdeal K))
    (J : Ideal (MvPolynomial (γ ⊕ δ) ℂ)) (hJK : J = tangentConeIdeal (K.map (rename Sum.inl)))
    (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial (γ ⊕ δ) ℂ ⧸ J)) (hl : IsLinearIso e)
    (he : IsEquivariant wσ (Sum.elim wc wd) e) :
    IsHomogeneousIdeal (refineW TBasis.deg wσ) I ∧
      PW wc * PW wd * mdeg (refineW TBasis.deg wσ) I =
        PW wσ * mdeg (refineW TBasis.deg wc) (tangentConeIdeal K) := by
  have hcd : ∀ v, Sum.elim wc wd v TBasis.deg = 0 := by
    rintro (v | v)
    exacts [hc v, hd v]
  have hsum : refineW TBasis.deg (Sum.elim wc wd) =
      Sum.elim (refineW TBasis.deg wc) (refineW TBasis.deg wd) := by
    funext v; rcases v with v | v <;> rfl
  have hJ : IsHomogeneousIdeal (Sum.elim wc wd) J := by
    apply isHomogeneousIdeal_of_refine _ hcd
    rw [hJK, tangentConeIdeal_map_rename_inl, hsum]
    exact isHomogeneousIdeal_map_rename_inl _ _ _ hK
  exact class_step wσ wc wd hσ hc hd I K hK J hJK e (isEquivariant_refine _ _ hJ e hl he)

end

end UnionCorr
