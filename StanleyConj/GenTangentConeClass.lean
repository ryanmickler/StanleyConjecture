import StanleyConj.WindowCor
import StanleyConj.GenTangentCone

/-!
# Hilbert functions and gradings along isomorphisms of cones

General lemmas, for every triple, used in the chain of tangent-cone isomorphisms (`lShapedChain`,
`ZetaClass.lean`) and in the window germ theorem. They are elementary, and no source is used.

* `kclass_of_hilb_eq`: two cones with the same Hilbert function have
  `∏_τ (1 - e^w) 𝒦(I) = ∏_σ (1 - e^w) 𝒦(J)`.
* `dropDeg`, `isEquivariant_refine`: an isomorphism that is linear and `𝕋`-equivariant is
  equivariant for `𝕋` and the total degree.
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

open Classical StairTC

noncomputable section

set_option linter.unusedSectionVars false

variable {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-! ## `K`-polynomials from Hilbert functions -/

/-- Two ideals with the same Hilbert function: `∏_τ (1 - e^w) 𝒦(I) = ∏_σ (1 - e^w) 𝒦(J)`. -/
theorem kclass_of_hilb_eq (wσ : σ → TBasis →₀ ℤ) (wτ : τ → TBasis →₀ ℤ)
    (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ)) (h : hilb wσ I = hilb wτ J) :
    altSumM ((Finset.univ : Finset τ).val.map wτ) (kPoly wσ I) =
      altSumM ((Finset.univ : Finset σ).val.map wσ) (kPoly wτ J) := by
  rw [kPoly_eq_altSum, kPoly_eq_altSum, altSum_eq_altSumM, altSum_eq_altSumM, ← altSumM_add,
    ← altSumM_add, add_comm, h]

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

end

end UnionCorr
