import StanleyConj.GeoKPolyFinite

/-!
# (C4): the class of a product

Proves that for `Z₊ ⊆ 𝕍⁺` and `Z₋ ⊆ 𝕍⁻`, `𝒞(Z₊ × Z₋) = 𝒞(Z₊) 𝒞(Z₋)` in `𝕍 = 𝕍⁺ ⊕ 𝕍⁻`
(`mdeg_extSum`). The convolution of Hilbert functions and of `K`-polynomials and the lowest
moments are in `GeoProduct.lean` (namespace `ProductAux`). The theorem uses the finite support of
the two `K`-polynomials, `kPoly_support_finite` (`GeoKPolyFinite.lean`), which is why it is in this
file and not in `GeoProduct.lean`.

**Sources.** `geo_section_draft.tex` (version of 5 December 2026), Proposition `geo:prop:class`
(C4), which is ours and unpublished.
-/

open MvPolynomial

namespace Geo

variable {σ G : Type*} [Fintype σ] [DecidableEq σ]

/-- (C4) For a positive grading `w`, a splitting `pos` of the coordinates, and ideals `I₊` of
`ℂ[𝕍⁺]`, `I₋` of `ℂ[𝕍⁻]` homogeneous for the restricted weights, the multidegree of
`extSum pos I₊ I₋` is the product of the multidegrees of `I₊` and `I₋`:
`𝒞(Z₊ × Z₋) = 𝒞(Z₊) 𝒞(Z₋)`. -/
theorem mdeg_extSum (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w) (pos : σ → Bool)
    (Ip : Ideal (MvPolynomial (PlusC pos) ℂ)) (Im : Ideal (MvPolynomial (MinusC pos) ℂ))
    (hIp : IsHomogeneousIdeal (fun m : PlusC pos => w m.1) Ip)
    (hIm : IsHomogeneousIdeal (fun m : MinusC pos => w m.1) Im) :
    mdeg w (extSum pos Ip Im) =
      mdeg (fun m : PlusC pos => w m.1) Ip * mdeg (fun m : MinusC pos => w m.1) Im := by
  obtain ⟨χ, hχ⟩ := hw
  have hwP : IsPositiveGrading (fun m : PlusC pos => w m.1) := ⟨χ, fun m => hχ m.1⟩
  have hwM : IsPositiveGrading (fun m : MinusC pos => w m.1) := ⟨χ, fun m => hχ m.1⟩
  have hK := ProductAux.kPoly_conv_of_hilb w pos (extSum pos Ip Im) Ip Im
    (fun δ => (ProductAux.hilb_extSum_conv w ⟨χ, hχ⟩ pos Ip Im hIp hIm δ).1)
    (fun δ => (ProductAux.hilb_extSum_conv w ⟨χ, hχ⟩ pos Ip Im hIp hIm δ).2)
  rw [ProductAux.mdeg_eq_mdegOf, ProductAux.mdeg_eq_mdegOf, ProductAux.mdeg_eq_mdegOf]
  exact ProductAux.mdegOf_conv _ _ _ (ProductAux.kMoment_conv w _ _ _ Ip Im hK
    (kPoly_support_finite _ hwP Ip hIp) (kPoly_support_finite _ hwM Im hIm))

end Geo
