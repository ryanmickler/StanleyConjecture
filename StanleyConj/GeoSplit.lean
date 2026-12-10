import StanleyConj.GeoMultidegree

/-!
# Splitting a representation into positive and negative coordinates

Definitions for the degeneration of a torus-stable cone to the product of its intersections with the
subspaces of positive and of negative weight. A function `pos : σ → Bool` splits the coordinates
into the positive ones (`PlusC pos`, spanning `𝕍⁺`) and the negative ones (`MinusC pos`, spanning
`𝕍⁻`).

* `idealPlus pos I` is the image of `I` under `z_m ↦ 0` for the negative `m`, an ideal in the
  coordinates of `𝕍⁺` whose zero set is `Z ∩ 𝕍⁺`, for `Z` the zero set of `I`. `idealMinus pos I`
  is the same for `𝕍⁻`.
* `extSum pos I₊ I₋` is the ideal of `Z₊ × Z₋ ⊆ 𝕍⁺ × 𝕍⁻ = 𝕍`.
* `IsChamber w pos χ`: the homomorphism `χ` is positive on the weights of the positive coordinates
  and negative on those of the negative coordinates (the `ξ` of `window_nonnegativity.tex`).

**Sources.** `geo_section_draft.tex` (version of 5 December 2026), Proposition
`geo:prop:degeneration`, and `window_nonnegativity.tex` (draft of 5 December 2026), Proposition 3.1
(`prop:degeneration`). Both are ours and unpublished.
-/

open MvPolynomial

namespace Geo

noncomputable section

variable {σ G : Type*} [Fintype σ] [DecidableEq σ]

/-- The positive coordinates. -/
abbrev PlusC (pos : σ → Bool) := {m : σ // pos m = true}

/-- The negative coordinates. -/
abbrev MinusC (pos : σ → Bool) := {m : σ // pos m = false}

/-- `z_m ↦ z_m` for positive `m`, `z_m ↦ 0` for negative `m`. -/
def restrictPlus (pos : σ → Bool) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial (PlusC pos) ℂ :=
  aeval fun m => if h : pos m = true then X ⟨m, h⟩ else 0

/-- `z_m ↦ z_m` for negative `m`, `z_m ↦ 0` for positive `m`. -/
def restrictMinus (pos : σ → Bool) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial (MinusC pos) ℂ :=
  aeval fun m => if h : pos m = false then X ⟨m, h⟩ else 0

/-- The inclusion `ℂ[𝕍⁺] → ℂ[𝕍]`. -/
def inclPlus (pos : σ → Bool) : MvPolynomial (PlusC pos) ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  rename Subtype.val

/-- The inclusion `ℂ[𝕍⁻] → ℂ[𝕍]`. -/
def inclMinus (pos : σ → Bool) : MvPolynomial (MinusC pos) ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  rename Subtype.val

/-- The image of `I` in `ℂ[𝕍⁺]` under `z_m ↦ 0` for the negative coordinates `m`. Its zero set is
`Z ∩ 𝕍⁺`, where `Z` is the zero set of `I`. -/
def idealPlus (pos : σ → Bool) (I : Ideal (MvPolynomial σ ℂ)) :
    Ideal (MvPolynomial (PlusC pos) ℂ) :=
  I.map (restrictPlus pos)

/-- The image of `I` in `ℂ[𝕍⁻]` under `z_m ↦ 0` for the positive coordinates `m`. Its zero set is
`Z ∩ 𝕍⁻`, where `Z` is the zero set of `I`. -/
def idealMinus (pos : σ → Bool) (I : Ideal (MvPolynomial σ ℂ)) :
    Ideal (MvPolynomial (MinusC pos) ℂ) :=
  I.map (restrictMinus pos)

/-- The ideal of `Z₊ × Z₋` in `ℂ[𝕍]`, for ideals `I₊` of `ℂ[𝕍⁺]` and `I₋` of `ℂ[𝕍⁻]`. -/
def extSum (pos : σ → Bool) (Ip : Ideal (MvPolynomial (PlusC pos) ℂ))
    (Im : Ideal (MvPolynomial (MinusC pos) ℂ)) : Ideal (MvPolynomial σ ℂ) :=
  Ip.map (inclPlus pos) ⊔ Im.map (inclMinus pos)

/-- `χ` is positive on the weights of the positive coordinates and negative on those of the
negative coordinates. -/
def IsChamber (w : σ → G →₀ ℤ) (pos : σ → Bool) (χ : (G →₀ ℤ) →+ ℤ) : Prop :=
  ∀ m, (pos m = true → 0 < χ (w m)) ∧ (pos m = false → χ (w m) < 0)

end

end Geo
