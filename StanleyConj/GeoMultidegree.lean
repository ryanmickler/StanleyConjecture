import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Complex.Basic

/-!
# Hilbert functions, `K`-polynomials and multidegrees

Defines the Hilbert function, the `K`-polynomial and the multidegree of a quotient `ℂ[z]/I` of a
polynomial ring graded by a free abelian group. They are the objects of the equivariant classes
`[Z]` of torus-stable subvarieties used in all the `Geo*` files. The `K`-polynomial and the
multidegree are those of Knutson–Miller, and the multidegree is defined here by moments.

A *representation* is a finite set `σ` of coordinates `z_m` with weights `w m` in a free abelian
group `G →₀ ℤ`. The polynomial ring `ℂ[z]` is graded by `deg z_m = w m`. For an ideal `I` and a
degree `γ`:

* `hilb w I γ` is the dimension of the degree-`γ` piece of `ℂ[z]/I`;
* `kPoly w I` is the `K`-polynomial `𝒦`: the coefficient of `e^γ` in
  `H(ℂ[z]/I) · ∏_m (1 - e^{w m})`, where `H` is the Hilbert series;
* `mdeg w I` is the multidegree `𝒞`, an element of `Sym(G →₀ ℤ) ⊗ ℚ = ℚ[G]`.

Knutson–Miller [KM05, Def. 1.2.3] define the multidegree as the terms of lowest degree of
`𝒦(1 - t)`. Expanding `x^a = exp(∑ a_i log(1 - t_i))` shows that these are the terms of lowest
degree of `∑_γ 𝒦_γ exp(-γ)`, that is `(-1)^c / c! · ∑_γ 𝒦_γ γ^c` for the least `c` for which this
sum is nonzero. This is the definition used here (`mdeg`).

All definitions are total and use no `sorry`. The `K`-polynomial is defined as a function on all
degrees; that it has finite support for a homogeneous ideal and a positive grading is
`kPoly_support_finite` (`GeoKPolyFinite.lean`). Sums over degrees are `finsum`s.

**Sources.**
* [KM05] A. Knutson and E. Miller, *Gröbner geometry of Schubert polynomials*, Ann. of Math. 161
  (2005), arXiv:math/0110058v3: Definition 1.2.2 (`K`-polynomial), Definition 1.2.3 (multidegree),
  and §1.2 (positive gradings).
* `geo_section_draft.tex` (version of 5 December 2026), subsection "Classes of torus-stable
  subvarieties" of the draft section "Stanley non-negativity via geometry" for
  `wall_factorization_2.tex`, which gives the notation of this file. It is ours and unpublished.
-/

open MvPolynomial

namespace Geo

noncomputable section

variable {σ G : Type*} [Fintype σ] [DecidableEq σ]

/-- The grading by `w` is *positive* [KM05, §1.2]: some homomorphism `χ₊ : G →₀ ℤ → ℤ` is
positive on every weight. Then every graded piece of `ℂ[z]` is finite-dimensional. -/
def IsPositiveGrading (w : σ → G →₀ ℤ) : Prop :=
  ∃ χ : (G →₀ ℤ) →+ ℤ, ∀ m, 0 < χ (w m)

/-- The degree-`γ` piece of `ℂ[z]` for the grading `deg z_m = w m`. -/
abbrev gradedPiece (w : σ → G →₀ ℤ) (γ : G →₀ ℤ) : Submodule ℂ (MvPolynomial σ ℂ) :=
  weightedHomogeneousSubmodule ℂ w γ

/-- An ideal is *homogeneous* for `w` when it contains each homogeneous component of each of
its elements. Equivalently, the torus with character group `G →₀ ℤ` preserves the ideal.
Stability of the complex zero set alone characterizes homogeneity of the radical. -/
def IsHomogeneousIdeal (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) : Prop :=
  ∀ f ∈ I, ∀ γ, weightedHomogeneousComponent w γ f ∈ I

/-- The Hilbert function: the dimension of the degree-`γ` piece of `ℂ[z]/I`, that is of the
degree-`γ` piece of `ℂ[z]` modulo its intersection with `I`. -/
def hilb (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) (γ : G →₀ ℤ) : ℕ :=
  Module.finrank ℂ
    (gradedPiece w γ ⧸ (I.restrictScalars ℂ).comap (gradedPiece w γ).subtype)

/-- The `K`-polynomial `𝒦(ℂ[z]/I)` [KM05, Def. 1.2.2], as the function `γ ↦` coefficient of
`e^γ`: the Hilbert series times `∏_m (1 - e^{w m})`, that is
`∑_{T ⊆ σ} (-1)^{|T|} hilb(γ - ∑_{m ∈ T} w m)`. -/
def kPoly (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) (γ : G →₀ ℤ) : ℤ :=
  ∑ T ∈ (Finset.univ : Finset σ).powerset,
    (-1) ^ T.card * (hilb w I (γ - ∑ m ∈ T, w m) : ℤ)

/-- The linear form of `γ` in the symmetric algebra `Sym(G →₀ ℤ) ⊗ ℚ = ℚ[G]`. -/
def lin (γ : G →₀ ℤ) : MvPolynomial G ℚ :=
  γ.sum fun b k => C (k : ℚ) * X b

/-- The `k`-th moment `∑_γ 𝒦_γ γ^k` of the `K`-polynomial. -/
def kMoment (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) (k : ℕ) : MvPolynomial G ℚ :=
  ∑ᶠ γ, (kPoly w I γ : ℚ) • lin γ ^ k

open Classical in
/-- The multidegree `𝒞(ℂ[z]/I)` [KM05, Def. 1.2.3]: `(-1)^c / c! · ∑_γ 𝒦_γ γ^c` for the least
`c` with a nonzero moment, the terms of lowest degree of `∑_γ 𝒦_γ e^{-γ}`. It is `0` when every
moment vanishes. -/
def mdeg (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) : MvPolynomial G ℚ :=
  if h : ∃ k, kMoment w I k ≠ 0 then
    ((-1 : ℚ) ^ Nat.find h / (Nat.find h).factorial) • kMoment w I (Nat.find h)
  else 0

/-- The Krull dimension of `ℂ[z]/I`, the dimension of the subscheme with ideal `I`. -/
def krullDim (I : Ideal (MvPolynomial σ ℂ)) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial σ ℂ ⧸ I)

end

end Geo
