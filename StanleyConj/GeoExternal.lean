import StanleyConj.GeoSplit
import StanleyConj.GeoDet
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# External results on `K`-polynomials and multidegrees

This file states two theorems of Knutson and Miller on multidegrees of graded quotients of a
polynomial ring over `ℂ`, for the definitions of `GeoMultidegree.lean`: additivity of the
multidegree over the components of maximal dimension, and positivity of the multidegree of a
prime ideal. They are used in `GeoDegeneration.lean` and `UnionKPolyAlg.lean`. Hard external
results may stay `sorry` in this library. Every result of our own papers must be proved from them.

**Sources.** A. Knutson, E. Miller, *Gröbner geometry of Schubert polynomials*, Ann. of Math. 161
(2005), 1245–1318, arXiv:math/0110058v3, called [KM05] below. The v3 PDF gives Theorem 1.7.1
on p. 17 (Theorem I.7.1 in the ar5iv rendering) and Theorem D on p. 18.

The finite support of the `K`-polynomial is proved in `GeoKPolyFinite.lean`
(`kPoly_support_finite`), by the multigraded Hilbert–Serre induction.

* `knutson_miller2005_thm_i_7_1_additivity_multidegree` gives additivity [KM05, Theorem 1.7.1]. In the
  weak form used here, the multiplicities of the components are some natural numbers.
* `knutson_miller2005_thm_d_positivity_multidegree_prime`: positivity [KM05, Theorem D] for the
  class of a homogeneous prime ideal.

The seven statements of textbook dimension theory over `ℂ` used with these results
(`krullDim_le_card`, `krullDim_eq_of_hilb_eq`, `krullDim_extSum`, `isPrime_extSum`,
`eq_of_le_of_krullDim_eq`, `le_krullDim_of_injective`, `krullDim_ker_le`) are proved from Mathlib
in `GeoKrullProofs.lean`, `GeoKrullHilb.lean` and `GeoKrullPrime.lean`. The bound
`krullDim_le_of_zeroLocus_subset` (the dimension of a finite union of closed sets is the largest of
their dimensions) is proved in `GeoZeroLocus.lean`. The irreducibility of the determinant of the
generic `n × n` matrix (`irreducible_det`) is proved in `GeoDet.lean`.
-/

open MvPolynomial

namespace Geo

variable {σ G : Type*} [Fintype σ] [DecidableEq σ]

/-- **External: additivity of multidegrees** ([KM05, Theorem 1.7.1, Additivity], weak form).

**Lean statement.** For a positive grading `w` (`IsPositiveGrading`: some additive
`χ : (G →₀ ℤ) → ℤ` is positive on every weight) and a homogeneous ideal `I ≠ ⊤` of `ℂ[σ]`, there
are a finite set `s` of ideals and `m : Ideal → ℕ` such that every `P ∈ s` is a minimal prime of
`I`, homogeneous, with `krullDim P = krullDim I`, and `mdeg w I = Σ_{P ∈ s} m(P) • mdeg w P`.

**Status.** Published. Not a result of ours. Left as `sorry`, by the policy of this library
(hard external results may stay `sorry`).

**Source.** A. Knutson, E. Miller, *Gröbner geometry of Schubert polynomials*, Ann. of Math. 161
(2005), no. 3, 1245–1318. [arXiv:math/0110058v3, Theorem 1.7.1, p. 17](https://arxiv.org/pdf/math/0110058v3#page=17),
with Definitions 1.2.2 and 1.2.3 on pp. 9–10. The [ar5iv rendering](https://ar5iv.labs.arxiv.org/html/math/0110058)
numbers these I.7.1, I.2.2 and I.2.3, respectively.
* Setting (§I.2): a polynomial ring `𝕜[z]` in `m` variables `z_1, …, z_m` over a field `𝕜`, graded
  by `ℤ^d`; `a_i` is "the ordinary weight of z_i". Positive: "the ordinary weights … lie in a
  single open half-space in ℤ^d"; then the Hilbert series is `𝒦(Γ;t)/∏_{i=1}^m (1 − t^{a_i})`.
  Definition I.2.3: the multidegree is "the sum 𝒞(Γ;t) of the lowest degree terms in 𝒦(Γ;1−t)".
* Theorem I.7.1 characterizes `Γ ↦ 𝒞(Γ;t)` on finitely generated `ℤ^d`-graded modules. Additivity:
  the "irreducible components X_1, …, X_r of maximal dimension in the support of a module Γ"
  satisfy `𝒞(Γ;t) = Σ_{ℓ=1}^r mult_{X_ℓ}(Γ) · 𝒞(X_ℓ;t)`. The components are described as
  "(automatically ℤ^d-graded)"; `mult_X(Γ)` is the length of the largest finite-length submodule
  of the localization of `Γ` at the prime of `X`.

**Translation.**
* `𝕜 = ℂ`; the grading group is `G →₀ ℤ` instead of `ℤ^d`. Only the finitely many weights `w m`
  occur, and they lie in `ℤ^{G₀}` for a finite `G₀ ⊆ G`, so this is a `ℤ^{G₀}`-grading.
* `IsPositiveGrading w` implies KM05's positivity: the weights lie in the open half-space
  `χ > 0`.
* `Γ = ℂ[σ]/I`, nonzero since `I ≠ ⊤`. Its support is `V(I)`; the irreducible components of
  maximal dimension are `V(P)` for the minimal primes `P` of `I` with
  `dim ℂ[σ]/P = dim ℂ[σ]/I` (`krullDim P = krullDim I`, Krull dimensions as `ringKrullDim`, the
  supremum of lengths of prime chains). There are finitely many minimal primes (`ℂ[σ]` is
  Noetherian), so `s` is finite. "Automatically graded" gives `IsHomogeneousIdeal w P`.
* `𝒞(X_ℓ;t)` is the multidegree of `ℂ[σ]/P_ℓ`, the coordinate ring of the reduced component;
  `m(P_ℓ) = mult_{X_ℓ}(Γ) ∈ ℕ`.
* `mdeg w I` equals KM05's `𝒞(ℂ[σ]/I; t)` under `ℤ[t] = Sym(ℤ^{G₀}) ⊆ ℚ[G]`: `kPoly` is the
  numerator of the Hilbert series as in §I.2 (finite support: `kPoly_support_finite`), and
  `mdeg` is the lowest-degree part of `𝒦(1 − t)` written through moments (`GeoMultidegree.lean`,
  module docstring).
* Differences: the Lean form asserts only the existence of some coefficients in `ℕ` (KM05 gives
  them as the multiplicities, which are positive) and is stated over `ℂ` for quotients by ideals,
  not for all modules. It follows from the printed theorem.

**Check.** Checked on 9 December 2026 against the ar5iv page above (Theorem I.7.1, §I.2,
Definitions I.2.2, I.2.3), fetched as text. The quotations are those of the text extraction, not
of a PDF. An earlier check against the compiled TeX source of v3 on 5 December 2026 is in
`stanley/hidden_structure_2/window_nonnegativity_citation_check.md` ("Second run"). On
12 December 2026 the definitions and the additivity assertion were checked in the v3 PDF. -/
theorem knutson_miller2005_thm_i_7_1_additivity_multidegree (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) (hne : I ≠ ⊤) :
    ∃ (s : Finset (Ideal (MvPolynomial σ ℂ))) (m : Ideal (MvPolynomial σ ℂ) → ℕ),
      (∀ P ∈ s, P ∈ I.minimalPrimes ∧ IsHomogeneousIdeal w P ∧ krullDim P = krullDim I) ∧
      mdeg w I = ∑ P ∈ s, (m P : ℚ) • mdeg w P := by
  sorry

/-- **External: positivity of multidegrees** ([KM05, Theorem D]).

**Lean statement.** For a positive grading `w` and a homogeneous prime `P` of `ℂ[σ]`, there is
`c : Finset σ → ℕ` with `c T ≠ 0 → |T| + krullDim P = |σ|` and
`mdeg w P = Σ_{T ⊆ σ} c(T) • ∏_{m ∈ T} lin (w m)`.

**Status.** Published. Not a result of ours. Left as `sorry`, by the policy of this library
(hard external results may stay `sorry`).

**Source.** A. Knutson, E. Miller, *Gröbner geometry of Schubert polynomials*, Ann. of Math. 161
(2005), no. 3, 1245–1318. [arXiv:math/0110058v3, Theorem D, p. 18](https://arxiv.org/pdf/math/0110058v3#page=18),
§1.7, "Positivity of multidegrees" (§I.7 in the [ar5iv rendering](https://ar5iv.labs.arxiv.org/html/math/0110058)).
As printed, it opens "The multidegree of any
module of dimension d−r over a positively" `ℤ^d`-graded ring `𝕜[z]` and says the multidegree "is a
positive sum of terms" `a_{i_1} ⋯ a_{i_r} ∈ Sym^r_ℤ(ℤ^d)` with `i_1 < ⋯ < i_r`. Here
`𝕜[z] = 𝕜[z_1, …, z_m]` and `a_i` is the ordinary weight of `z_i` (§I.2).

**Translation.**
* Theorem D prints dimension `d − r`, where `d` is the grading rank. Lean takes
  `r = m − krullDim P` for the quotient `Γ = ℂ[σ]/P` in `m = |σ|` variables. This agrees
  with Theorem 1.7.1, which assigns a product of `r` weights to a coordinate subspace
  cut out by `r` variables.
* To apply Theorem D literally, take the subgroup generated by the `m` weights. It is
  free of rank at most `m`. Choose a basis and pad its coordinates by zeros to grade by
  `ℤ^m`. Equalities of degrees are unchanged, and the positive functional restricts to
  this subgroup and extends by zero on the extra coordinates. Now `d = m`.
* Map the first basis vectors back to the chosen subgroup basis in `G →₀ ℤ` and the extra
  vectors to zero. The graded dimensions and `kPoly` coefficients are merely reindexed. The induced
  map of rational symmetric algebras is injective on the subalgebra generated by the first
  basis vectors, since their images are linearly independent over `ℚ`. It therefore sends
  each moment to its original value and preserves the first nonzero degree. This transports
  both the multidegree and the weight products. For `m = 0` the quotient is `ℂ` and the
  empty product gives multidegree `1`.
* A product `a_{i_1} ⋯ a_{i_r}` with `i_1 < ⋯ < i_r` is `∏_{m ∈ T} lin (w m)` for the set
  `T = {i_1, …, i_r}`, `|T| = r`; `lin` is the linear form of a weight in `ℚ[G] ⊇ Sym(ℤ^{G₀})`.
* "Positive sum": a sum of such terms with positive integer coefficients. The Lean form allows
  `c = 0` (it is weaker) and records `c T ≠ 0 → |T| + krullDim P = |σ|`.
* Grading group `G →₀ ℤ` instead of `ℤ^d`, `IsPositiveGrading` implies KM05's positivity, and
  `mdeg` equals KM05's `𝒞` (`GeoMultidegree.lean`), as in `knutson_miller2005_thm_i_7_1_additivity_multidegree`.
* The Lean statement uses only a prime quotient over `ℂ` and permits zero coefficients.

**Check.** Checked on 9 December 2026 against the ar5iv page above, fetched as text. The
quotations are those of the text extraction, not of a PDF. The earlier check (5 December 2026,
compiled TeX of v3) is in
`stanley/hidden_structure_2/window_nonnegativity_citation_check.md`. On 12 December 2026
the dimension in Theorem D was compared with the normalization in Theorem 1.7.1 in the
v3 PDF. The change of grading above is our justification of the specialization. -/
theorem knutson_miller2005_thm_d_positivity_multidegree_prime (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (P : Ideal (MvPolynomial σ ℂ)) (hP : P.IsPrime) (hPh : IsHomogeneousIdeal w P) :
    ∃ c : Finset σ → ℕ,
      (∀ T, c T ≠ 0 → (T.card : WithBot ℕ∞) + krullDim P = Fintype.card σ) ∧
      mdeg w P = ∑ T ∈ (Finset.univ : Finset σ).powerset, (c T : ℚ) • ∏ m ∈ T, lin (w m) := by
  sorry

/- The seven statements of textbook dimension theory cited here until 9 December 2026
(`krullDim_le_card`, `krullDim_eq_of_hilb_eq`, `krullDim_extSum`, `isPrime_extSum`,
`eq_of_le_of_krullDim_eq`, `le_krullDim_of_injective`, `krullDim_ker_le`) are proved, with the same
names and statements, in `GeoKrullProofs.lean`, `GeoKrullHilb.lean` and `GeoKrullPrime.lean`. -/

/- `krullDim_le_of_zeroLocus_subset` (the dimension of `ℂ[σ]/I` is at most `d` when the zero set
of `I` is covered by zero sets of dimension `≤ d`) is proved in `GeoZeroLocus.lean`: its proof uses
the instance `IsAlgClosed ℂ`, whose Mathlib file slows down the files after this one. -/

end Geo
