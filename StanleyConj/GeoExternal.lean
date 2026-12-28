import StanleyConj.GeoSplit
import StanleyConj.GeoDet
import StanleyConj.GeoMultidegreeProofs
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Additivity and positivity of multidegrees

This file states two theorems of Knutson and Miller on multidegrees of graded quotients of a
polynomial ring over `ℂ`, for the definitions of `GeoMultidegree.lean`: additivity of the
multidegree over the components of maximal dimension, and positivity of the multidegree of a
prime ideal. They are used in `GeoDegeneration.lean` and `UnionKPolyAlg.lean`. Both are proved, in
`GeoMultidegreeProofs.lean`, without admissions. They were cited theorems until 27 December 2026,
which is the origin of the file name.

**Sources.** A. Knutson, E. Miller, *Gröbner geometry of Schubert polynomials*, Ann. of Math. 161
(2005), 1245–1318, arXiv:math/0110058v3, called [KM05] below. The v3 PDF gives Theorem 1.7.1
on p. 17 (Theorem I.7.1 in the ar5iv rendering) and Theorem D on p. 18.

The finite support of the `K`-polynomial is proved in `GeoKPolyFinite.lean`
(`kPoly_support_finite`), by the multigraded Hilbert–Serre induction.

* `knutson_miller2005_thm_i_7_1_additivity_multidegree`: additivity [KM05, Theorem 1.7.1] in the
  weak form with natural-number multiplicities, proved in `GeoMultidegreeProofs.lean`
  (`MultidegreeProofs.additivity_multidegree`).
* `knutson_miller2005_thm_d_positivity_multidegree_prime`: positivity [KM05, Theorem D] for the
  class of a homogeneous prime ideal, proved in `GeoMultidegreeProofs.lean`
  (`MultidegreeProofs.codim_moment_and_positivity`).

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

/-- **Additivity of multidegrees** ([KM05, Theorem 1.7.1, Additivity], weak form).

**Lean statement.** For a positive grading `w` (`IsPositiveGrading`: some additive
`χ : (G →₀ ℤ) → ℤ` is positive on every weight) and a homogeneous ideal `I ≠ ⊤` of `ℂ[σ]`, there
are a finite set `s` of ideals and `m : Ideal → ℕ` such that every `P ∈ s` is a minimal prime of
`I`, homogeneous, with `krullDim P = krullDim I`, and `mdeg w I = Σ_{P ∈ s} m(P) • mdeg w P`.

**Proof.** `MultidegreeProofs.additivity_multidegree` (`GeoMultidegreeProofs.lean`), by Noetherian
induction on `I`. If `I` is not prime, there are `f, g ∉ I` with `f * g ∈ I` and `f` homogeneous.
The `K`-polynomial of `I` is the sum of those of `I + (f)` and `(I : f)`, the second shifted by the
degree of `f` (`kPoly_sup_colon_homog`). The multidegree is read from the moment of degree
`codim I` (`codim_moment_and_positivity`), which the shift does not change.

**Source.** A. Knutson, E. Miller, *Gröbner geometry of Schubert polynomials*, Ann. of Math. 161
(2005), no. 3, 1245–1318. [arXiv:math/0110058v3, Theorem 1.7.1, p. 17](https://arxiv.org/pdf/math/0110058v3#page=17),
with Definitions 1.2.2 and 1.2.3 on pp. 9–10. The [ar5iv rendering](https://ar5iv.labs.arxiv.org/html/math/0110058)
numbers these I.7.1, I.2.2 and I.2.3, respectively.

**Comparison with the source.** [KM05] treats finitely generated `ℤ^d`-graded modules over a field
and gives the coefficient of each component as its multiplicity. Here the module is `ℂ[σ]/I`, the
grading group is `G →₀ ℤ`, of which only finitely many weights occur, and the statement asserts only
that some natural numbers exist. `IsPositiveGrading w` implies the positivity of [KM05, §1.2], and
`mdeg` is their multidegree written through moments (`GeoMultidegree.lean`). The definitions and
the assertion were compared with the v3 PDF on 12 December 2026. -/
theorem knutson_miller2005_thm_i_7_1_additivity_multidegree (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) (hne : I ≠ ⊤) :
    ∃ (s : Finset (Ideal (MvPolynomial σ ℂ))) (m : Ideal (MvPolynomial σ ℂ) → ℕ),
      (∀ P ∈ s, P ∈ I.minimalPrimes ∧ IsHomogeneousIdeal w P ∧ krullDim P = krullDim I) ∧
      mdeg w I = ∑ P ∈ s, (m P : ℚ) • mdeg w P :=
  MultidegreeProofs.additivity_multidegree w hw I hI hne

/-- **Positivity of multidegrees** ([KM05, Theorem D]).

**Lean statement.** For a positive grading `w` and a homogeneous prime `P` of `ℂ[σ]`, there is
`c : Finset σ → ℕ` with `c T ≠ 0 → |T| + krullDim P = |σ|` and
`mdeg w P = Σ_{T ⊆ σ} c(T) • ∏_{m ∈ T} lin (w m)`.

**Proof.** `MultidegreeProofs.codim_moment_and_positivity` (`GeoMultidegreeProofs.lean`). The
initial ideal of `P` for a monomial order has the same Hilbert function as `P`, so it has the same
`K`-polynomial, multidegree and dimension. A monomial ideal `M` that is not generated by variables
is replaced by the larger monomial ideals `M + (X x)` and `(M : X x)` for a variable `X x ∉ M`. By
Noetherian induction this leads to ideals generated by variables, whose multidegree is the product
of the weights of those variables.

**Source.** A. Knutson, E. Miller, *Gröbner geometry of Schubert polynomials*, Ann. of Math. 161
(2005), no. 3, 1245–1318. [arXiv:math/0110058v3, Theorem D, p. 18](https://arxiv.org/pdf/math/0110058v3#page=18),
§1.7, "Positivity of multidegrees" (§I.7 in the [ar5iv rendering](https://ar5iv.labs.arxiv.org/html/math/0110058)).

**Comparison with the source.** Theorem D is for modules and takes the products over `r` weights,
where the module has dimension `d - r` and `d` is the rank of the grading group. Here the module is
`ℂ[σ]/P` for a prime `P`, and `r = |σ| - krullDim P` is the codimension of `P`, as in Theorem 1.7.1.
The statement allows the coefficients `c T` to be all zero. The proof gives a nonzero sum. The
dimension was compared with Theorem 1.7.1 in the v3 PDF on 12 December 2026. -/
theorem knutson_miller2005_thm_d_positivity_multidegree_prime (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (P : Ideal (MvPolynomial σ ℂ)) (hP : P.IsPrime) (hPh : IsHomogeneousIdeal w P) :
    ∃ c : Finset σ → ℕ,
      (∀ T, c T ≠ 0 → (T.card : WithBot ℕ∞) + krullDim P = Fintype.card σ) ∧
      mdeg w P = ∑ T ∈ (Finset.univ : Finset σ).powerset, (c T : ℚ) • ∏ m ∈ T, lin (w m) :=
  (MultidegreeProofs.codim_moment_and_positivity w hw P hPh hP.ne_top).2.2.2

/- The seven statements of textbook dimension theory cited here until 9 December 2026
(`krullDim_le_card`, `krullDim_eq_of_hilb_eq`, `krullDim_extSum`, `isPrime_extSum`,
`eq_of_le_of_krullDim_eq`, `le_krullDim_of_injective`, `krullDim_ker_le`) are proved, with the same
names and statements, in `GeoKrullProofs.lean`, `GeoKrullHilb.lean` and `GeoKrullPrime.lean`. -/

/- `krullDim_le_of_zeroLocus_subset` (the dimension of `ℂ[σ]/I` is at most `d` when the zero set
of `I` is covered by zero sets of dimension `≤ d`) is proved in `GeoZeroLocus.lean`: its proof uses
the instance `IsAlgClosed ℂ`, whose Mathlib file slows down the files after this one. -/

end Geo
