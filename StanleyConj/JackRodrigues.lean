import StanleyConj.KnopIntegrality
import StanleyConj.Jack
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Monomial integrality assuming the Rodrigues formula

L. Lapointe and L. Vinet, *A Rodrigues formula for the Jack polynomials and the
Macdonald-Stanley conjecture*, [arXiv:q-alg/9509002v1](https://arxiv.org/abs/q-alg/9509002v1),
equations (9)–(14) and Theorems 1–2, PDF pp. 4–6. The authors outline the proof of the
Rodrigues identity and defer the argument for (17). Here equation (14) is an explicit
hypothesis. We construct the creation operators over `ℤ[α]` and show that evaluation at the
Jack parameter commutes with their ordered product. `JackIntegrality` proves Theorem 2
independently by taking the Jack limit.
-/

noncomputable section
open scoped Classical
open MvPolynomial

namespace SymFun.LapointeVinet

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

/-- The divided difference `(p - sᵢⱼ p)/(xᵢ - xⱼ)` in equation (9), for distinct
indices. The existing swap-divisibility lemma gives a polynomial over the original ring. -/
private def difference (i j : Fin n) (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  (KnopIntegrality.X_sub_X_dvd_sub_rename_swap' i j p).choose

/-- Divided differences at distinct indices commute with extending scalars to a domain.
Multiplication by `xᵢ - xⱼ` determines the image uniquely. -/
private theorem map_difference [IsDomain S] (φ : R →+* S) {i j : Fin n} (h : i ≠ j)
    (p : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (difference i j p) = difference i j (MvPolynomial.map φ p) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (fun he : (X i : MvPolynomial (Fin n) S) = X j =>
    h (X_injective he)))
  have hp := congrArg (MvPolynomial.map φ) (KnopIntegrality.X_sub_X_dvd_sub_rename_swap' i j p).choose_spec
  simp only [map_sub, map_mul, map_X, map_rename] at hp
  exact hp.symm.trans (KnopIntegrality.X_sub_X_dvd_sub_rename_swap' i j (MvPolynomial.map φ p)).choose_spec

/-- Lapointe–Vinet's Dunkl operator `Dᵢ` in equation (9), PDF p. 4. It sums `a xᵢ ∂ᵢ` and the
swap divided differences multiplied by `xᵢ` for all other indices. -/
def dunkl (a : R) (i : Fin n) (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  C a * X i * pderiv i p + ∑ j ∈ Finset.univ.erase i, X i * difference i j p

/-- The Dunkl operators commute with a coefficient homomorphism into a domain. -/
private theorem map_dunkl [IsDomain S] (φ : R →+* S) (a : R) (i : Fin n)
    (p : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (dunkl a i p) = dunkl (φ a) i (MvPolynomial.map φ p) := by
  simp only [dunkl, map_add, map_mul, map_C, map_X, pderiv_map, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun j hj => congrArg (X i * ·) (map_difference φ (Finset.ne_of_mem_erase hj).symm p)

/-- Apply `(D_{j₁} + r) ⋯ (D_{jₖ} + r + k - 1)` with the rightmost factor acting first. For an
increasing list and `r = 1` this is Lapointe–Vinet's equation (11), PDF p. 4. -/
private def shiftedProduct (a : R) : List (Fin n) → ℕ → MvPolynomial (Fin n) R → MvPolynomial (Fin n) R
  | [], _, p => p
  | i :: is, r, p =>
    let q := shiftedProduct a is (r + 1) p
    dunkl a i q + r • q

/-- The ordered product of shifted operators commutes with extension of scalars. -/
private theorem map_shiftedProduct [IsDomain S] (φ : R →+* S) (a : R) (is : List (Fin n))
    (r : ℕ) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (shiftedProduct a is r p) =
      shiftedProduct (φ a) is r (MvPolynomial.map φ p) := by
  induction is generalizing r with
  | nil => rfl
  | cons i is ih => simp [shiftedProduct, map_dunkl, ih]

/-- The creation operator `B⁺ₖ` of equations (11)–(13). Each `k`-element subset
contributes its squarefree monomial times its ordered product of shifted operators. -/
def creation (a : R) (k : ℕ) (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ J ∈ Finset.univ.powersetCard k, (∏ i ∈ J, X i) * shiftedProduct a (J.sort (· ≤ ·)) 1 p

/-- The creation operators commute with coefficient extension to a domain. -/
private theorem map_creation [IsDomain S] (φ : R →+* S) (a : R) (k : ℕ)
    (p : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (creation a k p) = creation (φ a) k (MvPolynomial.map φ p) := by
  simp [creation, map_shiftedProduct]

/-- Starting at one, apply `B⁺₁,…,B⁺ₙ` in increasing order, using `B⁺ₖ` once per column of
height `k`. When `ℓ(λ) ≤ n` this is the right side of Lapointe–Vinet's equation (14), PDF p.
5. -/
def rodrigues (a : R) (lam : YoungDiagram) (n : ℕ) : MvPolynomial (Fin n) R :=
  (List.range n).foldl (fun p i => (creation a (i + 1))^[lam.rowLen i - lam.rowLen (i + 1)] p) 1

/-- The Rodrigues polynomial over a domain is the image of the same construction over
the original coefficient ring, including when the starting partition is empty. -/
theorem map_rodrigues [IsDomain S] (φ : R →+* S) (a : R) (lam : YoungDiagram) (n : ℕ) :
    MvPolynomial.map φ (rodrigues a lam n) = rodrigues (φ a) lam n := by
  have hfold (is : List ℕ) (p : MvPolynomial (Fin n) R) :
      MvPolynomial.map φ (is.foldl (fun q i => (creation a (i+1))^[lam.rowLen i - lam.rowLen (i+1)] q) p) =
        is.foldl (fun q i => (creation (φ a) (i+1))^[lam.rowLen i - lam.rowLen (i+1)] q)
          (MvPolynomial.map φ p) := by
    induction is generalizing p with
    | nil => rfl
    | cons i is ih =>
      have hcomm : Function.Semiconj (MvPolynomial.map φ) (creation (n := n) a (i+1))
          (creation (φ a) (i+1)) := map_creation φ a (i+1)
      rw [List.foldl_cons, List.foldl_cons, ih, hcomm.iterate_right _ p]
  simpa only [rodrigues, map_one] using hfold (List.range n) 1

/-- Assume the Rodrigues identity for `λ` in `|λ|` variables. For any `μ`, the coefficient at
`expVec μ |λ|` in `J_λ` then comes from `ℤ[α]`. The only hypothesis on `P` is this instance of
the identity.

L. Lapointe and L. Vinet, *A Rodrigues formula for the Jack polynomials and the
Macdonald-Stanley conjecture*, [arXiv:q-alg/9509002v1](https://arxiv.org/abs/q-alg/9509002v1),
Theorem 2, PDF p. 6, deduces integrality from Theorem 1, equation (14), PDF p. 5. Here the
witness is the corresponding coefficient of the Rodrigues polynomial constructed over `ℤ[α]`.
-/
theorem monomial_integral_of_rodrigues {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (lam μ : YoungDiagram)
    (hRod : toPoly lam.size (jackJ jackAlpha P lam) = rodrigues jackAlpha lam lam.size) :
    ∃ f : Polynomial ℤ, Polynomial.aeval jackAlpha f = monCoeff lam.size μ (jackJ jackAlpha P lam) := by
  let E := (Polynomial.aeval (R := ℤ) jackAlpha).toRingHom
  let d := expVec μ lam.size
  refine ⟨coeff d (rodrigues (Polynomial.X : Polynomial ℤ) lam lam.size), ?_⟩
  change E _ = coeff d (toPoly lam.size (jackJ jackAlpha P lam))
  rw [hRod, ← coeff_map, map_rodrigues, show E Polynomial.X = jackAlpha from Polynomial.aeval_X _]

end SymFun.LapointeVinet
