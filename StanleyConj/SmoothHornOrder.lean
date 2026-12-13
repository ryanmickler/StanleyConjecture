import StanleyConj.SmoothHornResolvent

/-!
# Extracting selected row widths from the Horn resolvent

For the applications in §1 of `notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026)
the output is the fixed monomial ideal, even when the inputs move over the
dual numbers. In the rectangle ending at the last box of each selected row,
the abscissa is nilpotent. Finite geometric sums clear all the linear factors
of the denominator. Only the constant term of their product is needed.
-/

noncomputable section

open Polynomial Finset

namespace UnionCorr.StanleySmooth.Horn

variable {R A : Type*} [CommRing R] [CommRing A] {k : ℕ}

/-- Multiplication by a polynomial whose constant term detects scalars preserves
the order of vanishing at zero of scalar polynomials. The coefficient rings may
have zero divisors. -/
theorem order_reflects (ι : R →+* A) (q : A[X])
    (h : ∀ a, q.coeff 0 * ι a = 0 → a = 0) (p : R[X]) (n : ℕ)
    (hd : X ^ n ∣ q * Polynomial.map ι p) : X ^ n ∣ p := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have hp : X ∣ p := by
      apply X_dvd_iff.mpr
      apply h
      have he := X_pow_dvd_iff.mp hd 0 (Nat.succ_pos n)
      rwa [← constantCoeff_apply, _root_.map_mul, constantCoeff_apply, constantCoeff_apply,
        coeff_map] at he
    obtain ⟨r, rfl⟩ := hp
    rw [Polynomial.map_mul, map_X, mul_left_comm] at hd
    have hr : X ^ n ∣ q * Polynomial.map ι r := by
      apply X_pow_dvd_iff.mpr
      intro j hj
      have he := X_pow_dvd_iff.mp hd (j + 1) (Nat.succ_lt_succ hj)
      rwa [coeff_X_mul] at he
    rw [pow_succ']
    exact mul_dvd_mul_left X (ih r hr)

/-- The finite geometric sum for a slot of width `b + 1`. The index `b` is
the zero-based column number of its last standard monomial. -/
def rowInverse (x : A) (b : ℕ) : A[X] :=
  ∑ i ∈ range (b + 1), X ^ i * C x ^ (b - i)

/-- For an abscissa truncated at the row width the finite sum clears one
factor of the resolvent denominator. -/
theorem rowInverse_mul (x : A) (b : ℕ) (hx : x ^ (b + 1) = 0) :
    rowInverse x b * (X - C x) = X ^ (b + 1) := by
  simpa only [rowInverse, Nat.add_sub_cancel, ← map_pow, hx, map_zero, sub_zero]
    using geom_sum₂_mul X (C x) (b + 1)

/-- The constant term of the finite sum is the top power in its row. -/
theorem constantCoeff_rowInverse (x : A) (b : ℕ) :
    constantCoeff (rowInverse x b) = x ^ b := by
  rw [rowInverse, map_sum, sum_eq_single 0]
  · simp [← map_pow]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

/-- The coefficient of the tensor of last boxes detects the scalar factor
of the numerator. If the denominator divides that numerator, the scalar
polynomial is divisible by the parameter to the sum of the row widths. -/
theorem selected_order (ι : R →+* A) (x : Fin k → A) (b : Fin k → ℕ)
    (hx : ∀ j, x j ^ (b j + 1) = 0) (u : A)
    (hu : ∀ a, (∏ j, x j ^ b j) * u * ι a = 0 → a = 0)
    (p : R[X]) (hd : denominator x ∣ C u * Polynomial.map ι p) :
    X ^ (∑ j, (b j + 1)) ∣ p := by
  let M := ∏ j, rowInverse (x j) (b j)
  have he : M * denominator x = X ^ (∑ j, (b j + 1)) := by
    rw [denominator, ← prod_mul_distrib, ← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun j _ => rowInverse_mul _ _ (hx j)
  apply order_reflects ι (M * C u)
  · rw [← constantCoeff_apply, _root_.map_mul, constantCoeff_apply (C u), coeff_C_zero]
    simp only [M, _root_.map_prod, constantCoeff_rowInverse]
    exact hu
  · rw [← he, mul_assoc]
    exact mul_dvd_mul_left M hd

/-- If the input rows are translated by `v` and `w`, the product of their
monic relations depends only on the two sums `m` and `n` of selected widths. -/
def translated (v w : R) (m n : ℕ) : R[X] :=
  (X - C v) ^ m * (X - C w) ^ n

/-- Translated input relations have leading coefficient one over every base. -/
theorem translated_monic (v w : R) (m n : ℕ) : (translated v w m n).Monic :=
  ((monic_X_sub_C v).pow m).mul ((monic_X_sub_C w).pow n)

/-- The degree of the product of translated relations is the sum of the
selected input widths, even over the dual numbers. -/
theorem natDegree_translated [Nontrivial R] (v w : R) (m n : ℕ) :
    (translated v w m n).natDegree = m + n := by
  rw [translated, ((monic_X_sub_C v).pow m).natDegree_mul ((monic_X_sub_C w).pow n),
    (monic_X_sub_C v).natDegree_pow, (monic_X_sub_C w).natDegree_pow,
    natDegree_X_sub_C, natDegree_X_sub_C, mul_one, mul_one]

/-- An order bound on the translated product gives the Horn inequality.
At equality, comparing the coefficients one below the leading term gives
the weighted translation equation. -/
theorem translated_constraint [Nontrivial R] {v w : R} {m n d : ℕ}
    (hd : X ^ d ∣ translated v w m n) :
    d ≤ m + n ∧ (d = m + n → m • v + n • w = 0) := by
  have hm := translated_monic v w m n
  have ht := natDegree_translated v w m n
  have hx : (X ^ d : R[X]).natDegree = d := natDegree_X_pow _
  constructor
  · by_contra! hlt
    exact ((monic_X.pow d).not_dvd_of_natDegree_lt hm.ne_zero (by omega)) hd
  · intro he
    have heq := eq_of_monic_of_dvd_of_natDegree_le (monic_X.pow d) hm hd (by omega)
    have hn := congrArg nextCoeff heq
    rw [translated, ((monic_X_sub_C v).pow m).nextCoeff_mul ((monic_X_sub_C w).pow n),
      (monic_X_sub_C v).nextCoeff_pow, (monic_X_sub_C w).nextCoeff_pow,
      nextCoeff_X_sub_C, nextCoeff_X_sub_C, monic_X.nextCoeff_pow] at hn
    have h0 : (X : R[X]).nextCoeff = 0 := by simpa using nextCoeff_X_sub_C (0 : R)
    rw [smul_neg, smul_neg, ← neg_add, h0, smul_zero, neg_eq_zero] at hn
    exact hn

/-- On a fixed monomial output with row widths `b j + 1`, assume the selected
ordinate coefficient detects scalars. Divisibility of the resolvent for
oppositely translated inputs gives both the Horn inequality and, at equality,
the vanishing of the relative translation weight. The element `ε` can be the
infinitesimal generator of the dual numbers in characteristic zero. -/
theorem relative_translation_constraint [Nontrivial R]
    (ι : R →+* A) (x : Fin k → A) (b : Fin k → ℕ)
    (hx : ∀ j, x j ^ (b j + 1) = 0) (u : A)
    (hu : ∀ r, (∏ j, x j ^ b j) * u * ι r = 0 → r = 0)
    (a c m n : ℕ) (ε : R) (hε : Function.Injective (fun t : ℕ => t • ε))
    (hd : denominator x ∣ C u * Polynomial.map ι (translated (c • ε) (-(a • ε)) m n)) :
    (∑ j, (b j + 1)) ≤ m + n ∧ ((∑ j, (b j + 1)) = m + n → c * m = a * n) := by
  obtain ⟨hle, heq⟩ := translated_constraint (selected_order ι x b hx u hu _ hd)
  refine ⟨hle, fun h => hε ?_⟩
  have hv := heq h
  rw [smul_neg, ← sub_eq_add_neg, sub_eq_zero, smul_smul, smul_smul] at hv
  simpa only [Nat.mul_comm c m, Nat.mul_comm a n] using hv

end UnionCorr.StanleySmooth.Horn
