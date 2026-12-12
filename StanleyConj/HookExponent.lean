import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Rat.Floor

/-!
# Counting binomials of bounded exponent

For a product of factors `1 - X^e` with positive exponents, the coefficient in the
least possible positive degree is the negative of the number of factors in that degree.
Successive exact divisions therefore recover the exponent multiset even when the
binomials have common divisors. The arm and leg formula uses its cumulative counts.
-/

open Polynomial

namespace UnionCorr.StanleySmooth

noncomputable section

/-- Starting with `H`, divide out the binomials of exponents 1 through `k` and count them.
For a product of positive-exponent binomials the negated coefficients used here
are natural numbers, and each division is exact. -/
def removeBinomials (H : ℚ[X]) : ℕ → ℚ[X] × ℕ
  | 0 => (H, 0)
  | n + 1 =>
    let (R, c) := removeBinomials H n
    let m := ⌊-R.coeff (n + 1)⌋₊
    (R / (1 - X ^ (n + 1)) ^ m, c + m)

variable {ι : Type*}

/-- If every exponent is at least `k > 0`, only a single nonconstant term can
contribute to degree `k`. Each factor with exponent `k` contributes −1. -/
private theorem coeff_binomial_prod (s : Finset ι) (e : ι → ℕ) {k : ℕ} (hk : 0 < k)
    (he : ∀ i ∈ s, k ≤ e i) :
    (∏ i ∈ s, (1 - X ^ e i : ℚ[X])).coeff k = -((s.filter fun i => e i = k).card : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one, hk.ne']
  | @insert i s his ih =>
    have hi := he i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, k ≤ e j := fun j hj => he j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert his, sub_mul, one_mul, coeff_sub, coeff_X_pow_mul', ih hs,
      Finset.filter_insert]
    rcases hi.eq_or_lt with h | h
    · have h0 : (∏ j ∈ s, (1 - X ^ e j : ℚ[X])).coeff 0 = 1 := by
        rw [coeff_zero_eq_eval_zero, eval_prod]
        exact Finset.prod_eq_one fun j hj => by simp [ne_of_gt (hk.trans_le (hs j hj))]
      rw [← h, if_pos le_rfl, Nat.sub_self, h0, if_pos rfl, Finset.card_insert_of_notMem
        (fun hmem => his (Finset.mem_filter.mp hmem).1), Nat.cast_add, Nat.cast_one, neg_add,
        sub_eq_add_neg]
    · rw [if_neg (not_le.mpr h), if_neg h.ne', sub_zero]

/-- For any finite list of positive exponents the remainder consists precisely of
the factors above the cutoff. The second component counts those at or below it. -/
theorem removeBinomials_prod (s : Finset ι) (e : ι → ℕ) (he : ∀ i ∈ s, 0 < e i) (k : ℕ) :
    removeBinomials (∏ i ∈ s, (1 - X ^ e i : ℚ[X])) k =
      (∏ i ∈ s with k < e i, (1 - X ^ e i : ℚ[X]), (s.filter fun i => e i ≤ k).card) := by
  induction k with
  | zero =>
    have h : (s.filter fun i => e i ≤ 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i hi => not_le.mpr (he i hi)
    rw [removeBinomials, h, Finset.filter_true_of_mem he, Finset.card_empty]
  | succ n ih =>
    let t := s.filter fun i => n < e i
    have hcoeff := coeff_binomial_prod t e (Nat.succ_pos n) (fun _ hi => (Finset.mem_filter.mp hi).2)
    have hnext : (t.filter fun i => ¬ e i = n + 1) = s.filter fun i => n + 1 < e i := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun _ _ => by omega
    rw [removeBinomials, ih]
    dsimp only
    rw [hcoeff, neg_neg, Nat.floor_natCast]
    apply Prod.ext
    · apply Eq.symm
      apply EuclideanDomain.eq_div_of_mul_eq_right
      · apply pow_ne_zero
        intro h
        have := congrArg (eval (0 : ℚ)) h
        simp at this
      · have split := Finset.prod_filter_mul_prod_filter_not t (fun i => e i = n + 1)
          (fun i => (1 - X ^ e i : ℚ[X]))
        rw [hnext, Finset.prod_congr (rfl : (t.filter fun i => e i = n + 1) = _)
          (g := fun _ => (1 - X ^ (n + 1) : ℚ[X]))
          (fun _ hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.prod_const] at split
        exact split
    · dsimp only
      rw [Finset.filter_filter]
      simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> omega

end

end UnionCorr.StanleySmooth
