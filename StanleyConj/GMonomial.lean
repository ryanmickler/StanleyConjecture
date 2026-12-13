import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import StanleyConj.CauchyKernel

/-!
# The monomial expansion of `g_n(x; q, t)` (Macdonald VI §2, Example 1)

This file proves that the coefficient of `x^α` in the Macdonald function `g_k(x; q, t)` (defined
in `CauchyKernel.lean`) is a product of the constants `(t; q)_{α_i} / (q; q)_{α_i}`. It also
proves a `q`-difference equation for `g_k`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995),
Chapter VI §2, Example 1, p. 314, and (2.8), p. 311.

For a field `F` and `q, t ∈ F`, `SymFun.qbinCoef q t k` is
`c_k = (t; q)_k / (q; q)_k = Π_{i<k} (1 - t q^i)/(1 - q^{i+1})`.
In the four results listed next, `q^r ≠ 1` for every `r ≥ 1`, and there is no condition on `t`.
The last two also assume that `F` has characteristic `0`, since `g_k` is defined by the recursion
of Macdonald VI (2.8), which divides by `k`.

* `SymFun.qbinCoef_succ`: `c_{k+1} (1 - q^{k+1}) = c_k (1 - t q^k)`.
* `SymFun.mul_qbinCoef_eq_sum`: `k c_k = Σ_{r=1}^k gCoef q t r · c_{k-r}`. This is the case of one
  variable of the recursion `n g_n = Σ_{r=1}^n gCoef q t r · p_r g_{n-r}` that defines `g_n`
  (Macdonald VI (2.8)).
* `SymFun.macdonald1995_vi_ex_2_1_g_monomial_expansion` (Macdonald VI §2, Example 1): in `N`
  variables, the coefficient of `x^α` in `g_k(x; q, t)` is `Π_i c_{α_i}` if `|α| = k`, and `0`
  otherwise.
* `SymFun.coeff_toPoly_gFun_shift`: for `k ≥ 1` and the substitution `T_i : x_i ↦ q x_i`,
  `T_i g_k - g_k = x_i (t T_i g_{k-1} - g_{k-1})` in `N` variables.

Proof of `mul_qbinCoef_eq_sum`, in the power series ring `F⟦y⟧`. Let `G = Σ_k c_k y^k`,
`G_1 = Σ_k k c_k y^k`, `L = Σ_r gCoef q t r y^r` and `D = G_1 - L G`, and let `R` be the
substitution `y ↦ q y`. By `qbinCoef_succ`,
`G (1 - y) = R(G) (1 - t y)` and `G_1 (1 - y) - y G = R(G_1) (1 - t y) - t y R(G)`.
Since `gCoef q t r (1 - q^r) = 1 - t^r`, `(L - R(L)) (1 - y) (1 - t y) = (1 - t) y`. These give
`D (1 - y) (1 - t y) = R(D) (1 - t y)^2`, so `D (1 - y) = R(D) (1 - t y)`. The coefficient of
`y^{k+1}` is `d_{k+1} (1 - q^{k+1}) = d_k (1 - t q^k)`, and `d_0 = 0`, so `D = 0`.
-/

noncomputable section

namespace SymFun

variable {F : Type*} [Field F]

/-! ### The coefficients `(t; q)_k / (q; q)_k` -/

/-- `c_k = (t; q)_k / (q; q)_k = Π_{i<k} (1 - t q^i)/(1 - q^{i+1})`
(Macdonald VI §2, Example 1, p. 314), with `(a; q)_k = Π_{i<k} (1 - a q^i)`. -/
def qbinCoef (q t : F) (k : ℕ) : F :=
  ∏ i ∈ Finset.range k, (1 - t * q ^ i) / (1 - q ^ (i + 1))

/-- `c_0 = 1`. -/
theorem qbinCoef_zero (q t : F) : qbinCoef q t 0 = 1 := by
  simp [qbinCoef]

/-- `c_{k+1} (1 - q^{k+1}) = c_k (1 - t q^k)`. -/
theorem qbinCoef_succ {q : F} (t : F) (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) (k : ℕ) :
    qbinCoef q t (k + 1) * (1 - q ^ (k + 1)) = qbinCoef q t k * (1 - t * q ^ k) := by
  have h : (1 : F) - q ^ (k + 1) ≠ 0 := sub_ne_zero.2 (hq (k + 1) k.succ_pos).symm
  rw [qbinCoef, Finset.prod_range_succ, mul_assoc, div_mul_cancel₀ _ h, qbinCoef]

theorem gCoef_zero (q t : F) : gCoef q t 0 = 0 := by
  simp [gCoef]

/-- `gCoef q t r · (1 - q^r) = 1 - t^r` for every `r`, including `r = 0`. -/
theorem gCoef_mul_one_sub {q : F} (t : F) (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) (r : ℕ) :
    gCoef q t r * (1 - q ^ r) = 1 - t ^ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [gCoef]
  · exact div_mul_cancel₀ _ (sub_ne_zero.2 (hq r hr).symm)

/-! ### The identity in one variable -/

section Series

open PowerSeries

/-- `Σ_k c_k y^k`. -/
private def cSer (q t : F) : F⟦X⟧ := mk (qbinCoef q t)

/-- `Σ_k k c_k y^k`. -/
private def cdSer (q t : F) : F⟦X⟧ := mk fun k => (k : F) * qbinCoef q t k

/-- `Σ_r gCoef q t r · y^r`. -/
private def gSer (q t : F) : F⟦X⟧ := mk (gCoef q t)

/-- `Σ_k t^k y^k`. -/
private def tSer (t : F) : F⟦X⟧ := mk fun k => t ^ k

/-- `Σ_k (1 - t^k) y^k`. -/
private def aSer (t : F) : F⟦X⟧ := mk fun k => 1 - t ^ k

private theorem coeff_succ_mul_one_sub (f : F⟦X⟧) (a : F) (n : ℕ) :
    coeff (n + 1) (f * (1 - C a * X)) = coeff (n + 1) f - a * coeff n f := by
  rw [show f * (1 - C a * X) = f - C a * (f * X) by ring, map_sub, coeff_C_mul,
    coeff_succ_mul_X]

private theorem coeff_zero_mul_one_sub (f : F⟦X⟧) (a : F) :
    coeff 0 (f * (1 - C a * X)) = coeff 0 f := by
  rw [show f * (1 - C a * X) = f - C a * (f * X) by ring, map_sub, coeff_C_mul,
    coeff_zero_mul_X, mul_zero, sub_zero]

private theorem one_sub_X_eq : (1 - X : F⟦X⟧) = 1 - C 1 * X := by
  rw [map_one, one_mul]

/-- `G (1 - y) = R(G) (1 - t y)`. -/
private theorem cSer_eq {q : F} (t : F) (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) :
    cSer q t * (1 - X) = rescale q (cSer q t) * (1 - C t * X) := by
  ext n
  rw [one_sub_X_eq]
  cases n with
  | zero => simp [coeff_zero_mul_one_sub, cSer]
  | succ n =>
    rw [coeff_succ_mul_one_sub, coeff_succ_mul_one_sub, coeff_rescale, coeff_rescale]
    simp only [cSer, coeff_mk]
    linear_combination qbinCoef_succ t hq n

/-- `G_1 (1 - y) - y G = R(G_1) (1 - t y) - t y R(G)`. -/
private theorem cdSer_eq {q : F} (t : F) (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) :
    cdSer q t * (1 - X) - cSer q t * X =
      rescale q (cdSer q t) * (1 - C t * X) - C t * (rescale q (cSer q t) * X) := by
  ext n
  rw [one_sub_X_eq]
  cases n with
  | zero =>
    rw [map_sub, map_sub, coeff_zero_mul_one_sub, coeff_zero_mul_one_sub, coeff_C_mul,
      coeff_zero_mul_X, coeff_zero_mul_X, coeff_rescale]
    simp [cdSer]
  | succ n =>
    rw [map_sub, map_sub, coeff_succ_mul_one_sub, coeff_succ_mul_one_sub, coeff_rescale,
      coeff_rescale, coeff_C_mul, coeff_succ_mul_X, coeff_succ_mul_X, coeff_rescale]
    simp only [cSer, cdSer, coeff_mk]
    push_cast
    linear_combination ((n : F) + 1) * qbinCoef_succ t hq n

/-- `L - R(L) = Σ_k (1 - t^k) y^k`. -/
private theorem gSer_sub {q : F} (t : F) (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) :
    gSer q t - rescale q (gSer q t) = aSer t := by
  ext n
  rw [map_sub, coeff_rescale]
  simp only [gSer, aSer, coeff_mk]
  linear_combination gCoef_mul_one_sub t hq n

/-- `(Σ_k (1 - t^k) y^k) (1 - y) = (1 - t) y Σ_k t^k y^k`. -/
private theorem aSer_mul (t : F) : aSer t * (1 - X) = C (1 - t) * (tSer t * X) := by
  ext n
  rw [one_sub_X_eq]
  cases n with
  | zero => simp [coeff_zero_mul_one_sub, aSer]
  | succ n =>
    rw [coeff_succ_mul_one_sub, coeff_C_mul, coeff_succ_mul_X]
    simp only [aSer, tSer, coeff_mk]
    ring

/-- `(Σ_k t^k y^k) (1 - t y) = 1`. -/
private theorem tSer_mul (t : F) : tSer t * (1 - C t * X) = 1 := by
  ext n
  cases n with
  | zero => simp [coeff_zero_mul_one_sub, tSer]
  | succ n =>
    rw [coeff_succ_mul_one_sub, coeff_one, if_neg n.succ_ne_zero]
    simp only [tSer, coeff_mk]
    ring

private theorem one_sub_C_mul_X_ne_zero (t : F) : (1 - C t * X : F⟦X⟧) ≠ 0 := by
  intro h
  have h0 := congrArg (coeff 0) h
  simp at h0

/-- `k c_k = Σ_{i+j=k} gCoef q t i · c_j`. The term `i = 0` is `0`, since `gCoef q t 0 = 0`. -/
theorem mul_qbinCoef_eq_sum_antidiagonal {q : F} (t : F) (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1)
    (k : ℕ) :
    (k : F) * qbinCoef q t k =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, gCoef q t x.1 * qbinCoef q t x.2 := by
  set D : F⟦X⟧ := cdSer q t - gSer q t * cSer q t with hD
  have hDeq : D * (1 - X) = rescale q D * (1 - C t * X) := by
    refine mul_right_cancel₀ (one_sub_C_mul_X_ne_zero t) ?_
    have eC : C (1 - t) = 1 - C t := by rw [map_sub, map_one]
    rw [hD, map_sub, map_mul]
    linear_combination (1 - C t * X) * cdSer_eq t hq +
      (C t * X - rescale q (gSer q t) * (1 - C t * X)) * cSer_eq t hq -
      cSer q t * (1 - X) * (1 - C t * X) * gSer_sub t hq -
      cSer q t * (1 - C t * X) * aSer_mul t -
      C (1 - t) * cSer q t * X * tSer_mul t - cSer q t * X * eC
  have hd : ∀ n, coeff n D = 0 := by
    intro n
    induction n with
    | zero => simp [hD, cdSer, gSer, cSer, coeff_mul, gCoef_zero]
    | succ n ih =>
      have h := congrArg (coeff (n + 1)) hDeq
      rw [one_sub_X_eq, coeff_succ_mul_one_sub, coeff_succ_mul_one_sub, coeff_rescale,
        coeff_rescale, ih] at h
      have h2 : coeff (n + 1) D * (1 - q ^ (n + 1)) = 0 := by linear_combination h
      exact (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 (hq (n + 1) n.succ_pos).symm)
  have h := hd k
  rw [hD, map_sub, sub_eq_zero, coeff_mul] at h
  simpa only [cdSer, gSer, cSer, coeff_mk] using h

/-- `k c_k = Σ_{r=1}^k gCoef q t r · c_{k-r}`, the case of one variable of the recursion of
Macdonald VI (2.8). Here the sum is over `r + 1` with `r < k`. -/
theorem mul_qbinCoef_eq_sum {q : F} (t : F) (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) (k : ℕ) :
    (k : F) * qbinCoef q t k =
      ∑ r ∈ Finset.range k, gCoef q t (r + 1) * qbinCoef q t (k - (r + 1)) := by
  rw [mul_qbinCoef_eq_sum_antidiagonal t hq k]
  cases k with
  | zero => simp [gCoef_zero]
  | succ m =>
    rw [Finset.Nat.sum_antidiagonal_succ, gCoef_zero, zero_mul, zero_add,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only
    rw [Nat.add_sub_add_right]

end Series

/-! ### Monomial coefficients of `g_k` -/

section Monomial

open MvPolynomial

/-- `p_k(x_1, …, x_N) = Σ_i x_i^k`. -/
theorem toPoly_p (N : ℕ) (k : ℕ+) :
    toPoly N (p k : SymFun F) = ∑ i : Fin N, X i ^ (k : ℕ) := by
  simp [toPoly, p, psum]

/-- For `m ≤ n + 1`, `Σ_{r=0}^{n} gCoef q t (r+1) · [r + 1 ≤ m] c_{m-r-1} = m c_m`. -/
private theorem sum_gCoef_qbinCoef {q : F} (t : F) (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) {m n : ℕ}
    (hm : m ≤ n + 1) :
    ∑ r : Fin (n + 1), gCoef q t ((r : ℕ) + 1) *
      (if (r : ℕ) + 1 ≤ m then qbinCoef q t (m - ((r : ℕ) + 1)) else 0) =
        (m : F) * qbinCoef q t m := by
  rw [Fin.sum_univ_eq_sum_range (fun r => gCoef q t (r + 1) *
      (if r + 1 ≤ m then qbinCoef q t (m - (r + 1)) else 0)) (n + 1),
    mul_qbinCoef_eq_sum t hq m]
  have hsub : ∑ r ∈ Finset.range m, gCoef q t (r + 1) *
      (if r + 1 ≤ m then qbinCoef q t (m - (r + 1)) else 0) =
      ∑ r ∈ Finset.range (n + 1), gCoef q t (r + 1) *
      (if r + 1 ≤ m then qbinCoef q t (m - (r + 1)) else 0) :=
    Finset.sum_subset (Finset.range_subset_range.2 hm) fun r _ hr => by
      rw [Finset.mem_range] at hr
      rw [if_neg (by omega), mul_zero]
  rw [← hsub]
  exact Finset.sum_congr rfl fun r hr => by
    rw [Finset.mem_range] at hr
    rw [if_pos (by omega)]

/-- If `[x^β] f = [|β| = d - m] Π_l c_{β_l}` for every `β` and `m ≤ d`, then
`[x^α] (x_i^m f) = [|α| = d] [m ≤ α_i] c_{α_i - m} Π_{l ≠ i} c_{α_l}`. -/
private theorem coeff_X_pow_mul_eq (q t : F) {N : ℕ} (α : Fin N →₀ ℕ) (i : Fin N) {m d : ℕ}
    (hmd : m ≤ d) (f : MvPolynomial (Fin N) F)
    (hf : ∀ β : Fin N →₀ ℕ, coeff β f = if β.degree = d - m then ∏ l, qbinCoef q t (β l) else 0) :
    coeff α (X i ^ m * f) = if α.degree = d then
      (if m ≤ α i then qbinCoef q t (α i - m) else 0) *
        ∏ l ∈ Finset.univ.erase i, qbinCoef q t (α l) else 0 := by
  classical
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  by_cases h : m ≤ α i
  · have hle : Finsupp.single i m ≤ α := Finsupp.single_le_iff.2 h
    have hdeg : (α - Finsupp.single i m).degree + m = α.degree := by
      have h1 := map_add Finsupp.degree (α - Finsupp.single i m) (Finsupp.single i m)
      rwa [tsub_add_cancel_of_le hle, Finsupp.degree_single, eq_comm] at h1
    rw [if_pos hle, one_mul, hf, if_pos h]
    by_cases hd : α.degree = d
    · rw [if_pos (by omega), if_pos hd,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      · refine Finset.prod_congr rfl fun l hl => ?_
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne' (Finset.ne_of_mem_erase hl).symm,
          tsub_zero]
    · rw [if_neg (by omega), if_neg hd]
  · rw [if_neg (fun h' => h (Finsupp.single_le_iff.1 h')), if_neg h, zero_mul, ite_self]

/-- **Macdonald VI §2, Example 1, p. 314.** The monomial expansion
`g_n = Σ_{|μ| = n} (t; q)_μ/(q; q)_μ m_μ`. Macdonald states it for the infinite alphabet. Here it is
the coefficient of `x^α` in `N` variables, which is `Π_i (t; q)_{α_i} / (q; q)_{α_i}` if
`|α| = Σ_i α_i = k` and `0` otherwise, and it is the coefficient of `m_μ` for `μ` the sorted `α`.
The hypothesis is `q^r ≠ 1` for every `r ≥ 1`. Proved by induction on `k` from the recursion
that defines `g_k`, not from the generating function used in the book. -/
theorem macdonald1995_vi_ex_2_1_g_monomial_expansion [CharZero F] {q t : F} (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) {N : ℕ}
    (k : ℕ) (α : Fin N →₀ ℕ) :
    coeff α (toPoly N (gFun q t k)) = if α.degree = k then ∏ i, qbinCoef q t (α i) else 0 := by
  classical
  induction k using Nat.strong_induction_on generalizing α with
  | _ k ih =>
    cases k with
    | zero =>
      rw [gFun_zero, map_one, coeff_one]
      by_cases h : α = 0
      · subst h
        simp [qbinCoef_zero]
      · rw [if_neg (Ne.symm h), if_neg (by rwa [Finsupp.degree_eq_zero_iff])]
    | succ n =>
      have hterm : ∀ (r : Fin (n + 1)) (i : Fin N),
          coeff α (X i ^ ((r : ℕ) + 1) * toPoly N (gFun q t (n - (r : ℕ)))) =
            if α.degree = n + 1 then
              (if (r : ℕ) + 1 ≤ α i then qbinCoef q t (α i - ((r : ℕ) + 1)) else 0) *
                ∏ l ∈ Finset.univ.erase i, qbinCoef q t (α l)
            else 0 := by
        intro r i
        refine coeff_X_pow_mul_eq q t α i (m := (r : ℕ) + 1) (d := n + 1) (by omega) _
          fun β => ?_
        rw [ih (n - r) (by omega), show n + 1 - ((r : ℕ) + 1) = n - r by omega]
      rw [gFun_succ, map_smul, coeff_smul, map_sum, coeff_sum, smul_eq_mul]
      simp_rw [map_smul, coeff_smul, map_mul, toPoly_p, Nat.succPNat_coe, Nat.succ_eq_add_one,
        Finset.sum_mul, coeff_sum, hterm, smul_eq_mul]
      by_cases hd : α.degree = n + 1
      · have hsum : (∑ i, (α i : F)) = ((n + 1 : ℕ) : F) := by
          rw [← hd, Finsupp.degree_apply, Nat.cast_sum]
          exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
            rw [Finsupp.notMem_support_iff.1 hi, Nat.cast_zero]).symm
        have key : ∑ r : Fin (n + 1), gCoef q t ((r : ℕ) + 1) * ∑ i : Fin N,
            (if α.degree = n + 1 then
              (if (r : ℕ) + 1 ≤ α i then qbinCoef q t (α i - ((r : ℕ) + 1)) else 0) *
                ∏ l ∈ Finset.univ.erase i, qbinCoef q t (α l) else 0) =
            ((n + 1 : ℕ) : F) * ∏ l, qbinCoef q t (α l) := by
          simp only [if_pos hd, Finset.mul_sum]
          rw [Finset.sum_comm, ← hsum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi : α i ≤ n + 1 := hd ▸ Finsupp.le_degree i α
          rw [← Finset.mul_prod_erase Finset.univ (fun l => qbinCoef q t (α l))
            (Finset.mem_univ i), ← mul_assoc, ← sum_gCoef_qbinCoef t hq hi, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ => by ring
        rw [key, if_pos hd, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)), one_mul]
      · simp only [if_neg hd, Finset.sum_const_zero, mul_zero]

/-! ### The `q`-difference equation -/

/-- The substitution `x_i ↦ q x_i` in `N` variables. -/
def qShift (q : F) {N : ℕ} (i : Fin N) : MvPolynomial (Fin N) F →ₐ[F] MvPolynomial (Fin N) F :=
  aeval fun j => if j = i then C q * X j else X j

theorem qShift_monomial (q : F) {N : ℕ} (i : Fin N) (β : Fin N →₀ ℕ) (a : F) :
    qShift q i (monomial β a) = monomial β (q ^ β i * a) := by
  have h : ∀ j, (if j = i then C q * X j else X j) ^ β j =
      C (if j = i then q ^ β j else 1) * (X j : MvPolynomial (Fin N) F) ^ β j := by
    intro j
    split_ifs <;> simp [mul_pow]
  rw [qShift, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finset.prod_congr rfl fun j _ => h j, Finset.prod_mul_distrib, ← map_prod,
    Finset.prod_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), algebraMap_eq, map_mul]
  ring

/-- `[x^α] T_i f = q^{α_i} [x^α] f` for the substitution `T_i : x_i ↦ q x_i`. -/
theorem coeff_qShift (q : F) {N : ℕ} (i : Fin N) (f : MvPolynomial (Fin N) F)
    (α : Fin N →₀ ℕ) : coeff α (qShift q i f) = q ^ α i * coeff α f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial β a =>
    rw [qShift_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add f g hf hg => rw [map_add, coeff_add, coeff_add, hf, hg, mul_add]

/-- **The `q`-difference equation of `g_k`.** Let `q^r ≠ 1` for every `r ≥ 1`, `k ≥ 1`, and let
`T_i` be the substitution `x_i ↦ q x_i` in `N` variables. Then
`T_i g_k - g_k = x_i (t T_i g_{k-1} - g_{k-1})`. On the coefficient of `x^α` with `α_i ≥ 1` this
is `c_{α_i} (q^{α_i} - 1) = c_{α_i - 1} (t q^{α_i - 1} - 1)` times `Π_{l ≠ i} c_{α_l}`. -/
theorem coeff_toPoly_gFun_shift [CharZero F] {q t : F} (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1)
    {N : ℕ} (i : Fin N) {k : ℕ} (hk : 1 ≤ k) :
    qShift q i (toPoly N (gFun q t k)) - toPoly N (gFun q t k) =
      X i * (C t * qShift q i (toPoly N (gFun q t (k - 1))) - toPoly N (gFun q t (k - 1))) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ext α
  rw [coeff_sub, coeff_qShift, coeff_X_mul', macdonald1995_vi_ex_2_1_g_monomial_expansion hq]
  by_cases hα : α i = 0
  · rw [if_neg (show i ∉ α.support by rwa [Finsupp.mem_support_iff, not_not]), hα, pow_zero,
      one_mul, sub_self]
  · obtain ⟨m, hm⟩ : ∃ m, α i = m + 1 := ⟨α i - 1, by omega⟩
    have hle : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.2 (by omega)
    have hdeg : (α - Finsupp.single i 1).degree + 1 = α.degree := by
      have h1 := map_add Finsupp.degree (α - Finsupp.single i 1) (Finsupp.single i 1)
      rwa [tsub_add_cancel_of_le hle, Finsupp.degree_single, eq_comm] at h1
    have hi : (α - Finsupp.single i 1 : Fin N →₀ ℕ) i = m := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same, hm, Nat.add_sub_cancel]
    rw [if_pos (Finsupp.mem_support_iff.2 hα), coeff_sub, coeff_C_mul, coeff_qShift,
      macdonald1995_vi_ex_2_1_g_monomial_expansion hq, hi]
    by_cases hd : α.degree = n + 1
    · have hrest : ∏ l ∈ Finset.univ.erase i,
          qbinCoef q t ((α - Finsupp.single i 1 : Fin N →₀ ℕ) l) =
          ∏ l ∈ Finset.univ.erase i, qbinCoef q t (α l) :=
        Finset.prod_congr rfl fun l hl => by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne' (Finset.ne_of_mem_erase hl).symm,
            tsub_zero]
      rw [if_pos hd, if_pos (by omega),
        ← Finset.mul_prod_erase Finset.univ (fun l => qbinCoef q t (α l)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ
          (fun l => qbinCoef q t ((α - Finsupp.single i 1 : Fin N →₀ ℕ) l)) (Finset.mem_univ i),
        hrest]
      simp only [hi, hm]
      linear_combination
        (-(∏ l ∈ Finset.univ.erase i, qbinCoef q t (α l))) * qbinCoef_succ t hq m
    · rw [if_neg hd, if_neg (by omega)]
      ring

end Monomial

end SymFun
