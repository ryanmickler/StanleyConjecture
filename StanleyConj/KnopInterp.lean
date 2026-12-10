import StanleyConj.MacShiftLaurent

/-!
# Knop's interpolation polynomials, §§2–3

This file formalizes §§2 and 3 of Knop's paper. §2 defines the polynomials `E_λ` and `P_λ` by
their zeros at the points `μ̄` and proves that they exist and are unique. §3 introduces the Hecke
operators `H_i` and the operators `Ξ_i` and shows that every `E_λ` is an eigenfunction of every
`Ξ_i`. Its results are used in `KnopIntegrality.lean`, `KnopTopPart.lean` and
`MacExtraVanishing.lean`.

**Sources.** F. Knop, *Symmetric and non-symmetric quantum Capelli polynomials*, Comment. Math.
Helv. 72 (1997) 84–100, arXiv:q-alg/9603028v1. The numbers are those of the arXiv version, where
results are numbered sequentially within each section, across all result types: §2 has Lemma 2.1,
Theorems 2.2–2.4, Corollaries 2.5–2.6, Propositions 2.7–2.8; §3 has Lemma 3.1, Corollaries
3.2–3.4, Lemma 3.5, Theorem 3.6, Corollaries 3.7–3.8, Theorem 3.9, Lemma 3.10, Theorem 3.11.
A declaration named `knop_q_alg_9603028v1_*` is the printed statement of the number in its name,
with the conventions below, unless its docstring says otherwise.

## Conventions

* `K` is a field and `q, t ∈ K` satisfy `Generic q t`: `q ≠ 0`, `t ≠ 0`, `t ≠ 1`, and
  `q^a t^b ≠ 1` for all `a ≥ 1`, `b ≥ 0`. Knop states `q^a t^b ≠ 1` for `a, b ≥ 1` and
  characteristic `0`. The case `b = 0` is needed in the proof of Theorem 2.2 (for `n = 1`,
  `S(1, 2) = {1, q, q^2}` must consist of three points), and `t ≠ 1` is used in Lemma 3.1 when
  `μ_i = μ_{i+1}`. Characteristic `0` is not used. Over `ℚ(q,t)` all four hypotheses hold
  (`generic_macQ_macT`).
* Variables are numbered from `0`. Knop's `z_1, …, z_n` are `X 0, …, X (n-1)`. Where Knop's
  `z_n` occurs (the operators `Δ`, `Φ` and §3) the number of variables is written `n + 1`, so
  Knop's `z_n` is `X (Fin.last n)` and Knop's `t^{-n+1}` is `t^{-n}`.
* A composition is a function `λ : Fin n → ℕ`, with `|λ| = size λ = Σ_i λ_i` and monomial
  `z^λ = monomial (mono λ) 1`.
* `kIdx λ i = k_i(λ) = #{j < i : λ_j ≥ λ_i} + #{j > i : λ_j > λ_i}` and
  `bar q t λ i = λ̄_i = q^{λ_i} t^{-k_i(λ)}`, Knop's `\lamq` (§2, display after the definition of
  `ρ`). This index is unchanged by numbering from `0`. For a partition `λ`, `k_i(λ) = i`, so
  `λ̄ = (q^{λ_i} t^{-i})_i`, the point `knopPoint` of `MacShiftLaurent.lean`. With Knop's
  `ρ = (t^{-i})_{i<n}` this is `λ̄ = q^λ ρ` for a partition `λ`.
* `S(n, d)` is the set of the points `μ̄` with `μ ∈ ℕ^n` and `|μ| ≤ d`.
* `star λ = λ* = (λ_n - 1, λ_1, …, λ_{n-1})` (Lemma 2.1), `delta q n = Δ`,
  `Δ f(z) = f(z_n/q, z_1, …, z_{n-1})`, and `phi q t n = Φ = (z_n - t^{-n+1}) Δ`.
* §3 is written in `n + 1` variables. For `i : Fin n`, `sw i = s_i` exchanges `X i.castSucc` and
  `X i.succ`, `ddiff i = N_i` is defined by `(z_i - z_{i+1}) N_i f = f - s_i f`,
  `hecke t i = H_i = t s_i - (1 - t) z_i N_i` and `heckeBar t i = H̄_i = s_i - (1 - t) z_{i+1} N_i`.
  So Lean's `hecke t i` is Knop's `H_{i+1}`. Knop's other expressions `H_i = s_i - (1 - t) N_i z_i`
  and `H̄_i = t s_i - (1 - t) N_i z_{i+1}` are `hecke_apply'` and `heckeBar_apply'`.
* For `a : Fin (n + 1)` (Knop's index `i = a + 1`), `Yop q t n a = H_a ⋯ H_{n-1} Φ H_0 ⋯ H_{a-1}`,
  `xiInv q t n a = ξ_{a+1}^{-1} = H̄_a ⋯ H̄_{n-1} Δ H_0 ⋯ H_{a-1}`, and `Xi q t n a = Ξ_{a+1}` is
  defined on polynomials by `z_a Ξ f = f + Y_a f` (Lemma 3.5).

## Results

Lemma 2.1 `knop_q_alg_9603028v1_lem_2_1_bar_star`; Theorem 2.2 `knop_q_alg_9603028v1_thm_2_2_existence`, `knop_q_alg_9603028v1_thm_2_2_uniqueness`,
`knop_q_alg_9603028v1_thm_2_2_interpolation`; Theorem 2.3 `knop_q_alg_9603028v1_thm_2_3_sym_existence`, `knop_q_alg_9603028v1_thm_2_3_sym_uniqueness`;
Theorem 2.4 (a) `E`, `knop_q_alg_9603028v1_thm_2_4_a_nonsym_interp_unique` (with `totalDegree_E_le`, `eval_E_eq_zero`, `coeff_E_self`);
Theorem 2.4 (b) `P`, `knop_q_alg_9603028v1_thm_2_4_b_sym_interp_unique`, `eval_P_self_ne_zero`; Corollary 2.5 `knop_q_alg_9603028v1_cor_2_5_e_eq_phi_e_star`;
Corollary 2.6 `knop_q_alg_9603028v1_cor_2_6_e_span_orbit_space`, `knop_q_alg_9603028v1_cor_2_6_e_linear_independent`, `knop_q_alg_9603028v1_cor_2_6_orbit_space_inf_sym`,
`knop_q_alg_9603028v1_cor_2_6_direct_sum_spanning`, `knop_q_alg_9603028v1_cor_2_6_direct_sum_independent`; the relations of §3 `hecke_sub_heckeBar`,
`hecke_heckeBar`, `hecke_quadratic`, `hecke_X_succ_mul`; Lemma 3.1 `knop_q_alg_9603028v1_lem_3_1_hecke_bar_eval`,
`knop_q_alg_9603028v1_lem_3_1_hecke_eval`; Corollaries 3.2–3.4 `knop_q_alg_9603028v1_cor_3_2_hecke_preserves_orbit_space`, `knop_q_alg_9603028v1_cor_3_3_algebra_preserves_vanishing`, `knop_q_alg_9603028v1_cor_3_3_ideal_raises_vanishing`,
`knop_q_alg_9603028v1_cor_3_4_hecke_eigen_equal_parts`; Lemma 3.5 `knop_q_alg_9603028v1_lem_3_5_xi_polynomial`, with `X_last_dvd_xiInv_sub`; `heckeBar_Xi_heckeBar`,
`hecke_Xi`; Theorem 3.6 `knop_q_alg_9603028v1_thm_3_6_xi_eigen`; Corollaries 3.7–3.8 `knop_q_alg_9603028v1_cor_3_7_xi_commute`, `knop_q_alg_9603028v1_cor_3_8_xi_sym_eigen`,
`knop_q_alg_9603028v1_cor_3_8_xi_sym_commute_hecke`. Bridge to `MacShiftLaurent.lean`: `toPoly_shiftedMacJ_eq_smul_P`,
`bridge_scalar_ne_zero`.

Not formalized here: the braid relations of §3 (Knop cites Cherednik, Macdonald and [Kn1]; they
are not used in the proofs of §§2–3), the relation `H_i Ξ_j = Ξ_j H_i` for `j ≠ i, i + 1`,
Propositions 2.7–2.8, and Theorem 3.9, Lemma 3.10, Theorem 3.11. Lemma 3.1 and Corollary 3.3 are
stated for polynomials, not Laurent polynomials.

## Two misprints in the source

* Corollary 2.5 reads `E_λ = Φ(E_{λ*})`. With `[z^λ] E_λ = 1` it is
  `E_λ = q^{λ_n - 1} Φ(E_{λ*})` (`knop_q_alg_9603028v1_cor_2_5_e_eq_phi_e_star`).
* In the proof of Lemma 3.5, the congruence `(*)` reads `Δ H_1 ⋯ H_i f ≡ t^{i-1} Δ s_1 ⋯ s_i f`.
  The exponent is `i`. For `n = 2`, `i = 1`, `f = 1`: `Δ H_1 1 = t` and `Δ s_1 1 = 1`. The case
  `i = n - 1` used afterwards, with `t^{n-1}`, is correct (`aeval_ytup_hProd`).
-/

open MvPolynomial

noncomputable section

namespace KnopInterp

variable {K : Type*} [Field K]

/-! ## The setting -/

/-- The hypotheses on the parameters `q, t ∈ K` used throughout: `q, t ≠ 0`, `t ≠ 1`, and
`q^a t^b ≠ 1` for `a ≥ 1`, `b ≥ 0`. Knop (§2) assumes `q^a t^b ≠ 1` for `a, b ≥ 1`. -/
structure Generic (q t : K) : Prop where
  q_ne_zero : q ≠ 0
  t_ne_zero : t ≠ 0
  t_ne_one : t ≠ 1
  qt_ne_one : ∀ a b : ℕ, 0 < a → q ^ a * t ^ b ≠ 1

/-- `q = macQ`, `t = macT` in `ℚ(q,t)` satisfy `Generic`. -/
theorem generic_macQ_macT : Generic macQ macT where
  q_ne_zero := MacCongruence.ShiftedInterp.macQ_ne_zero
  t_ne_zero := MacCongruence.ShiftedInterp.macT_ne_zero
  t_ne_one := by
    have h := MacCongruence.ShiftedInterp.macQ_pow_mul_macT_pow_ne_one (a := 0) (j := 1)
      (Or.inr one_ne_zero)
    simpa using h
  qt_ne_one a b ha :=
    MacCongruence.ShiftedInterp.macQ_pow_mul_macT_pow_ne_one (Or.inl ha.ne')

/-! ## Compositions and the points `λ̄` -/

/-- `|λ| = Σ_i λ_i`. -/
def size {n : ℕ} (lam : Fin n → ℕ) : ℕ := ∑ i, lam i

/-- The exponent vector of the monomial `z^λ`. -/
def mono {n : ℕ} (lam : Fin n → ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm lam

@[simp] theorem mono_apply {n : ℕ} (lam : Fin n → ℕ) (i : Fin n) : mono lam i = lam i := rfl

/-- `k_i(λ) = #{j < i : λ_j ≥ λ_i} + #{j > i : λ_j > λ_i}` (Knop §2). -/
def kIdx {n : ℕ} (lam : Fin n → ℕ) (i : Fin n) : ℕ :=
  ∑ j, if (j < i ∧ lam i ≤ lam j) ∨ (i < j ∧ lam i < lam j) then 1 else 0

/-- Knop's point `λ̄`, `λ̄_i = q^{λ_i} t^{-k_i(λ)}` (Knop §2). -/
def bar (q t : K) {n : ℕ} (lam : Fin n → ℕ) : Fin n → K :=
  fun i => q ^ lam i * t ^ (-(kIdx lam i : ℤ))

/-- Every part of a composition is at most its size: `λ_i ≤ |λ|`. -/
theorem le_size {n : ℕ} (lam : Fin n → ℕ) (i : Fin n) : lam i ≤ size lam :=
  Finset.single_le_sum (f := lam) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem eq_zero_of_size_eq_zero {n : ℕ} {lam : Fin n → ℕ} (h : size lam = 0) : lam = 0 :=
  funext fun i => by have := le_size lam i; simp only [Pi.zero_apply]; omega

theorem kIdx_lt {n : ℕ} (lam : Fin n → ℕ) (i : Fin n) : kIdx lam i < n := by
  classical
  unfold kIdx
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [lt_irrefl, false_and, or_self, ite_false, zero_add]
  calc (∑ x ∈ Finset.univ.erase i,
        if (x < i ∧ lam i ≤ lam x) ∨ (i < x ∧ lam i < lam x) then 1 else 0)
      ≤ ∑ _x ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
    _ = n - 1 := by simp [Finset.card_erase_of_mem]
    _ < n := by have := i.pos; omega

theorem kIdx_last_le {n : ℕ} (lam : Fin (n + 1) → ℕ) : kIdx lam (Fin.last n) ≤ n :=
  Nat.lt_succ_iff.mp (kIdx_lt lam _)

/-- For `λ = (λ', 0)` with `n + 1` parts, the index `k` of the last part is `n`. -/
theorem kIdx_snoc_zero_last {n : ℕ} (lam' : Fin n → ℕ) :
    kIdx (Fin.snoc lam' 0 : Fin (n + 1) → ℕ) (Fin.last n) = n := by
  unfold kIdx
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_lt_last]

/-- For `λ = (λ', 0)` and `i < n`, `k_i(λ) = k_i(λ')`. -/
theorem kIdx_snoc_zero_castSucc {n : ℕ} (lam' : Fin n → ℕ) (i : Fin n) :
    kIdx (Fin.snoc lam' 0 : Fin (n + 1) → ℕ) i.castSucc = kIdx lam' i := by
  unfold kIdx
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_lt_last, not_lt.mpr (Fin.castSucc_lt_last i).le]

/-- The point of `(λ', 0)` is `(λ̄', t^{-n})` (in the `(n+1)`-variable numbering). -/
theorem bar_snoc_zero (q t : K) {n : ℕ} (lam' : Fin n → ℕ) :
    bar q t (Fin.snoc lam' 0 : Fin (n + 1) → ℕ) = Fin.snoc (bar q t lam') (t ^ (-(n : ℤ))) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [bar, kIdx_snoc_zero_last]
  · simp [bar, kIdx_snoc_zero_castSucc]

/-- If the last part `λ_n` of `λ` is `0`, then `λ = (λ_1, …, λ_{n-1}, 0)`. -/
theorem snoc_init_eq {n : ℕ} {lam : Fin (n + 1) → ℕ} (h : lam (Fin.last n) = 0) :
    (Fin.snoc (fun i => lam i.castSucc) 0 : Fin (n + 1) → ℕ) = lam := by
  rw [← h]
  exact Fin.snoc_init_self lam

/-- `|(λ', 0)| = |λ'|`. -/
theorem size_snoc_zero {n : ℕ} (lam' : Fin n → ℕ) :
    size (Fin.snoc lam' 0 : Fin (n + 1) → ℕ) = size lam' := by
  simp [size, Fin.sum_univ_castSucc]

/-! ## Lemma 2.1 -/

/-- `λ* = (λ_n - 1, λ_1, …, λ_{n-1})` (Knop, Lemma 2.1). -/
def star {n : ℕ} (lam : Fin (n + 1) → ℕ) : Fin (n + 1) → ℕ :=
  Fin.cons (lam (Fin.last n) - 1) (fun i => lam i.castSucc)

/-- The inverse of `λ ↦ λ*`: `μ ↦ (μ_2, …, μ_n, μ_1 + 1)`. -/
def unstar {n : ℕ} (mu : Fin (n + 1) → ℕ) : Fin (n + 1) → ℕ :=
  Fin.snoc (fun i => mu i.succ) (mu 0 + 1)

/-- The first part of `λ*` is `λ_n - 1`. -/
@[simp] theorem star_zero {n : ℕ} (lam : Fin (n + 1) → ℕ) : star lam 0 = lam (Fin.last n) - 1 :=
  rfl

/-- The part of `λ*` at the index `i + 1` is `λ_i` (indices from `0`). -/
@[simp] theorem star_succ {n : ℕ} (lam : Fin (n + 1) → ℕ) (i : Fin n) :
    star lam i.succ = lam i.castSucc := rfl

theorem star_unstar {n : ℕ} (mu : Fin (n + 1) → ℕ) : star (unstar mu) = mu := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [star, unstar]
  · simp [star, unstar]

theorem unstar_star {n : ℕ} {lam : Fin (n + 1) → ℕ} (h : lam (Fin.last n) ≠ 0) :
    unstar (star lam) = lam := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [star, unstar]; omega
  · simp [star, unstar]

theorem unstar_last {n : ℕ} (mu : Fin (n + 1) → ℕ) : unstar mu (Fin.last n) ≠ 0 := by
  simp [unstar]

/-- For `λ_n ≠ 0`, `|λ*| + 1 = |λ|`. -/
theorem size_star {n : ℕ} {lam : Fin (n + 1) → ℕ} (h : lam (Fin.last n) ≠ 0) :
    size (star lam) + 1 = size lam := by
  simp only [size, star]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (f := lam)]
  simp only [Fin.cons_zero, Fin.cons_succ]
  omega

theorem kIdx_star_zero {n : ℕ} {lam : Fin (n + 1) → ℕ} (h : lam (Fin.last n) ≠ 0) :
    kIdx (star lam) 0 = kIdx lam (Fin.last n) := by
  unfold kIdx
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [lt_irrefl, false_and, or_self, ite_false, zero_add, add_zero, Fin.not_lt_zero,
    Fin.succ_pos, true_and, star_zero, star_succ, Fin.castSucc_lt_last, not_lt.mpr le_rfl,
    false_or, Fin.last_le_iff, or_false]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : ¬ Fin.last n < j.castSucc := not_lt.mpr (Fin.castSucc_lt_last j).le
  simp only [this, false_and, or_false]
  by_cases h1 : lam (Fin.last n) ≤ lam j.castSucc
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1, if_neg (by omega)]

theorem kIdx_star_succ {n : ℕ} {lam : Fin (n + 1) → ℕ} (h : lam (Fin.last n) ≠ 0) (i : Fin n) :
    kIdx (star lam) i.succ = kIdx lam i.castSucc := by
  unfold kIdx
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.succ_pos, true_and, Fin.not_lt_zero, false_and, or_false, star_zero, star_succ,
    Fin.succ_lt_succ_iff, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last,
    not_lt.mpr (Fin.castSucc_lt_last i).le, false_and, false_or]
  rw [add_comm]
  congr 1
  by_cases h1 : lam i.castSucc < lam (Fin.last n)
  · rw [if_pos (by omega), if_pos h1]
  · rw [if_neg (by omega), if_neg h1]

/-- **Lemma 2.1** (Knop). For `λ_n ≠ 0`, `(λ*)‾ = (λ̄_n / q, λ̄_1, …, λ̄_{n-1})`. -/
theorem knop_q_alg_9603028v1_lem_2_1_bar_star (q t : K) (hq : q ≠ 0) {n : ℕ} {lam : Fin (n + 1) → ℕ}
    (h : lam (Fin.last n) ≠ 0) :
    bar q t (star lam) = Fin.cons (bar q t lam (Fin.last n) / q) (fun i => bar q t lam i.castSucc) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [bar, Fin.cons_zero, kIdx_star_zero h, star_zero]
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [ha, Nat.succ_sub_one, pow_succ, mul_right_comm (q ^ a) q, mul_div_cancel_right₀ _ hq]
  · simp only [bar, Fin.cons_succ, kIdx_star_succ h, star_succ]

/-! ## The operators `Δ` and `Φ` -/

/-- `Δ f(z_1, …, z_n) = f(z_n / q, z_1, …, z_{n-1})` (Knop §2, before Corollary 2.5). -/
def delta (q : K) (n : ℕ) : MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  aeval (Fin.cons (C q⁻¹ * X (Fin.last n)) (fun i => X i.castSucc))

/-- The constant `t^{-n+1}` of Knop, written `t^{-n}` in `n + 1` variables. -/
def cst (t : K) (n : ℕ) : K := t ^ (-(n : ℤ))

/-- `Φ = (z_n - t^{-n+1}) Δ` (Knop §2, before Corollary 2.5). -/
def phi (q t : K) (n : ℕ) :
    MvPolynomial (Fin (n + 1)) K →ₗ[K] MvPolynomial (Fin (n + 1)) K :=
  LinearMap.mulLeft K (X (Fin.last n) - C (cst t n)) ∘ₗ (delta q n).toLinearMap

/-- `Φ f = (z_n - t^{-n+1}) Δ f` (in `n + 1` variables, `(z_n - t^{-n}) Δ f`). -/
theorem phi_apply (q t : K) (n : ℕ) (f : MvPolynomial (Fin (n + 1)) K) :
    phi q t n f = (X (Fin.last n) - C (cst t n)) * delta q n f := rfl

theorem eval_delta (q : K) {n : ℕ} (x : Fin (n + 1) → K) (f : MvPolynomial (Fin (n + 1)) K) :
    eval x (delta q n f) = eval (Fin.cons (q⁻¹ * x (Fin.last n)) (fun i => x i.castSucc)) f := by
  rw [delta, MacCongruence.ShiftedInterp.eval_aeval_poly]
  refine congrArg (fun y => eval y f) (funext fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

/-- `(Δ f)(λ̄) = f((λ*)‾)` for `λ_n ≠ 0` (Lemma 2.1). -/
theorem eval_delta_bar (q t : K) (hq : q ≠ 0) {n : ℕ} {lam : Fin (n + 1) → ℕ}
    (h : lam (Fin.last n) ≠ 0) (f : MvPolynomial (Fin (n + 1)) K) :
    eval (bar q t lam) (delta q n f) = eval (bar q t (star lam)) f := by
  rw [eval_delta, knop_q_alg_9603028v1_lem_2_1_bar_star q t hq h, div_eq_mul_inv, mul_comm]

/-- `z_n - t^{-n+1}` vanishes at `λ̄` when `λ_n = 0`. -/
theorem bar_last_of_eq_zero (q t : K) {n : ℕ} {lam : Fin (n + 1) → ℕ}
    (h : lam (Fin.last n) = 0) : bar q t lam (Fin.last n) = cst t n := by
  rw [← snoc_init_eq h, bar_snoc_zero, Fin.snoc_last, cst]

/-- `λ̄_n ≠ t^{-n+1}` when `λ_n ≠ 0` (Knop, proof of Theorem 2.2). -/
theorem bar_last_sub_ne_zero {q t : K} (hg : Generic q t) {n : ℕ} {lam : Fin (n + 1) → ℕ}
    (h : lam (Fin.last n) ≠ 0) : bar q t lam (Fin.last n) - cst t n ≠ 0 := by
  intro h0
  have hk := kIdx_last_le lam
  set k := kIdx lam (Fin.last n)
  have e : bar q t lam (Fin.last n) * t ^ (n : ℤ) = q ^ lam (Fin.last n) * t ^ (n - k) := by
    rw [bar, mul_assoc, ← zpow_add₀ hg.t_ne_zero, ← zpow_natCast t (n - k)]
    congr 2
    push_cast [hk]
    ring
  have e2 : cst t n * t ^ (n : ℤ) = 1 := by
    rw [cst, ← zpow_add₀ hg.t_ne_zero, neg_add_cancel, zpow_zero]
  rw [sub_eq_zero] at h0
  rw [h0, e2] at e
  exact hg.qt_ne_one _ _ (Nat.pos_of_ne_zero h) e.symm

/-- For `q ≠ 0`, `(Φ f)(λ̄) = 0` if `λ_n = 0`, and `(Φ f)(λ̄) = (λ̄_n - t^{-n+1}) f((λ*)‾)` if
`λ_n ≠ 0`. -/
theorem eval_phi_bar (q t : K) (hq : q ≠ 0) {n : ℕ} (lam : Fin (n + 1) → ℕ)
    (f : MvPolynomial (Fin (n + 1)) K) :
    eval (bar q t lam) (phi q t n f) =
      if lam (Fin.last n) = 0 then 0
      else (bar q t lam (Fin.last n) - cst t n) * eval (bar q t (star lam)) f := by
  rw [phi_apply, eval_mul]
  split_ifs with h
  · simp [bar_last_of_eq_zero q t h]
  · rw [eval_delta_bar q t hq h]
    simp

theorem totalDegree_delta_le (q : K) {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K) :
    (delta q n f).totalDegree ≤ f.totalDegree := by
  refine MacCongruence.ShiftedInterp.totalDegree_aeval_le _ (fun i => ?_) f
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    refine (totalDegree_mul _ _).trans ?_
    simp
  · simp

/-- `z_i - c` has total degree at most `1`. -/
theorem totalDegree_X_sub_C_le {n : ℕ} (i : Fin n) (c : K) :
    (X i - C c : MvPolynomial (Fin n) K).totalDegree ≤ 1 :=
  (totalDegree_sub_C_le _ _).trans (by rw [totalDegree_X])

theorem totalDegree_phi_le (q t : K) {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K) :
    (phi q t n f).totalDegree ≤ f.totalDegree + 1 := by
  rw [phi_apply]
  refine (totalDegree_mul _ _).trans ?_
  have := totalDegree_X_sub_C_le (Fin.last n) (cst t n)
  have := totalDegree_delta_le q f
  omega

/-! ## Theorem 2.2: interpolation on `S(n, d)` -/

theorem eval_bar_rename_castSucc (q t : K) {n : ℕ} {lam : Fin (n + 1) → ℕ}
    (h : lam (Fin.last n) = 0) (g : MvPolynomial (Fin n) K) :
    eval (bar q t lam) (rename Fin.castSucc g) = eval (bar q t (fun i => lam i.castSucc)) g := by
  rw [eval_rename, ← snoc_init_eq h, bar_snoc_zero]
  refine congrArg (fun y => eval y g) (funext fun i => ?_)
  simp [Fin.snoc_castSucc]

/-- **Theorem 2.2** (Knop), existence. For every `v`, there is a polynomial of degree at most
`d` whose value at `λ̄` is `v λ` for every `λ ∈ ℕ^n` with `|λ| ≤ d`. Knop prescribes a map on the
set `S(n, d)` of these points. A function `v` on compositions is the same data, because the points
`λ̄` are pairwise distinct (`bar_injective`). Proved as Knop does, by induction on `n + d` with
`f = g(z') + (z_n - t^{-n+1}) Δ h`. -/
theorem knop_q_alg_9603028v1_thm_2_2_existence {q t : K} (hg : Generic q t) (n d : ℕ) (v : (Fin n → ℕ) → K) :
    ∃ f : MvPolynomial (Fin n) K, f.totalDegree ≤ d ∧
      ∀ lam : Fin n → ℕ, size lam ≤ d → eval (bar q t lam) f = v lam := by
  induction n generalizing d with
  | zero =>
    refine ⟨C (v Fin.elim0), by rw [totalDegree_C]; exact Nat.zero_le _, fun lam _ => ?_⟩
    rw [eval_C]
    congr 1
    funext i
    exact i.elim0
  | succ n ih =>
    induction d generalizing v with
    | zero =>
      obtain ⟨g, hgd, hgv⟩ := ih 0 (fun lam' => v (Fin.snoc lam' 0))
      refine ⟨rename Fin.castSucc g, (totalDegree_rename_le _ _).trans hgd, fun lam hlam => ?_⟩
      have h0 := eq_zero_of_size_eq_zero (Nat.le_zero.mp hlam)
      have hl : lam (Fin.last n) = 0 := by rw [h0]; rfl
      rw [eval_bar_rename_castSucc q t hl, hgv _ (by rw [← size_snoc_zero, snoc_init_eq hl]; exact hlam),
        snoc_init_eq hl]
    | succ d ihd =>
      obtain ⟨g, hgd, hgv⟩ := ih (d + 1) (fun lam' => v (Fin.snoc lam' 0))
      set G := rename Fin.castSucc g with hG
      obtain ⟨h, hhd, hhv⟩ := ihd (fun mu => (v (unstar mu) - eval (bar q t (unstar mu)) G) /
        (bar q t (unstar mu) (Fin.last n) - cst t n))
      refine ⟨G + (X (Fin.last n) - C (cst t n)) * delta q n h, ?_, fun lam hlam => ?_⟩
      · refine (totalDegree_add _ _).trans (max_le ((totalDegree_rename_le _ _).trans hgd) ?_)
        refine (totalDegree_mul _ _).trans ?_
        have := totalDegree_X_sub_C_le (Fin.last n) (cst t n)
        have := totalDegree_delta_le q h
        omega
      · rw [eval_add, eval_mul]
        by_cases hl : lam (Fin.last n) = 0
        · rw [hG, eval_bar_rename_castSucc q t hl,
            hgv _ (by rw [← size_snoc_zero, snoc_init_eq hl]; exact hlam), snoc_init_eq hl]
          simp [bar_last_of_eq_zero q t hl]
        · have hs := size_star hl
          rw [eval_delta_bar q t hg.q_ne_zero hl, hhv _ (by omega), unstar_star hl]
          have hne := bar_last_sub_ne_zero hg hl
          simp only [map_sub, eval_X, eval_C]
          field_simp
          ring

/-! ### Uniqueness, by counting -/

/-- The exponent vectors of total degree at most `d`. -/
def degSet (n d : ℕ) : Set (Fin n →₀ ℕ) := {m | (m.sum fun _ e => e) ≤ d}

theorem sum_eq_size {n : ℕ} (m : Fin n →₀ ℕ) : (m.sum fun _ e => e) = size ⇑m := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

theorem size_mono_sum {n : ℕ} (lam : Fin n → ℕ) : ((mono lam).sum fun _ e => e) = size lam := by
  rw [sum_eq_size]
  rfl

theorem degSet_finite (n d : ℕ) : (degSet n d).Finite := by
  refine (Set.finite_Iic (mono fun _ => d)).subset fun m hm => ?_
  rw [Set.mem_Iic]
  intro i
  have h1 : ((m.sum fun _ e => e)) ≤ d := hm
  rw [sum_eq_size] at h1
  have := le_size (⇑m) i
  simp only [mono_apply]
  omega

instance (n d : ℕ) : Finite (degSet n d) := (degSet_finite n d).to_subtype

instance (n d : ℕ) : FiniteDimensional K (restrictTotalDegree (Fin n) K d) :=
  Module.Finite.of_basis (basisRestrictSupport K (degSet n d))

/-- Evaluation at the points `λ̄`, `|λ| ≤ d`, on polynomials of degree at most `d`. -/
def evalMap (q t : K) (n d : ℕ) : restrictTotalDegree (Fin n) K d →ₗ[K] (degSet n d → K) :=
  LinearMap.pi fun m => (aeval (bar q t ⇑m.1)).toLinearMap.comp
    (restrictTotalDegree (Fin n) K d).subtype

/-- For generic `q`, `t`, evaluation at the points `λ̄`, `|λ| ≤ d`, on the polynomials of degree
at most `d` is surjective. -/
theorem evalMap_surjective {q t : K} (hg : Generic q t) (n d : ℕ) :
    Function.Surjective (evalMap q t n d) := by
  classical
  intro w
  obtain ⟨f, hfd, hfv⟩ := knop_q_alg_9603028v1_thm_2_2_existence hg n d
    (fun lam => if h : mono lam ∈ degSet n d then w ⟨mono lam, h⟩ else 0)
  refine ⟨⟨f, (mem_restrictTotalDegree _ _ _).mpr hfd⟩, funext fun m => ?_⟩
  have hm : size ⇑m.1 ≤ d := by rw [← sum_eq_size]; exact m.2
  have e : mono ⇑m.1 = m.1 := Finsupp.equivFunOnFinite.symm_apply_apply _
  show eval (bar q t ⇑m.1) f = w m
  rw [hfv _ hm, dif_pos (by rw [e]; exact m.2)]
  congr 1
  exact Subtype.ext e

theorem finrank_restrictTotalDegree (n d : ℕ) :
    Module.finrank K (restrictTotalDegree (Fin n) K d) = Nat.card (degSet n d) :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K (degSet n d))

/-- For generic `q`, `t`, evaluation at the points `λ̄`, `|λ| ≤ d`, on the polynomials of degree
at most `d` is injective. -/
theorem evalMap_injective {q t : K} (hg : Generic q t) (n d : ℕ) :
    Function.Injective (evalMap q t n d) := by
  have : Fintype (degSet n d) := Fintype.ofFinite _
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
    (evalMap_surjective hg n d)
  rw [finrank_restrictTotalDegree, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- **Theorem 2.2** (Knop), uniqueness. A polynomial of degree at most `d` that vanishes at `λ̄`
for every `λ ∈ ℕ^n` with `|λ| ≤ d` is `0`. Proved from the existence by counting dimensions, as
Knop does. -/
theorem knop_q_alg_9603028v1_thm_2_2_uniqueness {q t : K} (hg : Generic q t) {n d : ℕ}
    {f : MvPolynomial (Fin n) K} (hf : f.totalDegree ≤ d)
    (h : ∀ lam : Fin n → ℕ, size lam ≤ d → eval (bar q t lam) f = 0) : f = 0 := by
  have h1 := evalMap_injective hg n d (a₁ := ⟨f, (mem_restrictTotalDegree _ _ _).mpr hf⟩)
    (a₂ := 0) (by
      rw [map_zero]
      funext m
      have hm : size ⇑m.1 ≤ d := by rw [← sum_eq_size]; exact m.2
      simpa [evalMap] using h _ hm)
  exact congrArg Subtype.val h1

/-- **Theorem 2.2** (Knop). For every `v` there is a unique polynomial of degree at most `d`
whose value at `λ̄` is `v λ` for every `λ ∈ ℕ^n` with `|λ| ≤ d`. This is the printed statement,
with the data `v` as in `knop_q_alg_9603028v1_thm_2_2_existence`. It is proved from the existence
and the uniqueness parts. -/
theorem knop_q_alg_9603028v1_thm_2_2_interpolation {q t : K} (hg : Generic q t) (n d : ℕ) (v : (Fin n → ℕ) → K) :
    ∃! f : MvPolynomial (Fin n) K, f.totalDegree ≤ d ∧
      ∀ lam : Fin n → ℕ, size lam ≤ d → eval (bar q t lam) f = v lam := by
  obtain ⟨f, hf⟩ := knop_q_alg_9603028v1_thm_2_2_existence hg n d v
  refine ⟨f, hf, fun g hg' => ?_⟩
  rw [← sub_eq_zero]
  refine knop_q_alg_9603028v1_thm_2_2_uniqueness hg ((totalDegree_sub _ _).trans (max_le hg'.1 hf.1)) fun lam hl => ?_
  rw [map_sub, hg'.2 lam hl, hf.2 lam hl, sub_self]

/-- The points `λ̄`, `λ ∈ ℕ^n`, are pairwise distinct. -/
theorem bar_injective {q t : K} (hg : Generic q t) {n : ℕ} :
    Function.Injective (bar q t : (Fin n → ℕ) → Fin n → K) := by
  classical
  intro lam mu h
  by_contra hne
  obtain ⟨f, _, hf⟩ := knop_q_alg_9603028v1_thm_2_2_existence hg n (size lam + size mu)
    (fun nu => if nu = lam then 1 else 0)
  have h1 := hf lam (by omega)
  have h2 := hf mu (by omega)
  rw [h] at h1
  rw [h1, if_pos rfl, if_neg (Ne.symm hne)] at h2
  exact one_ne_zero h2

/-! ## Coefficients under the substitutions `Δ` and `z_n ↦ c` -/

/-- The value of `a p` at `x` is `a p(x)`. -/
theorem eval_smul' {σ : Type*} (x : σ → K) (a : K) (p : MvPolynomial σ K) :
    eval x (a • p) = a * eval x p := by
  rw [smul_eq_C_mul, eval_mul, eval_C]

theorem coeff_linear_eq_sum {σ τ : Type*} (φ : MvPolynomial σ K →ₗ[K] MvPolynomial τ K)
    (p : MvPolynomial σ K) (m : τ →₀ ℕ) :
    coeff m (φ p) = ∑ s ∈ p.support, coeff s p * coeff m (φ (monomial s 1)) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show monomial s (coeff s p) = coeff s p • monomial s (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul, smul_eq_mul]

/-- The exponent `(s_2, …, s_n, s_1)`: `Δ z^s = q^{-s_1} z^{rotExp s}`. -/
def rotExp {n : ℕ} (s : Fin (n + 1) →₀ ℕ) : Fin (n + 1) → ℕ := Fin.snoc (fun i => s i.succ) (s 0)

/-- `(m_n, m_1, …, m_{n-1})`. -/
def rotInv {n : ℕ} (m : Fin (n + 1) → ℕ) : Fin (n + 1) → ℕ :=
  Fin.cons (m (Fin.last n)) (fun i => m i.castSucc)

theorem delta_monomial (q : K) {n : ℕ} (s : Fin (n + 1) →₀ ℕ) :
    delta q n (monomial s 1) = monomial (mono (rotExp s)) (q⁻¹ ^ s 0) := by
  rw [delta, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_succ, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_castSucc]
  simp only [Fin.cons_zero, Fin.cons_succ, mono_apply, rotExp, Fin.snoc_castSucc, Fin.snoc_last,
    mul_pow, C_pow]
  ring

/-- `[z^m] Δ p = q^{-m_n} [z^{(m_n, m_1, …, m_{n-1})}] p`. -/
theorem coeff_delta (q : K) {n : ℕ} (m : Fin (n + 1) → ℕ) (p : MvPolynomial (Fin (n + 1)) K) :
    coeff (mono m) (delta q n p) = q⁻¹ ^ m (Fin.last n) * coeff (mono (rotInv m)) p := by
  classical
  have h := coeff_linear_eq_sum (delta q n).toLinearMap p (mono m)
  simp only [AlgHom.toLinearMap_apply] at h
  rw [h, Finset.sum_eq_single (mono (rotInv m))]
  · rw [delta_monomial, coeff_monomial, if_pos]
    · simp [rotInv, mul_comm]
    · ext j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [rotExp, rotInv]
  · intro s _ hs
    rw [delta_monomial, coeff_monomial, if_neg, mul_zero]
    intro h'
    apply hs
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · have := DFunLike.congr_fun h' (Fin.last n)
      simp only [mono_apply, rotExp, Fin.snoc_last] at this
      simp [rotInv, this]
    · have := DFunLike.congr_fun h' i.castSucc
      simp only [mono_apply, rotExp, Fin.snoc_castSucc] at this
      simp [rotInv, this]
  · intro hs
    rw [notMem_support_iff.mp hs, zero_mul]

/-- The restriction `f ↦ f(z_1, …, z_{n-1}, c)`. -/
def restr {n : ℕ} (c : K) : MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin n) K) X (C c))

/-- The value of `p(z_1, …, z_{n-1}, c)` at `x` is `p(x, c)`. -/
theorem eval_restr {n : ℕ} (c : K) (x : Fin n → K) (p : MvPolynomial (Fin (n + 1)) K) :
    eval x (restr c p) = eval (Fin.snoc (α := fun _ => K) x c) p := by
  rw [restr, MacCongruence.ShiftedInterp.eval_aeval_poly]
  refine congrArg (fun y => eval y p) (funext fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp

/-- The substitution `z_n ↦ c` does not raise the total degree. -/
theorem totalDegree_restr_le {n : ℕ} (c : K) (p : MvPolynomial (Fin (n + 1)) K) :
    (restr c p).totalDegree ≤ p.totalDegree := by
  refine MacCongruence.ShiftedInterp.totalDegree_aeval_le _ (fun i => ?_) p
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp

theorem restr_monomial {n : ℕ} (c : K) (s : Fin (n + 1) →₀ ℕ) :
    restr c (monomial s 1) = monomial (mono (fun i => s i.castSucc)) (c ^ s (Fin.last n)) := by
  rw [restr, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_castSucc, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mono_apply, C_pow]
  ring

/-- For `deg p ≤ |m'|`, `[z^{m'}] p(z', c) = [z^{(m', 0)}] p`. -/
theorem coeff_restr {n : ℕ} (c : K) (m' : Fin n → ℕ) {p : MvPolynomial (Fin (n + 1)) K}
    (hp : p.totalDegree ≤ size m') :
    coeff (mono m') (restr c p) = coeff (mono (Fin.snoc m' 0 : Fin (n + 1) → ℕ)) p := by
  classical
  have h := coeff_linear_eq_sum (restr c).toLinearMap p (mono m')
  simp only [AlgHom.toLinearMap_apply] at h
  rw [h, Finset.sum_eq_single (mono (Fin.snoc m' 0 : Fin (n + 1) → ℕ))]
  · rw [restr_monomial, coeff_monomial, if_pos]
    · simp
    · ext i
      simp
  · intro s hs hne
    rw [restr_monomial, coeff_monomial, if_neg, mul_zero]
    intro h'
    have hm' : (fun i => s i.castSucc) = m' :=
      funext fun i => by simpa using DFunLike.congr_fun h' i
    have hlast : s (Fin.last n) ≠ 0 := by
      intro h0
      apply hne
      ext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [h0]
      · simp [← hm']
    have hdeg := le_totalDegree hs
    rw [sum_eq_size] at hdeg
    have e : size ⇑s = size m' + s (Fin.last n) := by
      simp only [size, Fin.sum_univ_castSucc, ← hm']
    omega
  · intro hs
    rw [notMem_support_iff.mp hs, zero_mul]

theorem sum_support_mono {n : ℕ} (lam : Fin n → ℕ) :
    ∑ i ∈ (mono lam).support, (mono lam) i = size lam := by
  rw [← size_mono_sum]
  rfl

theorem coeff_eq_zero_of_totalDegree_lt_size {n : ℕ} {p : MvPolynomial (Fin n) K}
    {lam : Fin n → ℕ} (h : p.totalDegree < size lam) : coeff (mono lam) p = 0 :=
  coeff_eq_zero_of_totalDegree_lt (by rw [sum_support_mono]; exact h)

/-- For `λ_n ≠ 0` and `deg f < |λ|`, `[z^λ] Φ f = q^{-(λ_n - 1)} [z^{λ*}] f`. -/
theorem coeff_phi (q t : K) {n : ℕ} {lam : Fin (n + 1) → ℕ} (h : lam (Fin.last n) ≠ 0)
    {f : MvPolynomial (Fin (n + 1)) K} (hf : f.totalDegree < size lam) :
    coeff (mono lam) (phi q t n f) = q⁻¹ ^ (lam (Fin.last n) - 1) * coeff (mono (star lam)) f := by
  classical
  rw [phi_apply, sub_mul, coeff_sub, coeff_C_mul,
    coeff_eq_zero_of_totalDegree_lt_size ((totalDegree_delta_le q f).trans_lt hf), mul_zero,
    sub_zero, coeff_X_mul', if_pos (by simpa using h)]
  have e : mono lam - Finsupp.single (Fin.last n) 1 =
      mono (Function.update lam (Fin.last n) (lam (Fin.last n) - 1)) := by
    ext j
    by_cases hj : j = Fin.last n
    · subst hj
      simp
    · simp [Function.update_of_ne hj, Finsupp.single_apply, Ne.symm hj]
  rw [e, coeff_delta]
  congr 2
  · simp
  · congr 1
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [rotInv, star]
    · simp [rotInv, star, Function.update_of_ne (Fin.castSucc_lt_last i).ne]

/-! ## Theorem 2.4 (a): the polynomials `E_λ` -/

open Classical in
/-- The interpolation polynomial `F_λ` of degree at most `|λ|` with `F_λ(μ̄) = δ_{λμ}` for
`|μ| ≤ |λ|` (Theorem 2.2). -/
def interpF (q t : K) {n : ℕ} (lam : Fin n → ℕ) : MvPolynomial (Fin n) K :=
  if h : ∃ f : MvPolynomial (Fin n) K, f.totalDegree ≤ size lam ∧
      ∀ mu : Fin n → ℕ, size mu ≤ size lam → eval (bar q t mu) f = if mu = lam then 1 else 0
  then h.choose else 0

theorem interpF_spec {q t : K} (hg : Generic q t) {n : ℕ} (lam : Fin n → ℕ) :
    (interpF q t lam).totalDegree ≤ size lam ∧
      ∀ mu : Fin n → ℕ, size mu ≤ size lam →
        eval (bar q t mu) (interpF q t lam) = if mu = lam then 1 else 0 := by
  classical
  have h := knop_q_alg_9603028v1_thm_2_2_existence hg n (size lam) (fun mu => if mu = lam then 1 else 0)
  rw [interpF, dif_pos h]
  exact h.choose_spec

theorem interpF_unique {q t : K} (hg : Generic q t) {n : ℕ} {lam : Fin n → ℕ}
    {f : MvPolynomial (Fin n) K} (hf : f.totalDegree ≤ size lam)
    (hv : ∀ mu : Fin n → ℕ, size mu ≤ size lam →
      eval (bar q t mu) f = if mu = lam then 1 else 0) : f = interpF q t lam := by
  classical
  obtain ⟨F, _, hF⟩ := knop_q_alg_9603028v1_thm_2_2_interpolation hg n (size lam) (fun mu => if mu = lam then 1 else 0)
  rw [hF f ⟨hf, hv⟩, hF _ (interpF_spec hg lam)]

/-- `[z^λ] F_λ ≠ 0`: the content of Knop's proof of Theorem 2.4 (a), by induction on `n + |λ|`. -/
theorem coeff_interpF_ne_zero {q t : K} (hg : Generic q t) :
    ∀ (n : ℕ) (lam : Fin n → ℕ), coeff (mono lam) (interpF q t lam) ≠ 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro lam
    have h := (interpF_spec hg lam).2 lam le_rfl
    rw [if_pos rfl, eq_C_of_isEmpty (interpF q t lam), eval_C] at h
    rw [eq_C_of_isEmpty (interpF q t lam), Subsingleton.elim (mono lam) 0, coeff_C, if_pos rfl, h]
    exact one_ne_zero
  | succ n ih =>
    -- the case `λ_n = 0`: restrict to `z_n = t^{-n+1}`
    have hA : ∀ lam : Fin (n + 1) → ℕ, lam (Fin.last n) = 0 →
        coeff (mono lam) (interpF q t lam) ≠ 0 := by
      intro lam hl
      set lam' : Fin n → ℕ := fun i => lam i.castSucc
      have hsz : size lam' = size lam := by rw [← size_snoc_zero, snoc_init_eq hl]
      have hF := interpF_spec hg lam
      have hres : restr (cst t n) (interpF q t lam) = interpF q t lam' := by
        refine interpF_unique hg ((totalDegree_restr_le _ _).trans (hsz ▸ hF.1)) fun mu' hmu' => ?_
        rw [eval_restr, cst, ← bar_snoc_zero, hF.2 _ (by rw [size_snoc_zero]; omega)]
        congr 1
        refine propext ⟨fun h => ?_, fun h => ?_⟩
        · rw [← snoc_init_eq hl] at h
          simpa [Fin.init_snoc] using congrArg Fin.init h
        · rw [h, snoc_init_eq hl]
      have := ih lam'
      rwa [← hres, coeff_restr _ _ (hsz ▸ hF.1), snoc_init_eq hl] at this
    suffices hd : ∀ (d : ℕ) (lam : Fin (n + 1) → ℕ), size lam = d →
        coeff (mono lam) (interpF q t lam) ≠ 0 from fun lam => hd _ lam rfl
    intro d
    induction d with
    | zero =>
      intro lam hl
      exact hA lam (by rw [eq_zero_of_size_eq_zero hl]; rfl)
    | succ d ihd =>
      intro lam hl
      by_cases hlast : lam (Fin.last n) = 0
      · exact hA lam hlast
      -- the case `λ_n ≠ 0`: `F_λ` is a multiple of `Φ F_{λ*}`
      have hs := size_star hlast
      have hne := bar_last_sub_ne_zero hg hlast
      have hF := interpF_spec hg (star lam)
      have hdeg : (phi q t n (interpF q t (star lam))).totalDegree ≤ size lam :=
        (totalDegree_phi_le q t _).trans (by omega)
      have heq : (bar q t lam (Fin.last n) - cst t n)⁻¹ • phi q t n (interpF q t (star lam)) =
          interpF q t lam := by
        refine interpF_unique hg ((totalDegree_smul_le _ _).trans hdeg) fun mu hmu => ?_
        rw [eval_smul', eval_phi_bar q t hg.q_ne_zero]
        by_cases hm : mu (Fin.last n) = 0
        · rw [if_pos hm, mul_zero, if_neg]
          rintro rfl
          exact hlast hm
        · rw [if_neg hm]
          have hs' := size_star hm
          rw [hF.2 _ (by omega)]
          by_cases hml : mu = lam
          · subst hml
            rw [if_pos rfl, if_pos rfl, mul_one, inv_mul_cancel₀ hne]
          · rw [if_neg, if_neg hml, mul_zero, mul_zero]
            intro h'
            apply hml
            rw [← unstar_star hm, h', unstar_star hlast]
      rw [← heq, coeff_smul, smul_eq_mul, coeff_phi q t hlast (by have := hF.1; omega)]
      refine mul_ne_zero (inv_ne_zero hne) (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hg.q_ne_zero))
        (ihd _ (by omega)))

/-- Knop's `E_λ`: `F_λ` normalized so that `[z^λ] E_λ = 1` (Theorem 2.4 (a)). -/
def E (q t : K) {n : ℕ} (lam : Fin n → ℕ) : MvPolynomial (Fin n) K :=
  (coeff (mono lam) (interpF q t lam))⁻¹ • interpF q t lam

/-- For generic `q`, `t`, `E_λ` has total degree at most `|λ|` (Theorem 2.4 (a)). -/
theorem totalDegree_E_le {q t : K} (hg : Generic q t) {n : ℕ} (lam : Fin n → ℕ) :
    (E q t lam).totalDegree ≤ size lam :=
  (totalDegree_smul_le _ _).trans (interpF_spec hg lam).1

/-- For generic `q`, `t`, `E_λ(μ̄) = 0` for every `μ ≠ λ` with `|μ| ≤ |λ|` (Theorem 2.4 (a)). -/
theorem eval_E_eq_zero {q t : K} (hg : Generic q t) {n : ℕ} {lam mu : Fin n → ℕ}
    (hmu : size mu ≤ size lam) (hne : mu ≠ lam) : eval (bar q t mu) (E q t lam) = 0 := by
  rw [E, eval_smul', (interpF_spec hg lam).2 mu hmu, if_neg hne, mul_zero]

/-- For generic `q`, `t`, the coefficient of `z^λ` in `E_λ` is `1` (Theorem 2.4 (a)). -/
theorem coeff_E_self {q t : K} (hg : Generic q t) {n : ℕ} (lam : Fin n → ℕ) :
    coeff (mono lam) (E q t lam) = 1 := by
  rw [E, coeff_smul, smul_eq_mul, inv_mul_cancel₀ (coeff_interpF_ne_zero hg n lam)]

/-- For generic `q`, `t`, `E_λ(λ̄) ≠ 0`. -/
theorem eval_E_self_ne_zero {q t : K} (hg : Generic q t) {n : ℕ} (lam : Fin n → ℕ) :
    eval (bar q t lam) (E q t lam) ≠ 0 := by
  rw [E, eval_smul', (interpF_spec hg lam).2 lam le_rfl, if_pos rfl, mul_one]
  exact inv_ne_zero (coeff_interpF_ne_zero hg n lam)

/-- For generic `q`, `t`, `E_λ = E_λ(λ̄) F_λ`, where `F_λ` is the interpolation polynomial of
degree at most `|λ|` with `F_λ(μ̄) = δ_{λμ}` for `|μ| ≤ |λ|`. -/
theorem E_eq_smul_interpF {q t : K} (hg : Generic q t) {n : ℕ} (lam : Fin n → ℕ) :
    E q t lam = eval (bar q t lam) (E q t lam) • interpF q t lam := by
  rw [E, eval_smul', (interpF_spec hg lam).2 lam le_rfl, if_pos rfl, mul_one]

/-- A polynomial of degree at most `|λ|` that vanishes at `μ̄` for `|μ| ≤ |λ|`, `μ ≠ λ`, is a
multiple of `E_λ`. -/
theorem eq_smul_E {q t : K} (hg : Generic q t) {n : ℕ} {lam : Fin n → ℕ}
    {f : MvPolynomial (Fin n) K} (hf : f.totalDegree ≤ size lam)
    (hv : ∀ mu : Fin n → ℕ, size mu ≤ size lam → mu ≠ lam → eval (bar q t mu) f = 0) :
    f = (eval (bar q t lam) f / eval (bar q t lam) (E q t lam)) • E q t lam := by
  classical
  have hE := eval_E_self_ne_zero hg lam
  rw [← sub_eq_zero]
  refine knop_q_alg_9603028v1_thm_2_2_uniqueness hg ((totalDegree_sub _ _).trans
    (max_le hf ((totalDegree_smul_le _ _).trans (totalDegree_E_le hg lam)))) fun mu hmu => ?_
  rw [map_sub, eval_smul']
  by_cases hml : mu = lam
  · subst hml
    rw [div_mul_cancel₀ _ hE, sub_self]
  · rw [hv mu hmu hml, eval_E_eq_zero hg hmu hml, mul_zero, sub_zero]

/-- **Theorem 2.4 (a)** (Knop). A polynomial `f` of degree at most `|λ|` that vanishes at `μ̄` for
every `μ ≠ λ` with `|μ| ≤ |λ|` and has `[z^λ] f = 1` is `E_λ`. The printed statement does not
bound the degree, which its proof uses (`E_λ` comes from Theorem 2.2) and uniqueness needs. The
existence part is `totalDegree_E_le`, `eval_E_eq_zero` and `coeff_E_self`. -/
theorem knop_q_alg_9603028v1_thm_2_4_a_nonsym_interp_unique {q t : K} (hg : Generic q t) {n : ℕ} {lam : Fin n → ℕ}
    {f : MvPolynomial (Fin n) K} (hf : f.totalDegree ≤ size lam)
    (hv : ∀ mu : Fin n → ℕ, size mu ≤ size lam → mu ≠ lam → eval (bar q t mu) f = 0)
    (hc : coeff (mono lam) f = 1) : f = E q t lam := by
  have h := eq_smul_E hg hf hv
  rw [h, coeff_smul, coeff_E_self hg, smul_eq_mul, mul_one] at hc
  rw [h, hc, one_smul]

/-- **Corollary 2.5** (Knop), with its scalar. For `λ_n ≠ 0`, `E_λ = q^{λ_n - 1} Φ(E_{λ*})`.
Knop prints `E_λ = Φ(E_{λ*})`. With the normalization `[z^λ] E_λ = 1` of Theorem 2.4 the factor
`q^{λ_n - 1}` is needed: for `n = 1`, `E_{(1)} = z - 1`, `Φ(E_{(1)}) = (z - 1)(z/q - 1)`, and
`E_{(2)} = (z - 1)(z - q) = q Φ(E_{(1)})`. Knop's §5 uses the factor `q^{λ_m - 1}`. -/
theorem knop_q_alg_9603028v1_cor_2_5_e_eq_phi_e_star {q t : K} (hg : Generic q t) {n : ℕ} {lam : Fin (n + 1) → ℕ}
    (h : lam (Fin.last n) ≠ 0) :
    E q t lam = q ^ (lam (Fin.last n) - 1) • phi q t n (E q t (star lam)) := by
  have hs := size_star h
  have hdeg := totalDegree_E_le hg (star lam)
  symm
  refine knop_q_alg_9603028v1_thm_2_4_a_nonsym_interp_unique hg ((totalDegree_smul_le _ _).trans ((totalDegree_phi_le q t _).trans
    (by omega))) (fun mu hmu hne => ?_) ?_
  · rw [eval_smul', eval_phi_bar q t hg.q_ne_zero]
    split_ifs with hm
    · rw [mul_zero]
    · have hs' := size_star hm
      rw [eval_E_eq_zero hg (by omega), mul_zero, mul_zero]
      intro h'
      apply hne
      rw [← unstar_star hm, h', unstar_star h]
  · rw [coeff_smul, coeff_phi q t h (by omega), coeff_E_self hg, mul_one, smul_eq_mul, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero _ hg.q_ne_zero)]

/-! ### The `E_λ` form a basis -/

/-- **Corollary 2.6** (Knop), independence: for generic `q`, `t`, the polynomials `E_λ`,
`λ ∈ ℕ^n`, are linearly independent. -/
theorem knop_q_alg_9603028v1_cor_2_6_e_linear_independent {q t : K} (hg : Generic q t) (n : ℕ) :
    LinearIndependent K (fun lam : Fin n → ℕ => E q t lam) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hne
  push_neg at hne
  obtain ⟨i0, hi0s, hi0⟩ := hne
  have hT : (s.filter fun j => g j ≠ 0).Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨hi0s, hi0⟩⟩
  obtain ⟨i, hiT, hmin⟩ := Finset.exists_min_image _ size hT
  obtain ⟨hi_s, hi⟩ := Finset.mem_filter.mp hiT
  have h := congrArg (eval (bar q t i)) hsum
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h
  · rw [eval_smul'] at h
    exact mul_ne_zero hi (eval_E_self_ne_zero hg i) h
  · intro j hjs hji
    rw [eval_smul']
    by_cases hj : g j = 0
    · rw [hj, zero_mul]
    · rw [eval_E_eq_zero hg (hmin j (Finset.mem_filter.mpr ⟨hjs, hj⟩)) (Ne.symm hji), mul_zero]
  · intro h'
    exact absurd hi_s h'

/-- Every polynomial of degree at most `d` is a linear combination of the `E_λ`, `|λ| ≤ d`. -/
theorem mem_span_E {q t : K} (hg : Generic q t) {n d : ℕ} {f : MvPolynomial (Fin n) K}
    (hf : f.totalDegree ≤ d) :
    f ∈ Submodule.span K ((fun lam : Fin n → ℕ => E q t lam) '' {lam | size lam ≤ d}) := by
  classical
  have : Fintype (degSet n d) := Fintype.ofFinite _
  have : Nonempty (degSet n d) := ⟨⟨0, by simp [degSet]⟩⟩
  let v : degSet n d → restrictTotalDegree (Fin n) K d := fun m =>
    ⟨E q t ⇑m.1, (mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_E_le hg _).trans (by rw [← sum_eq_size]; exact m.2))⟩
  have hli : LinearIndependent K v := by
    refine LinearIndependent.of_comp (restrictTotalDegree (Fin n) K d).subtype ?_
    exact (knop_q_alg_9603028v1_cor_2_6_e_linear_independent hg n).comp (fun m : degSet n d => ⇑m.1)
      (fun a b h => Subtype.ext (DFunLike.coe_injective h))
  have hcard : Fintype.card (degSet n d) = Module.finrank K (restrictTotalDegree (Fin n) K d) := by
    rw [finrank_restrictTotalDegree, Nat.card_eq_fintype_card]
  have hspan := hli.span_eq_top_of_card_eq_finrank hcard
  have hmem : (⟨f, (mem_restrictTotalDegree _ _ _).mpr hf⟩ : restrictTotalDegree (Fin n) K d) ∈
      Submodule.span K (Set.range v) := by
    rw [hspan]
    exact Submodule.mem_top
  have h2 := Submodule.apply_mem_span_image_of_mem_span
    (restrictTotalDegree (Fin n) K d).subtype hmem
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
  exact ⟨⇑m.1, show size ⇑m.1 ≤ d by rw [← sum_eq_size]; exact m.2, rfl⟩

theorem span_E_eq_top {q t : K} (hg : Generic q t) (n : ℕ) :
    Submodule.span K (Set.range fun lam : Fin n → ℕ => E q t lam) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun f => Submodule.span_mono ?_ (mem_span_E hg le_rfl)
  rintro _ ⟨lam, _, rfl⟩
  exact ⟨lam, rfl⟩

/-- Two linear maps that agree on every `E_λ` are equal. -/
theorem linearMap_ext_E {q t : K} (hg : Generic q t) {n : ℕ} {M : Type*} [AddCommGroup M]
    [Module K M] {A B : MvPolynomial (Fin n) K →ₗ[K] M}
    (h : ∀ lam : Fin n → ℕ, A (E q t lam) = B (E q t lam)) : A = B :=
  LinearMap.ext_on_range (span_E_eq_top hg n) h

/-! ## Degrees of products -/

/-- For `h` homogeneous of degree `1` and `h, r ≠ 0`, `deg (h r) = deg r + 1`. -/
theorem totalDegree_mul_of_isHomogeneous_one {σ : Type*} {h r : MvPolynomial σ K}
    (hh : h.IsHomogeneous 1) (h0 : h ≠ 0) (r0 : r ≠ 0) :
    (h * r).totalDegree = r.totalDegree + 1 := by
  classical
  set D := r.totalDegree
  refine le_antisymm ((totalDegree_mul _ _).trans (by rw [hh.totalDegree h0, add_comm])) ?_
  have hcomp : homogeneousComponent (D + 1) (h * r) = h * homogeneousComponent D r := by
    conv_lhs => rw [← sum_homogeneousComponent r]
    rw [Finset.mul_sum, map_sum, Finset.sum_eq_single D]
    · rw [homogeneousComponent_of_mem (m := D + 1) (n := 1 + D)
        (hh.mul (homogeneousComponent_isHomogeneous D r)), if_pos (by omega)]
    · intro k _ hk
      rw [homogeneousComponent_of_mem (m := D + 1) (n := 1 + k)
        (hh.mul (homogeneousComponent_isHomogeneous k r)), if_neg (by omega)]
    · intro hD
      exact absurd (Finset.self_mem_range_succ D) hD
  have hrD : homogeneousComponent D r ≠ 0 := by
    obtain ⟨s, hs, hsD⟩ := Finset.exists_mem_eq_sup r.support
      (Finset.nonempty_of_ne_empty (by rwa [Ne, support_eq_empty])) (fun s => s.sum fun _ e => e)
    intro h'
    have := congrArg (coeff s) h'
    rw [coeff_homogeneousComponent, if_pos, coeff_zero] at this
    · exact (mem_support_iff.mp hs) this
    · rw [Finsupp.degree]
      exact hsD.symm
  by_contra hlt
  push_neg at hlt
  have := homogeneousComponent_eq_zero (φ := h * r) (n := D + 1) hlt
  rw [hcomp] at this
  exact mul_ne_zero h0 hrD this

/-! ## §3: Hecke operators -/

section Hecke

variable {n : ℕ}

/-- The simple reflection `s_i`, exchanging `z_i` and `z_{i+1}` (here `X i.castSucc` and
`X i.succ`, `i : Fin n`, in `n + 1` variables). -/
def sw (i : Fin n) : MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  rename (Equiv.swap i.castSucc i.succ)

theorem sw_sw (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) : sw i (sw i f) = f := by
  rw [sw, rename_rename]
  have : (⇑(Equiv.swap i.castSucc i.succ) ∘ ⇑(Equiv.swap i.castSucc i.succ)) = id :=
    funext fun x => Equiv.swap_apply_self _ _ _
  rw [this, rename_id_apply]

@[simp] theorem sw_X_castSucc (i : Fin n) :
    sw i (X i.castSucc : MvPolynomial (Fin (n + 1)) K) = X i.succ := by
  rw [sw, rename_X, Equiv.swap_apply_left]

@[simp] theorem sw_X_succ (i : Fin n) :
    sw i (X i.succ : MvPolynomial (Fin (n + 1)) K) = X i.castSucc := by
  rw [sw, rename_X, Equiv.swap_apply_right]

theorem eval_sw (i : Fin n) (x : Fin (n + 1) → K) (f : MvPolynomial (Fin (n + 1)) K) :
    eval x (sw i f) = eval (x ∘ Equiv.swap i.castSucc i.succ) f := by
  rw [sw, eval_rename]

theorem totalDegree_sw_le (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    (sw i f).totalDegree ≤ f.totalDegree :=
  totalDegree_rename_le _ _

/-- `z_i - z_{i+1} ≠ 0`. -/
theorem X_sub_X_ne_zero (i : Fin n) :
    (X i.castSucc - X i.succ : MvPolynomial (Fin (n + 1)) K) ≠ 0 :=
  sub_ne_zero.mpr fun h => (Fin.castSucc_lt_succ (i := i)).ne (X_injective h)

theorem X_sub_X_dvd_sub_rename_swap {σ : Type*} [DecidableEq σ] (a b : σ)
    (p : MvPolynomial σ K) : X a - X b ∣ p - rename (Equiv.swap a b) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p r hp hr =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hr
  | mul_X p k hp =>
    rw [map_mul, rename_X]
    have e : p * X k - rename (Equiv.swap a b) p * X (Equiv.swap a b k) =
        (p - rename (Equiv.swap a b) p) * X k +
          rename (Equiv.swap a b) p * (X k - X (Equiv.swap a b k)) := by ring
    rw [e]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    by_cases hka : k = a
    · subst hka
      rw [Equiv.swap_apply_left]
    · by_cases hkb : k = b
      · subst hkb
        rw [Equiv.swap_apply_right]
        exact ⟨-1, by ring⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hka hkb, sub_self]
        exact dvd_zero _

open Classical in
/-- Knop's divided difference `N_i = (1 - s_i)/(z_i - z_{i+1})` (§3), defined by
`(z_i - z_{i+1}) N_i f = f - s_i f`. -/
def ddiff (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) : MvPolynomial (Fin (n + 1)) K :=
  if h : ∃ r, f - sw i f = (X i.castSucc - X i.succ) * r then h.choose else 0

/-- `(z_i - z_{i+1}) N_i f = f - s_i f`. -/
theorem ddiff_spec (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    (X i.castSucc - X i.succ) * ddiff i f = f - sw i f := by
  classical
  have h : ∃ r, f - sw i f = (X i.castSucc - X i.succ) * r :=
    X_sub_X_dvd_sub_rename_swap i.castSucc i.succ f
  rw [ddiff, dif_pos h]
  exact h.choose_spec.symm

/-- If `(z_i - z_{i+1}) r = f - s_i f`, then `N_i f = r`. -/
theorem ddiff_eq {i : Fin n} {f r : MvPolynomial (Fin (n + 1)) K}
    (h : (X i.castSucc - X i.succ) * r = f - sw i f) : ddiff i f = r :=
  mul_left_cancel₀ (X_sub_X_ne_zero i) ((ddiff_spec i f).trans h.symm)

/-- `N_i` as a linear map. -/
def ddiffLin (i : Fin n) : Module.End K (MvPolynomial (Fin (n + 1)) K) where
  toFun := ddiff i
  map_add' f g := ddiff_eq (by rw [mul_add, ddiff_spec, ddiff_spec, map_add]; ring)
  map_smul' c f := ddiff_eq (by
    rw [RingHom.id_apply, mul_smul_comm, ddiff_spec, map_smul, smul_sub])

/-- The linear map `ddiffLin i` sends `f` to `N_i f`. -/
theorem ddiffLin_apply (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    ddiffLin i f = ddiff i f := rfl

theorem ddiff_add (i : Fin n) (f g : MvPolynomial (Fin (n + 1)) K) :
    ddiff i (f + g) = ddiff i f + ddiff i g := (ddiffLin i).map_add f g

theorem ddiff_sub (i : Fin n) (f g : MvPolynomial (Fin (n + 1)) K) :
    ddiff i (f - g) = ddiff i f - ddiff i g := (ddiffLin i).map_sub f g

theorem ddiff_smul (i : Fin n) (c : K) (f : MvPolynomial (Fin (n + 1)) K) :
    ddiff i (c • f) = c • ddiff i f := (ddiffLin i).map_smul c f

theorem ddiff_sw (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    ddiff i (sw i f) = -ddiff i f :=
  ddiff_eq (by rw [mul_neg, ddiff_spec, sw_sw]; ring)

theorem sw_ddiff (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    sw i (ddiff i f) = ddiff i f := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero i)
  have h := congrArg (sw i) (ddiff_spec i f)
  rw [map_mul, map_sub, sw_X_castSucc, sw_X_succ, map_sub, sw_sw] at h
  rw [ddiff_spec]
  linear_combination -h

theorem ddiff_ddiff (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    ddiff i (ddiff i f) = 0 :=
  ddiff_eq (by rw [sw_ddiff, mul_zero, sub_self])

theorem ddiff_X_castSucc_mul (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    ddiff i (X i.castSucc * f) = X i.castSucc * ddiff i f + sw i f :=
  ddiff_eq (by rw [map_mul, sw_X_castSucc]; linear_combination X i.castSucc * ddiff_spec i f)

theorem ddiff_X_succ_mul (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    ddiff i (X i.succ * f) = X i.succ * ddiff i f - sw i f :=
  ddiff_eq (by rw [map_mul, sw_X_succ]; linear_combination X i.succ * ddiff_spec i f)

theorem totalDegree_ddiff {i : Fin n} {f : MvPolynomial (Fin (n + 1)) K} (h : ddiff i f ≠ 0) :
    (ddiff i f).totalDegree + 1 ≤ f.totalDegree := by
  have hh : (X i.castSucc - X i.succ : MvPolynomial (Fin (n + 1)) K).IsHomogeneous 1 :=
    (isHomogeneous_X K _).sub (isHomogeneous_X K _)
  rw [← totalDegree_mul_of_isHomogeneous_one hh (X_sub_X_ne_zero i) h, ddiff_spec]
  exact (totalDegree_sub _ _).trans (max_le le_rfl (totalDegree_sw_le i f))

theorem totalDegree_X_mul_ddiff_le (i : Fin n) (j : Fin (n + 1))
    (f : MvPolynomial (Fin (n + 1)) K) : (X j * ddiff i f).totalDegree ≤ f.totalDegree := by
  by_cases h : ddiff i f = 0
  · rw [h, mul_zero, totalDegree_zero]
    exact Nat.zero_le _
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    have := totalDegree_ddiff h
    omega

/-- Knop's Hecke operator `H_i = t s_i - (1 - t) z_i N_i` (§3). -/
def hecke (t : K) (i : Fin n) : Module.End K (MvPolynomial (Fin (n + 1)) K) :=
  t • (sw i).toLinearMap - (1 - t) • (LinearMap.mulLeft K (X i.castSucc) ∘ₗ ddiffLin i)

/-- Knop's `H̄_i = s_i - (1 - t) z_{i+1} N_i` (§3). -/
def heckeBar (t : K) (i : Fin n) : Module.End K (MvPolynomial (Fin (n + 1)) K) :=
  (sw i).toLinearMap - (1 - t) • (LinearMap.mulLeft K (X i.succ) ∘ₗ ddiffLin i)

/-- `H_i f = t s_i f - (1 - t) z_i N_i f`. -/
theorem hecke_apply (t : K) (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    hecke t i f = t • sw i f - (1 - t) • (X i.castSucc * ddiff i f) := rfl

/-- `H̄_i f = s_i f - (1 - t) z_{i+1} N_i f`. -/
theorem heckeBar_apply (t : K) (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    heckeBar t i f = sw i f - (1 - t) • (X i.succ * ddiff i f) := rfl

/-- Knop §3, first expression for the Hecke operator: `H_i = s_i - (1 - t) N_i z_i`. -/
theorem hecke_apply' (t : K) (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    hecke t i f = sw i f - (1 - t) • ddiff i (X i.castSucc * f) := by
  rw [hecke_apply, ddiff_X_castSucc_mul]
  simp only [smul_eq_C_mul, C_sub, C_1]
  ring

/-- Knop §3, second expression for `H̄_i`: `H̄_i = t s_i - (1 - t) N_i z_{i+1}`. -/
theorem heckeBar_apply' (t : K) (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    heckeBar t i f = t • sw i f - (1 - t) • ddiff i (X i.succ * f) := by
  rw [heckeBar_apply, ddiff_X_succ_mul]
  simp only [smul_eq_C_mul, C_sub, C_1]
  ring

/-- `H_i - H̄_i = t - 1` (Knop §3). -/
theorem hecke_sub_heckeBar (t : K) (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    hecke t i f - heckeBar t i f = (t - 1) • f := by
  rw [hecke_apply, heckeBar_apply]
  simp only [smul_eq_C_mul, C_sub, C_1]
  linear_combination (-(1 - C t)) * ddiff_spec i f

theorem hecke_eq_heckeBar_add (t : K) (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    hecke t i f = heckeBar t i f + (t - 1) • f := by
  rw [← hecke_sub_heckeBar t i f]
  ring

/-- `H_i H̄_i = t` (Knop §3). -/
theorem hecke_heckeBar (t : K) (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    hecke t i (heckeBar t i f) = t • f := by
  have hN : ddiff i (heckeBar t i f) = -t • ddiff i f := by
    rw [heckeBar_apply, ddiff_sub, ddiff_smul, ddiff_sw, ddiff_X_succ_mul, ddiff_ddiff, sw_ddiff]
    simp only [smul_eq_C_mul, C_sub, C_1, C_neg]
    ring
  rw [hecke_apply, hN, heckeBar_apply, map_sub, map_smul, map_mul, sw_sw, sw_X_succ, sw_ddiff]
  simp only [smul_eq_C_mul, C_sub, C_1, C_neg]
  ring

/-- `H_i` satisfies `(x + 1)(x - t) = 0`, that is, `H_i² = (t - 1) H_i + t` (Knop §3). -/
theorem hecke_quadratic (t : K) (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    hecke t i (hecke t i f) = (t - 1) • hecke t i f + t • f := by
  have h1 := hecke_heckeBar t i f
  have h2 : heckeBar t i f = hecke t i f - (t - 1) • f := by rw [hecke_eq_heckeBar_add]; abel
  rw [h2, map_sub, map_smul] at h1
  rw [← sub_eq_zero, ← h1]
  abel

/-- `H_i z_{i+1} = z_i H̄_i` (Knop §3). -/
theorem hecke_X_succ_mul (t : K) (i : Fin n) (g : MvPolynomial (Fin (n + 1)) K) :
    hecke t i (X i.succ * g) = X i.castSucc * heckeBar t i g := by
  rw [hecke_apply, map_mul, sw_X_succ, ddiff_X_succ_mul, heckeBar_apply]
  simp only [smul_eq_C_mul, C_sub, C_1]
  ring

/-- `(z_i - z_{i+1}) H̄_i f = (z_i - t z_{i+1}) s_i f + (t - 1) z_{i+1} f`, the identity in the
proof of Knop's Lemma 3.1. -/
theorem X_sub_X_mul_heckeBar (t : K) (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    (X i.castSucc - X i.succ) * heckeBar t i f =
      (X i.castSucc - C t * X i.succ) * sw i f + C (t - 1) * X i.succ * f := by
  rw [heckeBar_apply]
  simp only [smul_eq_C_mul, C_sub, C_1]
  linear_combination (-(1 - C t) * X i.succ) * ddiff_spec i f

theorem totalDegree_hecke_le (t : K) (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    (hecke t i f).totalDegree ≤ f.totalDegree := by
  rw [hecke_apply]
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_smul_le _ _).trans
    (totalDegree_sw_le i f)) ((totalDegree_smul_le _ _).trans (totalDegree_X_mul_ddiff_le i _ f)))

theorem totalDegree_heckeBar_le (t : K) (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    (heckeBar t i f).totalDegree ≤ f.totalDegree := by
  rw [heckeBar_apply]
  refine (totalDegree_sub _ _).trans (max_le (totalDegree_sw_le i f)
    ((totalDegree_smul_le _ _).trans (totalDegree_X_mul_ddiff_le i _ f)))

/-! ### The indices `k_i` under `s_i` -/

/-- If `μ_i = μ_{i+1}`, then `k_{i+1}(μ) = k_i(μ) + 1`. -/
theorem kIdx_succ_of_eq {mu : Fin (n + 1) → ℕ} {i : Fin n} (h : mu i.castSucc = mu i.succ) :
    kIdx mu i.succ = kIdx mu i.castSucc + 1 := by
  classical
  unfold kIdx
  have key : ∀ j : Fin (n + 1),
      (if (j < i.succ ∧ mu i.succ ≤ mu j) ∨ (i.succ < j ∧ mu i.succ < mu j) then 1 else 0) =
        (if (j < i.castSucc ∧ mu i.castSucc ≤ mu j) ∨ (i.castSucc < j ∧ mu i.castSucc < mu j)
          then 1 else 0) + (if j = i.castSucc then 1 else 0) := by
    intro j
    rcases eq_or_ne j i.castSucc with rfl | hj1
    · simp [Fin.castSucc_lt_succ, h]
    rcases eq_or_ne j i.succ with rfl | hj2
    · simp [h, Fin.castSucc_lt_succ, not_lt.mpr (Fin.castSucc_lt_succ (i := i)).le, hj1]
    rw [if_neg hj1, add_zero]
    have hv1 : (j : ℕ) ≠ i := fun h' => hj1 (Fin.ext (by simpa using h'))
    have hv2 : (j : ℕ) ≠ i + 1 := fun h' => hj2 (Fin.ext (by simpa using h'))
    simp only [Fin.lt_def, Fin.coe_castSucc, Fin.val_succ]
    rw [h]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib]
  simp

/-- If `μ_b < μ_a`, then `k_a(μ) ≤ k_b(μ)`. -/
theorem kIdx_le_of_lt {m : ℕ} {mu : Fin m → ℕ} {a b : Fin m} (h : mu b < mu a) :
    kIdx mu a ≤ kIdx mu b := by
  unfold kIdx
  refine Finset.sum_le_sum fun j _ => ?_
  rcases eq_or_ne j b with rfl | hjb
  · rw [if_neg (by omega)]
    exact Nat.zero_le _
  · have : (j : ℕ) ≠ b := fun h' => hjb (Fin.ext h')
    simp only [Fin.lt_def]
    split_ifs <;> omega

theorem swap_lt_swap_iff (i : Fin n) {x y : Fin (n + 1)}
    (h : ¬ (x = i.castSucc ∧ y = i.succ)) (h' : ¬ (x = i.succ ∧ y = i.castSucc)) :
    Equiv.swap i.castSucc i.succ x < Equiv.swap i.castSucc i.succ y ↔ x < y := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  simp only [Fin.ext_iff, Fin.coe_castSucc, Fin.val_succ] at h h'
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;>
    simp only [Fin.lt_def, Fin.coe_castSucc, Fin.val_succ, Fin.ext_iff] at * <;> omega

/-- If `μ_i ≠ μ_{i+1}`, then `k_j(s_i μ) = k_{s_i j}(μ)`. -/
theorem kIdx_comp_swap {mu : Fin (n + 1) → ℕ} {i : Fin n} (h : mu i.castSucc ≠ mu i.succ)
    (j : Fin (n + 1)) :
    kIdx (mu ∘ Equiv.swap i.castSucc i.succ) j = kIdx mu (Equiv.swap i.castSucc i.succ j) := by
  set s := Equiv.swap i.castSucc i.succ with hs
  unfold kIdx
  rw [← Equiv.sum_comp s (fun l =>
    if (l < s j ∧ mu (s j) ≤ mu l) ∨ (s j < l ∧ mu (s j) < mu l) then 1 else 0)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Function.comp_apply]
  by_cases hp : (j = i.castSucc ∧ l = i.succ) ∨ (j = i.succ ∧ l = i.castSucc)
  · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [hs, Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.castSucc_lt_succ,
        not_lt.mpr (Fin.castSucc_lt_succ (i := i)).le, true_and, false_and, false_or, or_false]
      by_cases h1 : mu i.succ < mu i.castSucc
      · rw [if_pos h1, if_pos h1.le]
      · rw [if_neg h1, if_neg (by omega)]
    · simp only [hs, Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.castSucc_lt_succ,
        not_lt.mpr (Fin.castSucc_lt_succ (i := i)).le, true_and, false_and, false_or, or_false]
      by_cases h1 : mu i.castSucc < mu i.succ
      · rw [if_pos h1.le, if_pos h1]
      · rw [if_neg (by omega), if_neg h1]
  · push_neg at hp
    have e1 : s l < s j ↔ l < j :=
      swap_lt_swap_iff i (fun h' => hp.2 h'.2 h'.1) (fun h' => hp.1 h'.2 h'.1)
    have e2 : s j < s l ↔ j < l :=
      swap_lt_swap_iff i (fun h' => hp.1 h'.1 h'.2) (fun h' => hp.2 h'.1 h'.2)
    simp only [e1, e2]

/-- Permuting the parts of a composition does not change its size: `|μ ∘ σ| = |μ|`. -/
theorem size_comp_perm {m : ℕ} (mu : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    size (mu ∘ σ) = size mu :=
  Equiv.sum_comp σ mu

/-- If `μ_i ≠ μ_{i+1}`, then `(s_i μ)‾ = s_i μ̄`. -/
theorem bar_comp_swap (q t : K) {mu : Fin (n + 1) → ℕ} {i : Fin n}
    (h : mu i.castSucc ≠ mu i.succ) :
    bar q t (mu ∘ Equiv.swap i.castSucc i.succ) = bar q t mu ∘ Equiv.swap i.castSucc i.succ := by
  funext j
  simp only [bar, Function.comp_apply, kIdx_comp_swap h]

/-- If `μ_i = μ_{i+1}`, then `μ̄_i = t μ̄_{i+1}`. -/
theorem bar_castSucc_of_eq {q t : K} (ht : t ≠ 0) {mu : Fin (n + 1) → ℕ} {i : Fin n}
    (h : mu i.castSucc = mu i.succ) : bar q t mu i.castSucc = t * bar q t mu i.succ := by
  simp only [bar, kIdx_succ_of_eq h, h]
  rw [mul_left_comm, ← zpow_one_add₀ ht]
  congr 2
  push_cast
  ring

/-- For generic `q`, `t`, every coordinate `μ̄_j` of `μ̄` is nonzero. -/
theorem bar_ne_zero {q t : K} (hg : Generic q t) {m : ℕ} (mu : Fin m → ℕ) (j : Fin m) :
    bar q t mu j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hg.q_ne_zero) (zpow_ne_zero _ hg.t_ne_zero)

theorem qpow_tzpow_ne {q t : K} (hg : Generic q t) {A B ka kb : ℕ} (hAB : B < A)
    (hk : ka ≤ kb) : q ^ A * t ^ (-(ka : ℤ)) ≠ q ^ B * t ^ (-(kb : ℤ)) := by
  intro h
  have e1 : q ^ A = q ^ B * q ^ (A - B) := by rw [← pow_add]; congr 1; omega
  have e2 : t ^ (-(ka : ℤ)) = t ^ (-(kb : ℤ)) * t ^ (kb - ka) := by
    rw [← zpow_natCast, ← zpow_add₀ hg.t_ne_zero]
    congr 1
    push_cast [hk]
    ring
  rw [e1, e2] at h
  have hne : q ^ B * t ^ (-(kb : ℤ)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hg.q_ne_zero)
    (zpow_ne_zero _ hg.t_ne_zero)
  apply hg.qt_ne_one (A - B) (kb - ka) (by omega)
  apply mul_left_cancel₀ hne
  calc q ^ B * t ^ (-(kb : ℤ)) * (q ^ (A - B) * t ^ (kb - ka))
      = q ^ B * q ^ (A - B) * (t ^ (-(kb : ℤ)) * t ^ (kb - ka)) := by ring
    _ = q ^ B * t ^ (-(kb : ℤ)) := h
    _ = q ^ B * t ^ (-(kb : ℤ)) * 1 := by ring

/-- For generic `q`, `t` and every composition `μ`, the adjacent coordinates of `μ̄` differ:
`μ̄_i ≠ μ̄_{i+1}`. -/
theorem bar_castSucc_ne_succ {q t : K} (hg : Generic q t) (mu : Fin (n + 1) → ℕ) (i : Fin n) :
    bar q t mu i.castSucc ≠ bar q t mu i.succ := by
  rcases lt_trichotomy (mu i.castSucc) (mu i.succ) with h | h | h
  · exact fun h' => qpow_tzpow_ne hg h (kIdx_le_of_lt h) h'.symm
  · rw [bar_castSucc_of_eq hg.t_ne_zero h]
    intro h'
    have h2 : (t - 1) * bar q t mu i.succ = 0 := by rw [sub_mul, h', one_mul, sub_self]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hg.t_ne_one (sub_eq_zero.mp h3)
    · exact bar_ne_zero hg mu _ h3
  · exact qpow_tzpow_ne hg h (kIdx_le_of_lt h)

/-! ### Lemma 3.1 and its corollaries -/

theorem eval_heckeBar_bar (q t : K) (mu : Fin (n + 1) → ℕ) (i : Fin n)
    (f : MvPolynomial (Fin (n + 1)) K) :
    (bar q t mu i.castSucc - bar q t mu i.succ) * eval (bar q t mu) (heckeBar t i f) =
      (t - 1) * bar q t mu i.succ * eval (bar q t mu) f +
        (bar q t mu i.castSucc - t * bar q t mu i.succ) *
          eval (bar q t mu ∘ Equiv.swap i.castSucc i.succ) f := by
  have h := congrArg (eval (bar q t mu)) (X_sub_X_mul_heckeBar t i f)
  simp only [eval_mul, map_sub, eval_X, eval_C, map_add, eval_sw] at h
  rw [h]
  ring

/-- **Lemma 3.1** (Knop), for `H̄_i`. There are `a, b ∈ K` with
`(H̄_i f)(μ̄) = a f(μ̄) + b f((s_i μ)‾)` for every polynomial `f`. -/
theorem knop_q_alg_9603028v1_lem_3_1_hecke_bar_eval {q t : K} (hg : Generic q t) (mu : Fin (n + 1) → ℕ) (i : Fin n) :
    ∃ a b : K, ∀ f : MvPolynomial (Fin (n + 1)) K,
      eval (bar q t mu) (heckeBar t i f) =
        a * eval (bar q t mu) f + b * eval (bar q t (mu ∘ Equiv.swap i.castSucc i.succ)) f := by
  have hne := sub_ne_zero.mpr (bar_castSucc_ne_succ hg mu i)
  by_cases h : mu i.castSucc = mu i.succ
  · refine ⟨1, 0, fun f => ?_⟩
    have e := eval_heckeBar_bar q t mu i f
    rw [bar_castSucc_of_eq hg.t_ne_zero h, sub_self, zero_mul, add_zero] at e
    have ht1 : (t - 1) * bar q t mu i.succ ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hg.t_ne_one) (bar_ne_zero hg mu _)
    rw [show t * bar q t mu i.succ - bar q t mu i.succ = (t - 1) * bar q t mu i.succ by ring] at e
    rw [zero_mul, add_zero, one_mul]
    exact mul_left_cancel₀ ht1 e
  · refine ⟨(t - 1) * bar q t mu i.succ / (bar q t mu i.castSucc - bar q t mu i.succ),
      (bar q t mu i.castSucc - t * bar q t mu i.succ) /
        (bar q t mu i.castSucc - bar q t mu i.succ), fun f => ?_⟩
    have e := eval_heckeBar_bar q t mu i f
    rw [← bar_comp_swap q t h] at e
    field_simp
    rw [mul_comm, e]

/-- **Lemma 3.1** (Knop), for `H_i`. For generic `q`, `t`, there are `a, b ∈ K` with
`(H_i f)(μ̄) = a f(μ̄) + b f((s_i μ)‾)` for every polynomial `f`. -/
theorem knop_q_alg_9603028v1_lem_3_1_hecke_eval {q t : K} (hg : Generic q t) (mu : Fin (n + 1) → ℕ) (i : Fin n) :
    ∃ a b : K, ∀ f : MvPolynomial (Fin (n + 1)) K,
      eval (bar q t mu) (hecke t i f) =
        a * eval (bar q t mu) f + b * eval (bar q t (mu ∘ Equiv.swap i.castSucc i.succ)) f := by
  obtain ⟨a, b, h⟩ := knop_q_alg_9603028v1_lem_3_1_hecke_bar_eval hg mu i
  refine ⟨a + (t - 1), b, fun f => ?_⟩
  rw [hecke_eq_heckeBar_add, map_add, eval_smul', h]
  ring

/-- If `μ_i = μ_{i+1}`, then `(H̄_i f)(μ̄) = f(μ̄)`. -/
theorem eval_heckeBar_bar_of_eq {q t : K} (hg : Generic q t) {mu : Fin (n + 1) → ℕ} {i : Fin n}
    (h : mu i.castSucc = mu i.succ) (f : MvPolynomial (Fin (n + 1)) K) :
    eval (bar q t mu) (heckeBar t i f) = eval (bar q t mu) f := by
  have e := eval_heckeBar_bar q t mu i f
  rw [bar_castSucc_of_eq hg.t_ne_zero h, sub_self, zero_mul, add_zero,
    show t * bar q t mu i.succ - bar q t mu i.succ = (t - 1) * bar q t mu i.succ by ring] at e
  exact mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hg.t_ne_one) (bar_ne_zero hg mu _)) e

theorem eval_heckeBar_eq_zero {q t : K} (hg : Generic q t) {mu : Fin (n + 1) → ℕ} {i : Fin n}
    {f : MvPolynomial (Fin (n + 1)) K} (h1 : eval (bar q t mu) f = 0)
    (h2 : eval (bar q t (mu ∘ Equiv.swap i.castSucc i.succ)) f = 0) :
    eval (bar q t mu) (heckeBar t i f) = 0 := by
  obtain ⟨a, b, h⟩ := knop_q_alg_9603028v1_lem_3_1_hecke_bar_eval hg mu i
  rw [h, h1, h2, mul_zero, mul_zero, add_zero]

/-- For generic `q`, `t`: if `f` vanishes at `μ̄` and at `(s_i μ)‾`, then `H_i f` vanishes at
`μ̄`. -/
theorem eval_hecke_eq_zero {q t : K} (hg : Generic q t) {mu : Fin (n + 1) → ℕ} {i : Fin n}
    {f : MvPolynomial (Fin (n + 1)) K} (h1 : eval (bar q t mu) f = 0)
    (h2 : eval (bar q t (mu ∘ Equiv.swap i.castSucc i.succ)) f = 0) :
    eval (bar q t mu) (hecke t i f) = 0 := by
  obtain ⟨a, b, h⟩ := knop_q_alg_9603028v1_lem_3_1_hecke_eval hg mu i
  rw [h, h1, h2, mul_zero, mul_zero, add_zero]

/-- `μ` lies in the `S_n`-orbit `Wλ` of `λ`. -/
def InOrbit {m : ℕ} (lam mu : Fin m → ℕ) : Prop := ∃ σ : Equiv.Perm (Fin m), mu = lam ∘ σ

/-- If `μ` lies in the orbit of `λ`, so does `μ ∘ τ` for every permutation `τ`. -/
theorem InOrbit.comp_perm {m : ℕ} {lam mu : Fin m → ℕ} (h : InOrbit lam mu)
    (τ : Equiv.Perm (Fin m)) : InOrbit lam (mu ∘ τ) := by
  obtain ⟨σ, rfl⟩ := h
  exact ⟨σ * τ, rfl⟩

theorem inOrbit_comp_perm_iff {m : ℕ} {lam mu : Fin m → ℕ} (τ : Equiv.Perm (Fin m)) :
    InOrbit lam (mu ∘ τ) ↔ InOrbit lam mu := by
  refine ⟨fun h => ?_, fun h => h.comp_perm τ⟩
  have := h.comp_perm τ⁻¹
  rwa [Function.comp_assoc, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one,
    Function.comp_id] at this

open Classical in
/-- Knop's `𝒫_λ`: the polynomials of degree at most `|λ|` that vanish at `μ̄` for every `μ`
with `|μ| ≤ |λ|` and `μ ∉ Wλ` (§2, before Corollary 2.6). -/
def orbitSpace (q t : K) {m : ℕ} (lam : Fin m → ℕ) : Submodule K (MvPolynomial (Fin m) K) where
  carrier := {f | f.totalDegree ≤ size lam ∧
    ∀ mu : Fin m → ℕ, size mu ≤ size lam → ¬ InOrbit lam mu → eval (bar q t mu) f = 0}
  add_mem' {f g} hf hg := ⟨(totalDegree_add _ _).trans (max_le hf.1 hg.1),
    fun mu h1 h2 => by rw [map_add, hf.2 mu h1 h2, hg.2 mu h1 h2, add_zero]⟩
  zero_mem' := ⟨by rw [totalDegree_zero]; exact Nat.zero_le _, fun _ _ _ => map_zero _⟩
  smul_mem' c f hf := ⟨(totalDegree_smul_le _ _).trans hf.1,
    fun mu h1 h2 => by rw [eval_smul', hf.2 mu h1 h2, mul_zero]⟩

theorem hecke_mem_orbitSpace {q t : K} (hg : Generic q t) {lam : Fin (n + 1) → ℕ} (i : Fin n)
    {f : MvPolynomial (Fin (n + 1)) K} (hf : f ∈ orbitSpace q t lam) :
    hecke t i f ∈ orbitSpace q t lam :=
  ⟨(totalDegree_hecke_le t i f).trans hf.1, fun mu h1 h2 => eval_hecke_eq_zero hg (hf.2 mu h1 h2)
    (hf.2 _ (by rw [size_comp_perm]; exact h1) (by rwa [inOrbit_comp_perm_iff]))⟩

theorem heckeBar_mem_orbitSpace {q t : K} (hg : Generic q t) {lam : Fin (n + 1) → ℕ} (i : Fin n)
    {f : MvPolynomial (Fin (n + 1)) K} (hf : f ∈ orbitSpace q t lam) :
    heckeBar t i f ∈ orbitSpace q t lam :=
  ⟨(totalDegree_heckeBar_le t i f).trans hf.1, fun mu h1 h2 => eval_heckeBar_eq_zero hg
    (hf.2 mu h1 h2) (hf.2 _ (by rw [size_comp_perm]; exact h1) (by rwa [inOrbit_comp_perm_iff]))⟩

/-- The operators that map a submodule into itself. -/
def stabAlg (S : Submodule K (MvPolynomial (Fin (n + 1)) K)) :
    Subalgebra K (Module.End K (MvPolynomial (Fin (n + 1)) K)) where
  carrier := {A | ∀ f ∈ S, A f ∈ S}
  mul_mem' ha hb f hf := ha _ (hb f hf)
  add_mem' ha hb f hf := S.add_mem (ha f hf) (hb f hf)
  algebraMap_mem' c f hf := by
    rw [Module.algebraMap_end_apply]
    exact S.smul_mem c hf

/-- **Corollary 3.2** (Knop). The Hecke algebra `ℋ`, generated by the `H_i`, maps `𝒫_λ` into
itself. -/
theorem knop_q_alg_9603028v1_cor_3_2_hecke_preserves_orbit_space {q t : K} (hg : Generic q t) (lam : Fin (n + 1) → ℕ)
    {A : Module.End K (MvPolynomial (Fin (n + 1)) K)}
    (hA : A ∈ Algebra.adjoin K (Set.range (hecke t : Fin n → _)))
    {f : MvPolynomial (Fin (n + 1)) K} (hf : f ∈ orbitSpace q t lam) :
    A f ∈ orbitSpace q t lam := by
  have : Algebra.adjoin K (Set.range (hecke t : Fin n → _)) ≤ stabAlg (orbitSpace q t lam) :=
    Algebra.adjoin_le (by
      rintro _ ⟨i, rfl⟩ g hg'
      exact hecke_mem_orbitSpace hg i hg')
  exact this hA f hf

/-- `f` vanishes at `μ̄` for every `μ` with `|μ| < d`. -/
def VanishLT (q t : K) {m : ℕ} (f : MvPolynomial (Fin m) K) (d : ℕ) : Prop :=
  ∀ mu : Fin m → ℕ, size mu < d → eval (bar q t mu) f = 0

/-- For generic `q`, `t`: if `f` vanishes at `μ̄` for every `|μ| < d`, so does `H_i f`. -/
theorem VanishLT.hecke {q t : K} (hg : Generic q t) {f : MvPolynomial (Fin (n + 1)) K} {d : ℕ}
    (hf : VanishLT q t f d) (i : Fin n) : VanishLT q t (hecke t i f) d := fun mu hmu =>
  eval_hecke_eq_zero hg (hf mu hmu) (hf _ (by rw [size_comp_perm]; exact hmu))

/-- For generic `q`, `t`: if `f` vanishes at `μ̄` for every `|μ| < d`, so does `H̄_i f`. -/
theorem VanishLT.heckeBar {q t : K} (hg : Generic q t) {f : MvPolynomial (Fin (n + 1)) K}
    {d : ℕ} (hf : VanishLT q t f d) (i : Fin n) : VanishLT q t (heckeBar t i f) d := fun mu hmu =>
  eval_heckeBar_eq_zero hg (hf mu hmu) (hf _ (by rw [size_comp_perm]; exact hmu))

/-- For generic `q`, `t`: if `f` vanishes at `μ̄` for every `|μ| < d`, then `Φ f` vanishes at `μ̄`
for every `|μ| ≤ d`. -/
theorem VanishLT.phi {q t : K} (hg : Generic q t) {f : MvPolynomial (Fin (n + 1)) K} {d : ℕ}
    (hf : VanishLT q t f d) : VanishLT q t (phi q t n f) (d + 1) := fun mu hmu => by
  rw [eval_phi_bar q t hg.q_ne_zero]
  split_ifs with h
  · rfl
  · have := size_star h
    rw [hf _ (by omega), mul_zero]

/-- If `f` vanishes at `μ̄` for every `|μ| < d`, so does `z_j f`. -/
theorem VanishLT.X_mul {q t : K} {m : ℕ} {f : MvPolynomial (Fin m) K} {d : ℕ}
    (hf : VanishLT q t f d) (j : Fin m) : VanishLT q t (X j * f) d := fun mu hmu => by
  rw [eval_mul, hf mu hmu, mul_zero]

/-- The operators `A` such that `A f` vanishes at `μ̄` for every `|μ| < d` whenever `f` does, for
every `d`. -/
def presAlg (q t : K) (n : ℕ) : Subalgebra K (Module.End K (MvPolynomial (Fin (n + 1)) K)) where
  carrier := {A | ∀ (d : ℕ) (f : MvPolynomial (Fin (n + 1)) K), VanishLT q t f d →
    VanishLT q t (A f) d}
  mul_mem' ha hb d f hf := ha d _ (hb d f hf)
  add_mem' ha hb d f hf mu hmu := by
    rw [LinearMap.add_apply, map_add, ha d f hf mu hmu, hb d f hf mu hmu, add_zero]
  algebraMap_mem' c d f hf mu hmu := by
    rw [Module.algebraMap_end_apply, eval_smul', hf mu hmu, mul_zero]

/-- **Corollary 3.3** (Knop), first part, in the form used later. Let `A` be in the algebra
generated by the `H_i`, the multiplications by `z_j` and `Φ`. If `f` vanishes at `μ̄` for every
`|μ| < d`, so does `Af`. Knop's statement, that `Af(λ̄)` is a linear combination of the `f(μ̄)`
with `|μ| ≤ |λ|`, is equivalent to this for each `λ`, since the evaluations are finitely many
linear forms. -/
theorem knop_q_alg_9603028v1_cor_3_3_algebra_preserves_vanishing {q t : K} (hg : Generic q t)
    {A : Module.End K (MvPolynomial (Fin (n + 1)) K)}
    (hA : A ∈ Algebra.adjoin K (Set.range (hecke t : Fin n → _) ∪
      Set.range (fun j : Fin (n + 1) => LinearMap.mulLeft K (X j)) ∪ {phi q t n}))
    {d : ℕ} {f : MvPolynomial (Fin (n + 1)) K} (hf : VanishLT q t f d) :
    VanishLT q t (A f) d := by
  have : Algebra.adjoin K (Set.range (hecke t : Fin n → _) ∪
      Set.range (fun j : Fin (n + 1) => LinearMap.mulLeft K (X j)) ∪ {phi q t n}) ≤
      presAlg q t n := by
    refine Algebra.adjoin_le ?_
    rintro _ ((⟨i, rfl⟩ | ⟨j, rfl⟩) | h)
    · exact fun d f hf => hf.hecke hg i
    · exact fun d f hf => hf.X_mul j
    · rw [Set.mem_singleton_iff] at h
      subst h
      intro d f hf mu hmu
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact absurd hmu (Nat.not_lt_zero _)
      · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
        exact VanishLT.phi hg (show VanishLT q t f d' from fun mu hmu => hf mu (by omega)) mu hmu
  exact this hA d f hf

/-- **Corollary 3.3** (Knop), second part: for `A, B` in `presAlg q t n`, `A Φ B f` vanishes at
`μ̄` for every `|μ| ≤ d` whenever `f` vanishes at `μ̄` for every `|μ| < d`. Here `presAlg q t n` is
the algebra of the operators that map a polynomial vanishing at all `μ̄` with `|μ| < d` to one with
the same property, for every `d`. It contains the algebra of the first part, generated by the
`H_i`, the multiplications by `z_j` and `Φ`. -/
theorem knop_q_alg_9603028v1_cor_3_3_ideal_raises_vanishing {q t : K} (hg : Generic q t)
    {A B : Module.End K (MvPolynomial (Fin (n + 1)) K)} (hA : A ∈ presAlg q t n)
    (hB : B ∈ presAlg q t n) {d : ℕ} {f : MvPolynomial (Fin (n + 1)) K}
    (hf : VanishLT q t f d) : VanishLT q t ((A * phi q t n * B) f) (d + 1) :=
  hA (d + 1) _ ((hB d f hf).phi hg)

theorem hecke_mem_presAlg {q t : K} (hg : Generic q t) (i : Fin n) :
    hecke t i ∈ presAlg q t n := fun _ _ hf => hf.hecke hg i

theorem heckeBar_mem_presAlg {q t : K} (hg : Generic q t) (i : Fin n) :
    heckeBar t i ∈ presAlg q t n := fun _ _ hf => hf.heckeBar hg i

theorem comp_swap_eq_self {mu : Fin (n + 1) → ℕ} {i : Fin n} (h : mu i.castSucc = mu i.succ) :
    mu ∘ Equiv.swap i.castSucc i.succ = mu := by
  funext j
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

/-- **Corollary 3.4** (Knop). If `λ_i = λ_{i+1}`, then `H̄_i E_λ = E_λ` and `H_i E_λ = t E_λ`. -/
theorem knop_q_alg_9603028v1_cor_3_4_hecke_eigen_equal_parts {q t : K} (hg : Generic q t) {lam : Fin (n + 1) → ℕ} {i : Fin n}
    (h : lam i.castSucc = lam i.succ) :
    heckeBar t i (E q t lam) = E q t lam ∧ hecke t i (E q t lam) = t • E q t lam := by
  have hbar : heckeBar t i (E q t lam) = E q t lam := by
    have hv : ∀ mu : Fin (n + 1) → ℕ, size mu ≤ size lam → mu ≠ lam →
        eval (bar q t mu) (heckeBar t i (E q t lam)) = 0 := by
      intro mu hmu hne
      refine eval_heckeBar_eq_zero hg (eval_E_eq_zero hg hmu hne)
        (eval_E_eq_zero hg (by rw [size_comp_perm]; exact hmu) ?_)
      intro h'
      apply hne
      have := congrArg (· ∘ Equiv.swap i.castSucc i.succ) h'
      simp only [Function.comp_assoc] at this
      rwa [show (Equiv.swap i.castSucc i.succ ∘ Equiv.swap i.castSucc i.succ) = id from
        funext fun x => Equiv.swap_apply_self _ _ _, Function.comp_id,
        comp_swap_eq_self h] at this
    rw [eq_smul_E hg ((totalDegree_heckeBar_le t i _).trans (totalDegree_E_le hg lam)) hv,
      eval_heckeBar_bar_of_eq hg h, div_self (eval_E_self_ne_zero hg lam), one_smul]
  refine ⟨hbar, ?_⟩
  rw [hecke_eq_heckeBar_add, hbar]
  simp only [smul_eq_C_mul, C_sub, C_1]
  ring

end Hecke

/-! ## §3: the operators `ξ_i^{-1}` and `Ξ_i` -/

section Cherednik

/-- `H_j` for `j < n` and the identity for `j ≥ n`. -/
def heckeN (n : ℕ) (t : K) (j : ℕ) : Module.End K (MvPolynomial (Fin (n + 1)) K) :=
  if h : j < n then hecke t ⟨j, h⟩ else 1

/-- `H̄_j` for `j < n` and the identity for `j ≥ n`. -/
def heckeBarN (n : ℕ) (t : K) (j : ℕ) : Module.End K (MvPolynomial (Fin (n + 1)) K) :=
  if h : j < n then heckeBar t ⟨j, h⟩ else 1

/-- `H_a H_{a+1} ⋯ H_{b-1}` (indices numbered from `0`). -/
def hProd (n : ℕ) (t : K) (a b : ℕ) : Module.End K (MvPolynomial (Fin (n + 1)) K) :=
  ((List.range' a (b - a)).map (heckeN n t)).prod

/-- `H̄_a H̄_{a+1} ⋯ H̄_{b-1}` (indices numbered from `0`). -/
def hbProd (n : ℕ) (t : K) (a b : ℕ) : Module.End K (MvPolynomial (Fin (n + 1)) K) :=
  ((List.range' a (b - a)).map (heckeBarN n t)).prod

/-- `Y_a = H_a ⋯ H_{n-1} Φ H_0 ⋯ H_{a-1}`, Knop's `H_i ⋯ H_{n-1} Φ H_1 ⋯ H_{i-1}` for
`i = a + 1`, so that `Ξ_i = z_i^{-1} (1 + Y_a)`. -/
def Yop (q t : K) (n : ℕ) (a : Fin (n + 1)) : Module.End K (MvPolynomial (Fin (n + 1)) K) :=
  hProd n t a n * phi q t n * hProd n t 0 a

/-- Knop's Cherednik operator `ξ_i^{-1} = H̄_i ⋯ H̄_{n-1} Δ H_1 ⋯ H_{i-1}` (§3), for `i = a + 1`:
`H̄_a ⋯ H̄_{n-1} Δ H_0 ⋯ H_{a-1}` with indices numbered from `0`. -/
def xiInv (q t : K) (n : ℕ) (a : Fin (n + 1)) : Module.End K (MvPolynomial (Fin (n + 1)) K) :=
  hbProd n t a n * (delta q n).toLinearMap * hProd n t 0 a

variable {n : ℕ}

/-- For an index `i < n`, `heckeN n t i = H_i`. -/
theorem heckeN_of_lt (t : K) (i : Fin n) : heckeN n t i = hecke t i := by
  rw [heckeN, dif_pos i.isLt]

theorem hProd_self (t : K) (a : ℕ) : hProd n t a a = 1 := by
  simp [hProd]

theorem hProd_cons (t : K) {a b : ℕ} (h : a < b) :
    hProd n t a b = heckeN n t a * hProd n t (a + 1) b := by
  rw [hProd, hProd, show b - a = (b - (a + 1)) + 1 by omega, List.range'_succ]
  simp

theorem hProd_snoc (t : K) {a b : ℕ} (h : a ≤ b) :
    hProd n t a (b + 1) = hProd n t a b * heckeN n t b := by
  rw [hProd, hProd, show b + 1 - a = (b - a) + 1 by omega, List.range'_1_concat]
  simp [show a + (b - a) = b by omega]

theorem totalDegree_listProd_le (t : K) (l : List ℕ) (f : MvPolynomial (Fin (n + 1)) K) :
    ((l.map (heckeN n t)).prod f).totalDegree ≤ f.totalDegree := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    refine le_trans ?_ ih
    unfold heckeN
    split_ifs
    · exact totalDegree_hecke_le t _ _
    · exact le_rfl

theorem totalDegree_hProd_le (t : K) (a b : ℕ) (f : MvPolynomial (Fin (n + 1)) K) :
    (hProd n t a b f).totalDegree ≤ f.totalDegree :=
  totalDegree_listProd_le t _ f

/-- For generic `q`, `t` and a list `(j_1, …, j_k)`: if `f` vanishes at `μ̄` for every `|μ| < d`,
so does `heckeN j_1 ⋯ heckeN j_k f`. -/
theorem VanishLT.listProd {q t : K} (hg : Generic q t) (l : List ℕ)
    {f : MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hf : VanishLT q t f d) :
    VanishLT q t ((l.map (heckeN n t)).prod f) d := by
  induction l with
  | nil => simpa using hf
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    unfold heckeN
    split_ifs
    · exact ih.hecke hg _
    · exact ih

/-- For generic `q`, `t`: if `f` vanishes at `μ̄` for every `|μ| < d`, so does
`H_a H_{a+1} ⋯ H_{b-1} f`. -/
theorem VanishLT.hProd {q t : K} (hg : Generic q t) (a b : ℕ)
    {f : MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hf : VanishLT q t f d) :
    VanishLT q t (hProd n t a b f) d :=
  hf.listProd hg _

/-- `Y_a f = H_a ⋯ H_{n-1} Φ H_0 ⋯ H_{a-1} f`. -/
theorem Yop_apply (q t : K) (a : Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) K) :
    Yop q t n a f = hProd n t a n (phi q t n (hProd n t 0 a f)) := rfl

theorem totalDegree_Yop_le (q t : K) (a : Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) K) :
    (Yop q t n a f).totalDegree ≤ f.totalDegree + 1 := by
  rw [Yop_apply]
  refine (totalDegree_hProd_le t _ _ _).trans ((totalDegree_phi_le q t _).trans ?_)
  have := totalDegree_hProd_le t 0 a f
  omega

/-- For generic `q`, `t`: if `f` vanishes at `μ̄` for every `|μ| < d`, then `Y_a f` vanishes at `μ̄`
for every `|μ| ≤ d`. -/
theorem VanishLT.Yop {q t : K} (hg : Generic q t) (a : Fin (n + 1))
    {f : MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hf : VanishLT q t f d) :
    VanishLT q t (Yop q t n a f) (d + 1) :=
  ((hf.hProd hg 0 a).phi hg).hProd hg a n

/-- `Y_n = (z_n - t^{-n+1}) ξ_n^{-1}`. -/
theorem Yop_last (q t : K) (f : MvPolynomial (Fin (n + 1)) K) :
    Yop q t n (Fin.last n) f = (X (Fin.last n) - C (cst t n)) * xiInv q t n (Fin.last n) f := by
  simp [Yop, xiInv, hProd_self, hbProd, phi_apply]

/-- `H_i Y_{i+1} H̄_i = t Y_i`. -/
theorem hecke_Yop_heckeBar (q t : K) (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    hecke t i (Yop q t n i.succ (heckeBar t i f)) = t • Yop q t n i.castSucc f := by
  have h1 : hProd n t 0 (i + 1) (heckeBar t i f) = t • hProd n t 0 i f := by
    rw [hProd_snoc t (Nat.zero_le _), Module.End.mul_apply, heckeN_of_lt, hecke_heckeBar, map_smul]
  have h2 : ∀ g, hecke t i (hProd n t (i + 1) n g) = hProd n t i n g := by
    intro g
    rw [hProd_cons t i.isLt, Module.End.mul_apply, heckeN_of_lt]
  rw [Yop_apply, Yop_apply, Fin.val_succ, Fin.coe_castSucc, h1, map_smul, map_smul, map_smul, h2]

/-! ### Lemma 3.5 -/

/-- The substitution `z_j ↦ c`. -/
def subst1 {m : ℕ} (j : Fin m) (c : K) : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K :=
  aeval (Function.update X j (C c))

theorem X_sub_C_dvd_sub_subst1 {m : ℕ} (j : Fin m) (c : K) (p : MvPolynomial (Fin m) K) :
    X j - C c ∣ p - subst1 j c p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [subst1]
  | add p r hp hr =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hr
  | mul_X p k hp =>
    rw [map_mul, subst1, aeval_X, ← subst1]
    have e : p * X k - subst1 j c p * Function.update X j (C c) k =
        (p - subst1 j c p) * X k + subst1 j c p * (X k - Function.update X j (C c) k) := by ring
    rw [e]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    by_cases hk : k = j
    · subst hk
      rw [Function.update_self]
    · rw [Function.update_of_ne hk, sub_self]
      exact dvd_zero _

theorem X_dvd_of_subst1_eq_zero {m : ℕ} {j : Fin m} {p : MvPolynomial (Fin m) K}
    (h : subst1 j 0 p = 0) : X j ∣ p := by
  have := X_sub_C_dvd_sub_subst1 j 0 p
  rwa [h, sub_zero, C_0, sub_zero] at this

/-- The tuple with `X k` at `k < j`, `0` at `j`, and `X (k - 1)` at `k > j`. -/
def ytup (n j : ℕ) (k : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) K :=
  if (k : ℕ) < j then X k else if (k : ℕ) = j then 0 else X ⟨k - 1, by omega⟩

theorem ytup_comp_swap (i : Fin n) :
    (ytup n i : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) ∘ Equiv.swap i.castSucc i.succ =
      ytup n (i + 1) := by
  funext k
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1
    simp only [ytup, Fin.val_succ, Fin.coe_castSucc]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 1
  · subst h2
    simp [ytup]
  · have h1' : (k : ℕ) ≠ i := fun h' => h1 (Fin.ext (by simpa using h'))
    have h2' : (k : ℕ) ≠ i + 1 := fun h' => h2 (Fin.ext (by simpa using h'))
    simp only [ytup]
    split_ifs <;> first | rfl | omega

theorem aeval_hecke_of_eq_zero (t : K) (i : Fin n)
    {y : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K} (hy : y i.castSucc = 0)
    (g : MvPolynomial (Fin (n + 1)) K) :
    aeval y (hecke t i g) = t • aeval (y ∘ Equiv.swap i.castSucc i.succ) g := by
  rw [hecke_apply, map_sub, map_smul, map_smul, map_mul, aeval_X, hy, zero_mul, smul_zero,
    sub_zero, sw, aeval_rename]

/-- For `j + m = n`, substituting `ytup n j` (`z_k ↦ z_k` for `k < j`, `z_j ↦ 0` and
`z_k ↦ z_{k-1}` for `k > j`) into `H_j ⋯ H_{n-1} f` gives `t^m` times `f` with `z_n ↦ 0`
(the substitution `ytup n n`). Since `Δ g` with `z_n ↦ 0` is `g` under `ytup n 0`
(`subst1_delta`), the case `j = 0` gives `Δ H_0 ⋯ H_{n-1} f ≡ t^n f (mod z_n)`, which is used in
`X_last_dvd_xiInv_sub`. In Knop's numbering (`n + 1` variables, `H_1, …, H_n`) this is the
congruence in the proof of Lemma 3.5 for `i = n` with the factor `t^n`. -/
theorem aeval_ytup_hProd (t : K) (f : MvPolynomial (Fin (n + 1)) K) :
    ∀ m j : ℕ, j + m = n →
      aeval (ytup (K := K) n j) (hProd n t j n f) = t ^ m • aeval (ytup (K := K) n n) f := by
  intro m
  induction m with
  | zero =>
    intro j hj
    rw [add_zero] at hj
    subst hj
    rw [hProd_self, pow_zero, one_smul, Module.End.one_apply]
  | succ m ih =>
    intro j hj
    rw [hProd_cons t (by omega), Module.End.mul_apply]
    have hjn : j < n := by omega
    rw [show heckeN n t j = hecke t ⟨j, hjn⟩ from heckeN_of_lt t ⟨j, hjn⟩,
      aeval_hecke_of_eq_zero t ⟨j, hjn⟩ (by simp [ytup])]
    rw [show (ytup n j : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) ∘
        Equiv.swap (⟨j, hjn⟩ : Fin n).castSucc (⟨j, hjn⟩ : Fin n).succ = ytup n (j + 1) from
        ytup_comp_swap ⟨j, hjn⟩, ih (j + 1) (by omega), smul_smul, pow_succ, mul_comm]

theorem subst1_delta (q : K) (g : MvPolynomial (Fin (n + 1)) K) :
    subst1 (Fin.last n) 0 (delta q n g) = aeval (ytup n 0) g := by
  rw [subst1, delta, MacCongruence.ShiftedInterp.aeval_aeval_poly]
  refine congrArg (fun y => aeval y g) (funext fun i => ?_)
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [ytup]
  · simp only [Fin.cons_succ, aeval_X, ytup, Fin.val_succ]
    rw [Function.update_of_ne (Fin.castSucc_lt_last k).ne, if_neg (by omega), if_neg (by omega)]
    rfl

theorem aeval_ytup_last : (aeval (ytup n n) : MvPolynomial (Fin (n + 1)) K →ₐ[K] _) =
    subst1 (Fin.last n) 0 := by
  rw [subst1, C_0]
  congr 1
  funext k
  by_cases hk : k = Fin.last n
  · subst hk
    simp [ytup]
  · rw [Function.update_of_ne hk, ytup, if_pos]
    exact Fin.val_lt_last hk

/-- Knop's claim in the proof of Lemma 3.5: `ξ_n^{-1} f ≡ t^{n-1} f mod z_n` (here
`t^n` in `n + 1` variables). -/
theorem X_last_dvd_xiInv_sub (q t : K) (f : MvPolynomial (Fin (n + 1)) K) :
    X (Fin.last n) ∣ xiInv q t n (Fin.last n) f - t ^ n • f := by
  refine X_dvd_of_subst1_eq_zero ?_
  have h := aeval_ytup_hProd t f n 0 (zero_add n)
  rw [aeval_ytup_last] at h
  simp only [xiInv, Fin.val_last, hbProd, Nat.sub_self, List.range'_zero, List.map_nil,
    List.prod_nil, one_mul, Module.End.mul_apply, AlgHom.toLinearMap_apply]
  rw [map_sub, subst1_delta, h, map_smul, sub_self]

theorem X_last_dvd_add_Yop {q t : K} (hg : Generic q t) (f : MvPolynomial (Fin (n + 1)) K) :
    X (Fin.last n) ∣ f + Yop q t n (Fin.last n) f := by
  obtain ⟨r, hr⟩ := X_last_dvd_xiInv_sub q t f
  rw [Yop_last, sub_eq_iff_eq_add.mp hr]
  have hc : C (cst t n) * C (t ^ n) = (1 : MvPolynomial (Fin (n + 1)) K) := by
    rw [← C_mul, cst, ← zpow_natCast, ← zpow_add₀ hg.t_ne_zero, neg_add_cancel, zpow_zero, C_1]
  refine ⟨(X (Fin.last n) - C (cst t n)) * r + C (t ^ n) * f, ?_⟩
  rw [smul_eq_C_mul]
  linear_combination (-f) * hc

/-- **Lemma 3.5** (Knop). `z_i` divides `f + H_i ⋯ H_{n-1} Φ H_1 ⋯ H_{i-1} f` for every
polynomial `f`, so that `Ξ_i` maps polynomials to polynomials. -/
theorem knop_q_alg_9603028v1_lem_3_5_xi_polynomial {q t : K} (hg : Generic q t) (a : Fin (n + 1))
    (f : MvPolynomial (Fin (n + 1)) K) : X a ∣ f + Yop q t n a f := by
  suffices h : ∀ m : ℕ, ∀ a : Fin (n + 1), (a : ℕ) + m = n →
      ∀ f : MvPolynomial (Fin (n + 1)) K, X a ∣ f + Yop q t n a f from
    h (n - a) a (by have := a.isLt; omega) f
  intro m
  induction m with
  | zero =>
    intro a ha f
    have : a = Fin.last n := Fin.ext (by simpa using ha)
    subst this
    exact X_last_dvd_add_Yop hg f
  | succ m ih =>
    intro a ha f
    obtain ⟨i, rfl⟩ : ∃ i : Fin n, a = i.castSucc := ⟨⟨a, by omega⟩, Fin.ext rfl⟩
    obtain ⟨r, hr⟩ := ih i.succ (by simp at ha ⊢; omega) (heckeBar t i f)
    have e : f + Yop q t n i.castSucc f =
        t⁻¹ • hecke t i (heckeBar t i f + Yop q t n i.succ (heckeBar t i f)) := by
      rw [map_add, hecke_heckeBar, hecke_Yop_heckeBar, ← smul_add, smul_smul,
        inv_mul_cancel₀ hg.t_ne_zero, one_smul]
    rw [e, hr, hecke_X_succ_mul, smul_eq_C_mul, mul_left_comm]
    exact dvd_mul_right _ _

open Classical in
/-- Knop's operator `Ξ_i = z_i^{-1} + z_i^{-1} H_i ⋯ H_{n-1} Φ H_1 ⋯ H_{i-1}` (§3), on
polynomials, defined by `z_i Ξ_i f = f + H_i ⋯ H_{n-1} Φ H_1 ⋯ H_{i-1} f` (Lemma 3.5). -/
def Xi (q t : K) (n : ℕ) (a : Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) K) :
    MvPolynomial (Fin (n + 1)) K :=
  if h : ∃ r, f + Yop q t n a f = X a * r then h.choose else 0

/-- For generic `q`, `t`, `z_a Ξ f = f + Y_a f` for `Ξ = Xi q t n a`, Knop's `Ξ_{a+1}` (§3,
definition of `Ξ_i`). -/
theorem X_mul_Xi {q t : K} (hg : Generic q t) (a : Fin (n + 1))
    (f : MvPolynomial (Fin (n + 1)) K) : X a * Xi q t n a f = f + Yop q t n a f := by
  classical
  have h : ∃ r, f + Yop q t n a f = X a * r := knop_q_alg_9603028v1_lem_3_5_xi_polynomial hg a f
  rw [Xi, dif_pos h]
  exact h.choose_spec.symm

theorem Xi_eq {q t : K} (hg : Generic q t) {a : Fin (n + 1)}
    {f r : MvPolynomial (Fin (n + 1)) K} (h : X a * r = f + Yop q t n a f) :
    Xi q t n a f = r :=
  mul_left_cancel₀ (X_ne_zero a) ((X_mul_Xi hg a f).trans h.symm)

/-- `Ξ_i` as a linear map. -/
def XiLin {q t : K} (hg : Generic q t) (n : ℕ) (a : Fin (n + 1)) :
    Module.End K (MvPolynomial (Fin (n + 1)) K) where
  toFun := Xi q t n a
  map_add' f g := Xi_eq hg (by rw [mul_add, X_mul_Xi hg, X_mul_Xi hg, map_add]; ring)
  map_smul' c f := Xi_eq hg (by
    rw [RingHom.id_apply, mul_smul_comm, X_mul_Xi hg, map_smul, smul_add])

/-- The linear map `XiLin a` sends `f` to `Xi q t n a f` (Knop's `Ξ_{a+1} f`). -/
theorem XiLin_apply {q t : K} (hg : Generic q t) (a : Fin (n + 1))
    (f : MvPolynomial (Fin (n + 1)) K) : XiLin hg n a f = Xi q t n a f := rfl

/-- `Ξ_i` does not raise the degree (Knop §3, after Lemma 3.5). -/
theorem totalDegree_Xi_le {q t : K} (hg : Generic q t) (a : Fin (n + 1))
    (f : MvPolynomial (Fin (n + 1)) K) : (Xi q t n a f).totalDegree ≤ f.totalDegree := by
  by_cases h0 : Xi q t n a f = 0
  · rw [h0, totalDegree_zero]
    exact Nat.zero_le _
  · have h1 := totalDegree_mul_of_isHomogeneous_one (isHomogeneous_X K a) (X_ne_zero a) h0
    rw [X_mul_Xi hg] at h1
    have h2 := (totalDegree_add f (Yop q t n a f)).trans
      (max_le (Nat.le_succ _) (totalDegree_Yop_le q t a f))
    omega

/-- `Ξ_i = t^{-1} H̄_i Ξ_{i+1} H̄_i` (Knop, proof of Lemma 3.5), in the form
`H̄_i Ξ_{i+1} H̄_i = t Ξ_i`. -/
theorem heckeBar_Xi_heckeBar {q t : K} (hg : Generic q t) (i : Fin n)
    (f : MvPolynomial (Fin (n + 1)) K) :
    heckeBar t i (Xi q t n i.succ (heckeBar t i f)) = t • Xi q t n i.castSucc f := by
  apply mul_left_cancel₀ (X_ne_zero (i.castSucc : Fin (n + 1)))
  rw [← hecke_X_succ_mul, X_mul_Xi hg, map_add, hecke_heckeBar, hecke_Yop_heckeBar, mul_smul_comm,
    X_mul_Xi hg, smul_add]

/-- `H_i Ξ_i = Ξ_{i+1} H̄_i` (Knop §3). -/
theorem hecke_Xi {q t : K} (hg : Generic q t) (i : Fin n) (f : MvPolynomial (Fin (n + 1)) K) :
    hecke t i (Xi q t n i.castSucc f) = Xi q t n i.succ (heckeBar t i f) := by
  have h := congrArg (fun g => t⁻¹ • hecke t i g) (heckeBar_Xi_heckeBar hg i f)
  simp only [hecke_heckeBar, map_smul, smul_smul, inv_mul_cancel₀ hg.t_ne_zero, one_smul] at h
  exact h.symm

/-! ### Theorem 3.6 -/

/-- For generic `q`, `t`, `E_λ` vanishes at `μ̄` for every `|μ| < |λ|`. -/
theorem vanishLT_E {q t : K} (hg : Generic q t) {m : ℕ} (lam : Fin m → ℕ) :
    VanishLT q t (E q t lam) (size lam) := fun mu hmu =>
  eval_E_eq_zero hg hmu.le (fun h => by rw [h] at hmu; exact lt_irrefl _ hmu)

/-- **Theorem 3.6** (Knop). `Ξ_i E_λ = λ̄_i^{-1} E_λ`. -/
theorem knop_q_alg_9603028v1_thm_3_6_xi_eigen {q t : K} (hg : Generic q t) (a : Fin (n + 1)) (lam : Fin (n + 1) → ℕ) :
    Xi q t n a (E q t lam) = (bar q t lam a)⁻¹ • E q t lam := by
  rw [← sub_eq_zero]
  refine knop_q_alg_9603028v1_thm_2_2_uniqueness hg ((totalDegree_sub _ _).trans (max_le
    ((totalDegree_Xi_le hg a _).trans (totalDegree_E_le hg lam))
    ((totalDegree_smul_le _ _).trans (totalDegree_E_le hg lam)))) fun mu hmu => ?_
  have hY := (vanishLT_E hg lam).Yop hg a mu (Nat.lt_succ_of_le hmu)
  have hX := congrArg (eval (bar q t mu)) (X_mul_Xi hg a (E q t lam))
  rw [eval_mul, eval_X, map_add, hY, add_zero] at hX
  have hmu0 := bar_ne_zero hg mu a
  apply mul_left_cancel₀ hmu0
  rw [mul_zero, map_sub, eval_smul', mul_sub, hX]
  by_cases hml : mu = lam
  · subst hml
    rw [mul_inv_cancel_left₀ hmu0, sub_self]
  · rw [eval_E_eq_zero hg hmu hml]
    ring

/-- For an index `i < n`, `heckeBarN n t i = H̄_i`. -/
theorem heckeBarN_of_lt (t : K) (i : Fin n) : heckeBarN n t i = heckeBar t i := by
  rw [heckeBarN, dif_pos i.isLt]

/-- The empty product `H̄_a ⋯ H̄_{a-1}` is the identity. -/
theorem hbProd_self (t : K) (a : ℕ) : hbProd n t a a = 1 := by
  simp [hbProd]

theorem hbProd_cons (t : K) {a b : ℕ} (h : a < b) :
    hbProd n t a b = heckeBarN n t a * hbProd n t (a + 1) b := by
  rw [hbProd, hbProd, show b - a = (b - (a + 1)) + 1 by omega, List.range'_succ]
  simp

/-- `H_a ⋯ H_{n-1} z_n = z_a H̄_a ⋯ H̄_{n-1}`. -/
theorem hProd_X_last_mul (t : K) (g : MvPolynomial (Fin (n + 1)) K) :
    ∀ (m a : ℕ) (ha : a + m = n),
      hProd n t a n (X (Fin.last n) * g) = X ⟨a, by omega⟩ * hbProd n t a n g := by
  intro m
  induction m generalizing g with
  | zero =>
    intro a ha
    rw [add_zero] at ha
    subst ha
    rw [hProd_self, hbProd_self, Module.End.one_apply, Module.End.one_apply]
    rfl
  | succ m ih =>
    intro a ha
    have han : a < n := by omega
    rw [hProd_cons t han, Module.End.mul_apply, ih g (a + 1) (by omega),
      show heckeN n t a = hecke t ⟨a, han⟩ from heckeN_of_lt t ⟨a, han⟩,
      show (⟨a + 1, by omega⟩ : Fin (n + 1)) = (⟨a, han⟩ : Fin n).succ from rfl,
      hecke_X_succ_mul, hbProd_cons t han, Module.End.mul_apply,
      show heckeBarN n t a = heckeBar t ⟨a, han⟩ from heckeBarN_of_lt t ⟨a, han⟩]
    rfl

/-- `z_i (Ξ_i - ξ_i^{-1}) f = f - t^{-n+1} H_i ⋯ H_{n-1} Δ H_1 ⋯ H_{i-1} f`: the identity behind
Knop's statement that `Ξ_i` is `ξ_i^{-1}` plus operators that lower the degree (proof of
Theorem 3.9). -/
theorem X_mul_Xi_sub_xiInv {q t : K} (hg : Generic q t) (a : Fin (n + 1))
    (f : MvPolynomial (Fin (n + 1)) K) :
    X a * (Xi q t n a f - xiInv q t n a f) =
      f - cst t n • hProd n t a n (delta q n (hProd n t 0 a f)) := by
  rw [mul_sub, X_mul_Xi hg, Yop_apply, phi_apply, sub_mul, map_sub,
    hProd_X_last_mul t _ (n - a) a (by have := a.isLt; omega)]
  have e : (⟨(a : ℕ), by have := a.isLt; omega⟩ : Fin (n + 1)) = a := rfl
  rw [e, xiInv, Module.End.mul_apply, Module.End.mul_apply, AlgHom.toLinearMap_apply,
    ← smul_eq_C_mul, map_smul]
  ring

/-- `Ξ_i f - ξ_i^{-1} f` is `0` or has degree less than `deg f`. -/
theorem totalDegree_Xi_sub_xiInv {q t : K} (hg : Generic q t) (a : Fin (n + 1))
    (f : MvPolynomial (Fin (n + 1)) K) :
    Xi q t n a f - xiInv q t n a f = 0 ∨
      (Xi q t n a f - xiInv q t n a f).totalDegree + 1 ≤ f.totalDegree := by
  by_cases h0 : Xi q t n a f - xiInv q t n a f = 0
  · exact Or.inl h0
  · right
    rw [← totalDegree_mul_of_isHomogeneous_one (isHomogeneous_X K a) (X_ne_zero a) h0,
      X_mul_Xi_sub_xiInv hg]
    refine (totalDegree_sub _ _).trans (max_le le_rfl ((totalDegree_smul_le _ _).trans
      ((totalDegree_hProd_le t _ _ _).trans ((totalDegree_delta_le q _).trans
        (totalDegree_hProd_le t _ _ _)))))

/-- **Corollary 3.7** (Knop). The operators `Ξ_1, …, Ξ_n` commute pairwise. -/
theorem knop_q_alg_9603028v1_cor_3_7_xi_commute {q t : K} (hg : Generic q t) (a b : Fin (n + 1)) :
    XiLin hg n a * XiLin hg n b = XiLin hg n b * XiLin hg n a := by
  refine linearMap_ext_E hg fun lam => ?_
  simp only [Module.End.mul_apply, XiLin_apply, knop_q_alg_9603028v1_thm_3_6_xi_eigen hg, map_smul, smul_smul, mul_comm]

end Cherednik

/-! ## The permutation `w_λ`: `λ̄` is a permutation of `(λ^+)‾` -/

section Sorting

variable {m : ℕ}

/-- If `i` precedes `i'` in the order defining `k` (`λ_i > λ_{i'}`, or `λ_i = λ_{i'}` and
`i < i'`), then `k_i(λ) < k_{i'}(λ)`. -/
theorem kIdx_lt_kIdx {lam : Fin m → ℕ} {i i' : Fin m}
    (h : (i < i' ∧ lam i' ≤ lam i) ∨ (i' < i ∧ lam i' < lam i)) : kIdx lam i < kIdx lam i' := by
  classical
  unfold kIdx
  have key : ∀ j : Fin m,
      (if (j < i ∧ lam i ≤ lam j) ∨ (i < j ∧ lam i < lam j) then 1 else 0) +
        (if j = i then 1 else 0) ≤
      (if (j < i' ∧ lam i' ≤ lam j) ∨ (i' < j ∧ lam i' < lam j) then 1 else 0) := by
    intro j
    rcases eq_or_ne j i with rfl | hji
    · rw [if_neg (by simp), if_pos rfl, if_pos h]
    · rw [if_neg hji, add_zero]
      have : (j : ℕ) ≠ i := fun h' => hji (Fin.ext h')
      rcases eq_or_ne j i' with rfl | hji'
      · simp only [Fin.lt_def] at h ⊢
        split_ifs <;> omega
      · have : (j : ℕ) ≠ i' := fun h' => hji' (Fin.ext h')
        simp only [Fin.lt_def] at h ⊢
        split_ifs <;> omega
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => key j
  rw [Finset.sum_add_distrib] at this
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  omega

theorem kIdx_injective (lam : Fin m → ℕ) : Function.Injective (kIdx lam) := by
  intro i i' h
  by_contra hne
  have hv : (i : ℕ) ≠ i' := fun h' => hne (Fin.ext h')
  have : ((i < i' ∧ lam i' ≤ lam i) ∨ (i' < i ∧ lam i' < lam i)) ∨
      ((i' < i ∧ lam i ≤ lam i') ∨ (i < i' ∧ lam i < lam i')) := by
    simp only [Fin.lt_def]
    omega
  rcases this with h1 | h1
  · exact absurd h (kIdx_lt_kIdx h1).ne
  · exact absurd h (kIdx_lt_kIdx h1).ne'

/-- The permutation `i ↦ k_i(λ)`, the inverse of Knop's `w_λ` (§2, before Lemma 2.1). -/
def kPerm (lam : Fin m → ℕ) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (fun i => ⟨kIdx lam i, kIdx_lt lam i⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h => kIdx_injective lam (Fin.mk.inj_iff.mp h))

@[simp] theorem kPerm_val (lam : Fin m → ℕ) (i : Fin m) : (kPerm lam i : ℕ) = kIdx lam i := rfl

/-- `λ^+`, the partition in the orbit of `λ`: `λ^+_{k_i(λ)} = λ_i`. -/
def sortC (lam : Fin m → ℕ) : Fin m → ℕ := lam ∘ (kPerm lam).symm

theorem sortC_comp_kPerm (lam : Fin m → ℕ) : sortC lam ∘ kPerm lam = lam := by
  funext i
  simp [sortC]

/-- `λ^+` is a partition (weakly decreasing). -/
theorem antitone_sortC (lam : Fin m → ℕ) : Antitone (sortC lam) := by
  intro j j' hjj'
  rcases eq_or_lt_of_le hjj' with rfl | hlt
  · exact le_rfl
  set i := (kPerm lam).symm j
  set i' := (kPerm lam).symm j'
  have hk : kIdx lam i < kIdx lam i' := by
    rw [← kPerm_val, ← kPerm_val, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hlt
  have hne : i ≠ i' := fun h => by rw [h] at hk; exact lt_irrefl _ hk
  have hv : (i : ℕ) ≠ i' := fun h' => hne (Fin.ext h')
  show lam i' ≤ lam i
  have : ((i < i' ∧ lam i' ≤ lam i) ∨ (i' < i ∧ lam i' < lam i)) ∨
      ((i' < i ∧ lam i ≤ lam i') ∨ (i < i' ∧ lam i < lam i')) := by
    simp only [Fin.lt_def]
    omega
  rcases this with (⟨_, h1⟩ | ⟨_, h1⟩) | h1
  · exact h1
  · exact h1.le
  · exact absurd hk (not_lt.mpr (kIdx_lt_kIdx h1).le)

/-- For a partition `λ`, `k_j(λ) = j`. -/
theorem kIdx_of_antitone {lam : Fin m → ℕ} (h : Antitone lam) (j : Fin m) : kIdx lam j = j := by
  classical
  unfold kIdx
  have e : ∀ l : Fin m, (if (l < j ∧ lam j ≤ lam l) ∨ (j < l ∧ lam j < lam l) then 1 else 0) =
      if l < j then 1 else 0 := by
    intro l
    rcases lt_trichotomy l j with hl | rfl | hl
    · rw [if_pos (Or.inl ⟨hl, h hl.le⟩), if_pos hl]
    · simp
    · rw [if_neg, if_neg (not_lt.mpr hl.le)]
      rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact absurd h1 (not_lt.mpr hl.le)
      · exact absurd (h hl.le) (not_le.mpr h2)
  rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_boole]
  simp [Finset.filter_gt_eq_Iio, Fin.card_Iio]

/-- For a partition `λ`, `λ̄ = (q^{λ_i} t^{-i})_i`. -/
theorem bar_of_antitone (q t : K) {lam : Fin m → ℕ} (h : Antitone lam) (i : Fin m) :
    bar q t lam i = q ^ lam i * t ^ (-((i : ℕ) : ℤ)) := by
  rw [bar, kIdx_of_antitone h]

/-- `λ̄ = w_λ (q^{λ^+} ρ)`: `λ̄ = (λ^+)‾ ∘ k(λ)` (Knop §2). -/
theorem bar_eq_bar_sortC (q t : K) (lam : Fin m → ℕ) :
    bar q t lam = bar q t (sortC lam) ∘ kPerm lam := by
  funext i
  simp only [bar, Function.comp_apply, kIdx_of_antitone (antitone_sortC lam), kPerm_val]
  rw [show sortC lam (kPerm lam i) = lam i from congrFun (sortC_comp_kPerm lam) i]

/-- `|λ^+| = |λ|`. -/
theorem size_sortC (lam : Fin m → ℕ) : size (sortC lam) = size lam :=
  size_comp_perm lam _

/-- `λ` lies in the orbit of `λ^+`. -/
theorem inOrbit_sortC (lam : Fin m → ℕ) : InOrbit (sortC lam) lam :=
  ⟨kPerm lam, (sortC_comp_kPerm lam).symm⟩

/-- If `μ` lies in the orbit of `λ`, then `λ` lies in the orbit of `μ`. -/
theorem InOrbit.symm {lam mu : Fin m → ℕ} (h : InOrbit lam mu) : InOrbit mu lam := by
  obtain ⟨σ, rfl⟩ := h
  refine ⟨σ⁻¹, ?_⟩
  rw [Function.comp_assoc, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one,
    Function.comp_id]

/-- If `μ` lies in the orbit of `λ` and `ν` in the orbit of `μ`, then `ν` lies in the orbit of
`λ`. -/
theorem InOrbit.trans {lam mu nu : Fin m → ℕ} (h1 : InOrbit lam mu) (h2 : InOrbit mu nu) :
    InOrbit lam nu := by
  obtain ⟨σ, rfl⟩ := h1
  obtain ⟨τ, rfl⟩ := h2
  exact ⟨σ * τ, rfl⟩

/-- If `μ` lies in the orbit of `λ`, then `|μ| = |λ|`. -/
theorem size_eq_of_inOrbit {lam mu : Fin m → ℕ} (h : InOrbit lam mu) : size mu = size lam := by
  obtain ⟨σ, rfl⟩ := h
  exact size_comp_perm lam σ

/-- Two partitions in the same orbit are equal. -/
theorem eq_of_inOrbit_of_antitone {lam mu : Fin m → ℕ} (hl : Antitone lam) (hm : Antitone mu)
    (h : InOrbit lam mu) : mu = lam := by
  obtain ⟨σ, rfl⟩ := h
  have := Tuple.unique_monotone (f := fun i => OrderDual.toDual (lam i)) (σ := σ) (τ := 1)
    (fun a b hab => hm hab) (fun a b hab => hl hab)
  funext i
  have h' := congrFun this i
  simpa using h'

/-- For a partition `λ`, `λ^+ = λ`. -/
theorem sortC_of_antitone {lam : Fin m → ℕ} (h : Antitone lam) : sortC lam = lam :=
  eq_of_inOrbit_of_antitone h (antitone_sortC lam) (inOrbit_sortC lam).symm

/-- If `μ` lies in the orbit of `λ`, then `μ^+ = λ^+`. -/
theorem sortC_eq_of_inOrbit {lam mu : Fin m → ℕ} (h : InOrbit lam mu) : sortC mu = sortC lam :=
  eq_of_inOrbit_of_antitone (antitone_sortC lam) (antitone_sortC mu)
    ((inOrbit_sortC lam).trans (h.trans (inOrbit_sortC mu).symm))

/-- A symmetric polynomial takes the same value at `λ̄` and at `(λ^+)‾`. -/
theorem eval_bar_of_isSymmetric (q t : K) {f : MvPolynomial (Fin m) K} (hf : f.IsSymmetric)
    (lam : Fin m → ℕ) : eval (bar q t lam) f = eval (bar q t (sortC lam)) f := by
  rw [bar_eq_bar_sortC, ← eval_rename, hf]

/-- **Theorem 2.3** (Knop), uniqueness. A symmetric polynomial of degree at most `d` that
vanishes at `λ̄ = q^λ ρ` for every partition `λ` with `|λ| ≤ d` is `0`. -/
theorem knop_q_alg_9603028v1_thm_2_3_sym_uniqueness {q t : K} (hg : Generic q t) {d : ℕ}
    {f : MvPolynomial (Fin m) K} (hs : f.IsSymmetric) (hf : f.totalDegree ≤ d)
    (h : ∀ lam : Fin m → ℕ, Antitone lam → size lam ≤ d → eval (bar q t lam) f = 0) : f = 0 :=
  knop_q_alg_9603028v1_thm_2_2_uniqueness hg hf fun lam hl => by
    rw [eval_bar_of_isSymmetric q t hs, h _ (antitone_sortC lam) (by rw [size_sortC]; exact hl)]

/-- `Σ_i k_i(λ) = m(m-1)/2`, since `i ↦ k_i(λ)` is a permutation of `{0, …, m-1}`. -/
theorem sum_kIdx (lam : Fin m → ℕ) : ∑ i, kIdx lam i = m * (m - 1) / 2 := by
  have h1 : ∑ i, kIdx lam i = ∑ i, ((kPerm lam i : Fin m) : ℕ) := rfl
  rw [h1, Equiv.sum_comp (kPerm lam) (fun j : Fin m => (j : ℕ)),
    Fin.sum_univ_eq_sum_range (fun i => i) m, Finset.sum_range_id]

/-- `Π_i λ̄_i = q^{|λ|} t^{-m(m-1)/2}`. With Theorem 3.6, `Ξ_1 ⋯ Ξ_n E_λ` is
`q^{-|λ|} t^{n(n-1)/2} E_λ` in `n` variables. -/
theorem prod_bar (q t : K) (lam : Fin m → ℕ) :
    ∏ i, bar q t lam i = q ^ size lam * t⁻¹ ^ (m * (m - 1) / 2) := by
  simp only [bar, zpow_neg, zpow_natCast, ← inv_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, size, sum_kIdx]

/-! ### Monomial symmetric polynomials and Theorem 2.3 -/

/-- The orbit `Wλ` as a finite set. -/
def orbitFin (lam : Fin m → ℕ) : Finset (Fin m → ℕ) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin m) => lam ∘ σ

/-- `μ ∈ orbitFin λ` if and only if `μ` lies in the orbit `Wλ`. -/
theorem mem_orbitFin {lam mu : Fin m → ℕ} : mu ∈ orbitFin lam ↔ InOrbit lam mu := by
  simp only [orbitFin, Finset.mem_image, Finset.mem_univ, true_and, InOrbit]
  exact ⟨fun ⟨σ, h⟩ => ⟨σ, h.symm⟩, fun ⟨σ, h⟩ => ⟨σ, h.symm⟩⟩

/-- The monomial symmetric polynomial `m_λ = Σ_{μ ∈ Wλ} z^μ`. -/
def msym (lam : Fin m → ℕ) : MvPolynomial (Fin m) K :=
  ∑ mu ∈ orbitFin lam, monomial (mono mu) 1

theorem mono_injective : Function.Injective (mono : (Fin m → ℕ) → Fin m →₀ ℕ) :=
  Finsupp.equivFunOnFinite.symm.injective

theorem coeff_msym (lam mu : Fin m → ℕ) [Decidable (InOrbit lam mu)] :
    coeff (mono mu) (msym (K := K) lam) = if InOrbit lam mu then 1 else 0 := by
  classical
  rw [msym, coeff_sum]
  simp only [coeff_monomial, mono_injective.eq_iff]
  rw [Finset.sum_ite_eq' (orbitFin lam) mu (fun _ => (1 : K))]
  simp only [mem_orbitFin]

theorem mapDomain_mono (σ : Equiv.Perm (Fin m)) (mu : Fin m → ℕ) :
    Finsupp.mapDomain σ (mono mu) = mono (mu ∘ σ.symm) := by
  ext j
  rw [Finsupp.mapDomain_equiv_apply]
  rfl

theorem msym_isSymmetric (lam : Fin m → ℕ) : (msym (K := K) lam).IsSymmetric := by
  intro σ
  rw [msym, map_sum]
  simp only [rename_monomial, mapDomain_mono]
  refine Finset.sum_nbij' (fun mu => mu ∘ σ.symm) (fun mu => mu ∘ σ) ?_ ?_ ?_ ?_ ?_
  · intro mu hmu
    exact mem_orbitFin.mpr ((mem_orbitFin.mp hmu).comp_perm _)
  · intro mu hmu
    exact mem_orbitFin.mpr ((mem_orbitFin.mp hmu).comp_perm _)
  · intro mu _
    funext j
    simp
  · intro mu _
    funext j
    simp
  · intro mu _
    rfl

theorem totalDegree_msym_le (lam : Fin m → ℕ) : (msym (K := K) lam).totalDegree ≤ size lam := by
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun mu hmu => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  exact (size_mono_sum mu).trans_le (size_eq_of_inOrbit (mem_orbitFin.mp hmu)).le

/-- The partitions `λ` with `|λ| ≤ d`. -/
def parSet (m d : ℕ) : Set (Fin m → ℕ) := {lam | Antitone lam ∧ size lam ≤ d}

instance (m d : ℕ) : Finite (parSet m d) := by
  refine Finite.of_injective (fun lam : parSet m d => (⟨mono lam.1, show _ ≤ d by
    rw [size_mono_sum]; exact lam.2.2⟩ : degSet m d)) ?_
  intro a b h
  exact Subtype.ext (mono_injective (congrArg Subtype.val h))

/-- **Theorem 2.3** (Knop), existence. For every `v` there is a symmetric polynomial of degree
at most `d` with value `v λ` at `λ̄ = q^λ ρ` for every partition `λ` with `|λ| ≤ d`. The proof
here counts dimensions with the `m_λ`, using the uniqueness part; Knop's proof is an induction on
`n` as in Theorem 2.2. -/
theorem knop_q_alg_9603028v1_thm_2_3_sym_existence {q t : K} (hg : Generic q t) (m d : ℕ) (v : (Fin m → ℕ) → K) :
    ∃ f : MvPolynomial (Fin m) K, f.IsSymmetric ∧ f.totalDegree ≤ d ∧
      ∀ lam : Fin m → ℕ, Antitone lam → size lam ≤ d → eval (bar q t lam) f = v lam := by
  classical
  have : Fintype (parSet m d) := Fintype.ofFinite _
  let F : (parSet m d → K) → MvPolynomial (Fin m) K := fun c => ∑ l, c l • msym l.1
  have hFs : ∀ c, (F c).IsSymmetric := fun c =>
    (mem_symmetricSubalgebra _).mp (Subalgebra.sum_mem _ fun l _ =>
      (mem_symmetricSubalgebra _).mpr (IsSymmetric.smul (c l) (msym_isSymmetric l.1)))
  have hFd : ∀ c, (F c).totalDegree ≤ d := fun c =>
    (totalDegree_finset_sum _ _).trans (Finset.sup_le fun l _ =>
      (totalDegree_smul_le _ _).trans ((totalDegree_msym_le l.1).trans l.2.2))
  let L : (parSet m d → K) →ₗ[K] (parSet m d → K) :=
    { toFun := fun c mu => eval (bar q t mu.1) (F c)
      map_add' := fun c c' => by
        funext mu
        simp only [F, Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun a c => by
        funext mu
        simp only [F, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, eval_smul',
          RingHom.id_apply] }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h0 : F c = 0 := knop_q_alg_9603028v1_thm_2_3_sym_uniqueness hg (hFs c) (hFd c) fun lam hl hs =>
      congrFun hc ⟨lam, hl, hs⟩
    funext l0
    have h1 := congrArg (coeff (mono l0.1)) h0
    rw [coeff_zero, coeff_sum, Finset.sum_eq_single l0] at h1
    · rw [coeff_smul, coeff_msym, if_pos ⟨1, rfl⟩, smul_eq_mul, mul_one] at h1
      exact h1
    · intro l _ hl
      rw [coeff_smul, coeff_msym, if_neg, smul_zero]
      intro h'
      exact hl (Subtype.ext (eq_of_inOrbit_of_antitone l.2.1 l0.2.1 h').symm)
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.mp hinj) (fun mu => v mu.1)
  exact ⟨F c, hFs c, hFd c, fun lam hl hs => congrFun hc ⟨lam, hl, hs⟩⟩

end Sorting

/-! ## Theorem 2.4 (b): the symmetric polynomials `P_λ` -/

section SymmetricP

variable {m : ℕ}

theorem bar_sub_cst_ne_zero {q t : K} (hg : Generic q t) {lam : Fin (m + 1) → ℕ}
    {i : Fin (m + 1)} (h : lam i ≠ 0) : bar q t lam i - cst t m ≠ 0 := by
  intro h0
  have hk : kIdx lam i ≤ m := Nat.lt_succ_iff.mp (kIdx_lt lam i)
  set k := kIdx lam i
  have e : bar q t lam i * t ^ (m : ℤ) = q ^ lam i * t ^ (m - k) := by
    rw [bar, mul_assoc, ← zpow_add₀ hg.t_ne_zero, ← zpow_natCast t (m - k)]
    congr 2
    push_cast [hk]
    ring
  have e2 : cst t m * t ^ (m : ℤ) = 1 := by
    rw [cst, ← zpow_add₀ hg.t_ne_zero, neg_add_cancel, zpow_zero]
  rw [sub_eq_zero] at h0
  rw [h0, e2] at e
  exact hg.qt_ne_one _ _ (Nat.pos_of_ne_zero h) e.symm

/-- If `μ` is a partition, so is `(μ, 0)`. -/
theorem antitone_snoc_zero {mu : Fin m → ℕ} (h : Antitone mu) :
    Antitone (Fin.snoc mu 0 : Fin (m + 1) → ℕ) := by
  intro a b hab
  induction b using Fin.lastCases with
  | last => simp
  | cast b' =>
    induction a using Fin.lastCases with
    | last => exact absurd hab (not_le.mpr (Fin.castSucc_lt_last b'))
    | cast a' =>
      simp only [Fin.snoc_castSucc]
      exact h (Fin.castSucc_le_castSucc_iff.mp hab)

/-- If `λ : Fin (m + 1) → ℕ` is weakly decreasing (a partition with `m + 1` parts, some may be
`0`), its first `m` parts are weakly decreasing. -/
theorem antitone_castSucc {lam : Fin (m + 1) → ℕ} (h : Antitone lam) :
    Antitone (fun i : Fin m => lam i.castSucc) :=
  fun _ _ hab => h (Fin.castSucc_le_castSucc_iff.mpr hab)

/-- If `λ` is a partition whose last part is nonzero, then every part is nonzero. -/
theorem ne_zero_of_antitone {lam : Fin (m + 1) → ℕ} (h : Antitone lam)
    (hl : lam (Fin.last m) ≠ 0) (i : Fin (m + 1)) : lam i ≠ 0 := by
  have := h (Fin.le_last i)
  omega

/-- The permutation of `Fin (m + 1)` that fixes `m` and agrees with `σ` on `Fin m`. -/
def permSnoc (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  (finSuccEquivLast.trans (Equiv.optionCongr σ)).trans finSuccEquivLast.symm

@[simp] theorem permSnoc_castSucc (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    permSnoc σ i.castSucc = (σ i).castSucc := by
  simp [permSnoc, finSuccEquivLast_castSucc, finSuccEquivLast_symm_some]

@[simp] theorem permSnoc_last (σ : Equiv.Perm (Fin m)) : permSnoc σ (Fin.last m) = Fin.last m := by
  simp [permSnoc, finSuccEquivLast_last]

/-- If `p` is symmetric in `z_1, …, z_{m+1}`, then `p(z_1, …, z_m, c)` is symmetric. -/
theorem isSymmetric_restr (c : K) {p : MvPolynomial (Fin (m + 1)) K} (hp : p.IsSymmetric) :
    (restr c p).IsSymmetric := by
  intro σ
  have key : (rename σ).comp (restr c) = (restr (n := m) c).comp (rename (permSnoc σ)) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [restr]
    · simp [restr]
  have := congrArg (fun φ => φ p) key
  simp only [AlgHom.comp_apply] at this
  rw [this, hp]

theorem affineSubst_monomial (s : K) (a : Fin m →₀ ℕ) :
    MacCongruence.ShiftedInterp.affineSubst m s 0 (monomial a 1) =
      monomial a (s ^ (a.sum fun _ e => e)) := by
  rw [MacCongruence.ShiftedInterp.affineSubst, aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [C_0, add_zero, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, C_pow]

/-- The coefficient of `z^μ` in `p(s z_1, …, s z_m)` is `s^{|μ|}` times the coefficient of `z^μ`
in `p`. -/
theorem coeff_affineSubst (s : K) (mu : Fin m → ℕ) (p : MvPolynomial (Fin m) K) :
    coeff (mono mu) (MacCongruence.ShiftedInterp.affineSubst m s 0 p) =
      s ^ size mu * coeff (mono mu) p := by
  classical
  have h := coeff_linear_eq_sum (MacCongruence.ShiftedInterp.affineSubst m s 0).toLinearMap p
    (mono mu)
  simp only [AlgHom.toLinearMap_apply] at h
  rw [h, Finset.sum_eq_single (mono mu)]
  · rw [affineSubst_monomial, coeff_monomial, if_pos rfl, size_mono_sum, mul_comm]
  · intro s' _ hs'
    rw [affineSubst_monomial, coeff_monomial, if_neg hs', mul_zero]
  · intro hs
    rw [notMem_support_iff.mp hs, zero_mul]

/-- `[z^λ] Π_{i ∈ S}(z_i - c) H = [z^{λ - 1_S}] H` when `λ_i ≥ 1` on `S` and
`deg H + |S| ≤ |λ|`. -/
theorem coeff_prod_X_sub_C_mul (c : K) (H : MvPolynomial (Fin m) K) :
    ∀ (S : Finset (Fin m)) (lam : Fin m → ℕ), (∀ i ∈ S, 1 ≤ lam i) →
      H.totalDegree + S.card ≤ size lam →
      coeff (mono lam) ((∏ i ∈ S, (X i - C c)) * H) =
        coeff (mono fun i => if i ∈ S then lam i - 1 else lam i) H := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro lam _ _
    simp
  | @insert a S haS ih =>
    intro lam hl hd
    rw [Finset.card_insert_of_notMem haS] at hd
    have hdegQ : ((∏ i ∈ S, (X i - C c)) * H).totalDegree ≤ S.card + H.totalDegree := by
      refine (totalDegree_mul _ _).trans (Nat.add_le_add_right ?_ _)
      refine (totalDegree_finset_prod _ _).trans ?_
      calc ∑ i ∈ S, (X i - C c : MvPolynomial (Fin m) K).totalDegree ≤ ∑ _i ∈ S, 1 :=
            Finset.sum_le_sum fun i _ => totalDegree_X_sub_C_le i c
        _ = S.card := by simp
    rw [Finset.prod_insert haS, mul_assoc, sub_mul, coeff_sub, coeff_C_mul,
      coeff_eq_zero_of_totalDegree_lt_size (p := (∏ i ∈ S, (X i - C c)) * H) (lam := lam)
        (by omega), mul_zero, sub_zero, coeff_X_mul',
      if_pos (by have := hl a (Finset.mem_insert_self a S); simp; omega)]
    set lam' := Function.update lam a (lam a - 1)
    have e : mono lam - Finsupp.single a 1 = mono lam' := by
      ext j
      by_cases hj : j = a
      · subst hj
        simp [lam']
      · simp [lam', Function.update_of_ne hj, Finsupp.single_apply, Ne.symm hj]
    have hsz : size lam' + 1 = size lam := by
      have h1 := hl a (Finset.mem_insert_self a S)
      simp only [size, lam']
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ lam (Finset.mem_univ a), Function.update_self]
      rw [Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
      omega
    rw [e, ih lam' (fun i hi => by
      have hia : i ≠ a := fun (h' : i = a) => haS (h' ▸ hi)
      simp only [lam', Function.update_of_ne hia]
      exact hl i (Finset.mem_insert_of_mem hi)) (by omega)]
    congr 2
    funext j
    by_cases hj : j = a
    · subst hj
      simp [lam', haS]
    · simp [lam', Function.update_of_ne hj, hj]

open Classical in
/-- The symmetric interpolation polynomial with `F(μ̄) = δ_{λμ}` for partitions `|μ| ≤ |λ|`
(Theorem 2.3). -/
def interpP (q t : K) (lam : Fin m → ℕ) : MvPolynomial (Fin m) K :=
  if h : ∃ f : MvPolynomial (Fin m) K, f.IsSymmetric ∧ f.totalDegree ≤ size lam ∧
      ∀ mu : Fin m → ℕ, Antitone mu → size mu ≤ size lam →
        eval (bar q t mu) f = if mu = lam then 1 else 0
  then h.choose else 0

theorem interpP_spec {q t : K} (hg : Generic q t) (lam : Fin m → ℕ) :
    (interpP q t lam).IsSymmetric ∧ (interpP q t lam).totalDegree ≤ size lam ∧
      ∀ mu : Fin m → ℕ, Antitone mu → size mu ≤ size lam →
        eval (bar q t mu) (interpP q t lam) = if mu = lam then 1 else 0 := by
  classical
  have h := knop_q_alg_9603028v1_thm_2_3_sym_existence hg m (size lam) (fun mu => if mu = lam then 1 else 0)
  rw [interpP, dif_pos h]
  exact h.choose_spec

theorem interpP_unique {q t : K} (hg : Generic q t) {lam : Fin m → ℕ}
    {f : MvPolynomial (Fin m) K} (hs : f.IsSymmetric) (hf : f.totalDegree ≤ size lam)
    (hv : ∀ mu : Fin m → ℕ, Antitone mu → size mu ≤ size lam →
      eval (bar q t mu) f = if mu = lam then 1 else 0) : f = interpP q t lam := by
  have hP := interpP_spec hg lam
  rw [← sub_eq_zero]
  refine knop_q_alg_9603028v1_thm_2_3_sym_uniqueness hg (hs.sub hP.1) ((totalDegree_sub _ _).trans (max_le hf hP.2.1))
    fun mu hmu hsz => ?_
  rw [map_sub, hv mu hmu hsz, hP.2.2 mu hmu hsz, sub_self]

/-- `[z^λ] F ≠ 0` for the symmetric interpolation polynomial `F` of a partition `λ`: the content
of Knop's symmetric case of Theorem 2.4. For `λ_n = 0` restrict to `z_n = t^{-n+1}`; for
`λ_n ≥ 1`, `F` is a multiple of `Π_i (z_i - t^{-n+1}) F_{λ - (1^n)}(z / q)`. -/
theorem coeff_interpP_ne_zero {q t : K} (hg : Generic q t) :
    ∀ (m : ℕ) (lam : Fin m → ℕ), Antitone lam → coeff (mono lam) (interpP q t lam) ≠ 0 := by
  classical
  intro m
  induction m with
  | zero =>
    intro lam _
    have h := (interpP_spec hg lam).2.2 lam (fun i => i.elim0) le_rfl
    rw [if_pos rfl, eq_C_of_isEmpty (interpP q t lam), eval_C] at h
    rw [eq_C_of_isEmpty (interpP q t lam), Subsingleton.elim (mono lam) 0, coeff_C, if_pos rfl, h]
    exact one_ne_zero
  | succ m ih =>
    have hA : ∀ lam : Fin (m + 1) → ℕ, Antitone lam → lam (Fin.last m) = 0 →
        coeff (mono lam) (interpP q t lam) ≠ 0 := by
      intro lam hlam hl
      set lam' : Fin m → ℕ := fun i => lam i.castSucc
      have hsz : size lam' = size lam := by rw [← size_snoc_zero, snoc_init_eq hl]
      have hF := interpP_spec hg lam
      have hres : restr (cst t m) (interpP q t lam) = interpP q t lam' := by
        refine interpP_unique hg (isSymmetric_restr _ hF.1)
          ((totalDegree_restr_le _ _).trans (hsz ▸ hF.2.1)) fun mu' hmu' hsz' => ?_
        rw [eval_restr, cst, ← bar_snoc_zero,
          hF.2.2 _ (antitone_snoc_zero hmu') (by rw [size_snoc_zero]; omega)]
        congr 1
        refine propext ⟨fun h => ?_, fun h => ?_⟩
        · rw [← snoc_init_eq hl] at h
          simpa [Fin.init_snoc] using congrArg Fin.init h
        · rw [h, snoc_init_eq hl]
      have := ih lam' (antitone_castSucc hlam)
      rwa [← hres, coeff_restr _ _ (hsz ▸ hF.2.1), snoc_init_eq hl] at this
    suffices hd : ∀ (d : ℕ) (lam : Fin (m + 1) → ℕ), Antitone lam → size lam = d →
        coeff (mono lam) (interpP q t lam) ≠ 0 from fun lam hl => hd _ lam hl rfl
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
      intro lam hlam hl
      by_cases hlast : lam (Fin.last m) = 0
      · exact hA lam hlam hlast
      have hpos := ne_zero_of_antitone hlam hlast
      set lamm : Fin (m + 1) → ℕ := fun i => lam i - 1
      have hlamm : Antitone lamm := fun a b hab => Nat.sub_le_sub_right (hlam hab) 1
      have hszm : size lamm + (m + 1) = size lam := by
        have e : ∑ i : Fin (m + 1), (lamm i + 1) = ∑ i, lam i :=
          Finset.sum_congr rfl fun i _ => by have := hpos i; simp only [lamm]; omega
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one] at e
        exact e
      have hFm := interpP_spec hg lamm
      set H := MacCongruence.ShiftedInterp.affineSubst (m + 1) q⁻¹ 0 (interpP q t lamm)
      set G := (∏ i, (X i - C (cst t m))) * H
      have hHs : H.IsSymmetric := MacCongruence.ShiftedInterp.isSymmetric_affineSubst _ _ _ hFm.1
      have hHd : H.totalDegree ≤ size lamm :=
        (MacCongruence.ShiftedInterp.totalDegree_affineSubst_le _ _ _ _).trans hFm.2.1
      have hprods : (∏ i, (X i - C (cst t m)) : MvPolynomial (Fin (m + 1)) K).IsSymmetric := by
        intro σ
        rw [map_prod]
        simp only [map_sub, rename_X, rename_C]
        exact Equiv.prod_comp σ (fun i => (X i - C (cst t m) : MvPolynomial (Fin (m + 1)) K))
      have hprodd : (∏ i, (X i - C (cst t m)) : MvPolynomial (Fin (m + 1)) K).totalDegree ≤
          m + 1 := by
        refine (totalDegree_finset_prod _ _).trans ?_
        calc ∑ i, (X i - C (cst t m) : MvPolynomial (Fin (m + 1)) K).totalDegree
            ≤ ∑ _i : Fin (m + 1), 1 := Finset.sum_le_sum fun i _ => totalDegree_X_sub_C_le i _
          _ = m + 1 := by simp
      have hGd : G.totalDegree ≤ size lam := (totalDegree_mul _ _).trans (by omega)
      have hcst : ∀ mu : Fin (m + 1) → ℕ, (∀ i, mu i ≠ 0) →
          eval (bar q t mu) (∏ i, (X i - C (cst t m))) ≠ 0 := by
        intro mu hmu
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => by
          simpa using bar_sub_cst_ne_zero hg (hmu i)
      have hval : ∀ mu : Fin (m + 1) → ℕ, Antitone mu → size mu ≤ size lam →
          eval (bar q t mu) G = if mu = lam then eval (bar q t lam) (∏ i, (X i - C (cst t m)))
            else 0 := by
        intro mu hmu hsz
        rw [eval_mul]
        by_cases hml : mu (Fin.last m) = 0
        · rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ (Fin.last m)) (by
            simp [bar_last_of_eq_zero q t hml]), zero_mul, if_neg]
          rintro rfl
          exact hlast hml
        · have hmpos := ne_zero_of_antitone hmu hml
          set mum : Fin (m + 1) → ℕ := fun i => mu i - 1
          have hmum : Antitone mum := fun a b hab => Nat.sub_le_sub_right (hmu hab) 1
          have hszm' : size mum + (m + 1) = size mu := by
            have e : ∑ i : Fin (m + 1), (mum i + 1) = ∑ i, mu i :=
              Finset.sum_congr rfl fun i _ => by have := hmpos i; simp only [mum]; omega
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one] at e
            exact e
          have hbar : (fun i => q⁻¹ * bar q t mu i + 0) = bar q t mum := by
            funext i
            rw [bar_of_antitone q t hmu, bar_of_antitone q t hmum, add_zero]
            obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (hmpos i)
            simp only [mum, ha, Nat.succ_sub_one, pow_succ]
            field_simp [hg.q_ne_zero]
          rw [MacCongruence.ShiftedInterp.eval_affineSubst, hbar, hFm.2.2 mum hmum (by omega)]
          by_cases hmeq : mu = lam
          · subst hmeq
            rw [if_pos rfl, if_pos rfl, mul_one]
          · rw [if_neg, if_neg hmeq, mul_zero]
            intro h'
            apply hmeq
            funext i
            have := congrFun h' i
            have h1 := hmpos i
            have h2 := hpos i
            simp only [mum, lamm] at this
            omega
      have hGeq : G = eval (bar q t lam) (∏ i, (X i - C (cst t m))) • interpP q t lam := by
        have hne := hcst lam hpos
        have h1 : (eval (bar q t lam) (∏ i, (X i - C (cst t m))))⁻¹ • G = interpP q t lam := by
          refine interpP_unique hg ((hprods.mul hHs).smul _) ((totalDegree_smul_le _ _).trans hGd)
            fun mu hmu hsz => ?_
          rw [eval_smul', hval mu hmu hsz]
          split_ifs
          · exact inv_mul_cancel₀ hne
          · exact mul_zero _
        rw [← h1, smul_smul, mul_inv_cancel₀ hne, one_smul]
      have hcoeffG : coeff (mono lam) G = q⁻¹ ^ size lamm * coeff (mono lamm) (interpP q t lamm) := by
        rw [coeff_prod_X_sub_C_mul (cst t m) H Finset.univ lam
          (fun i _ => Nat.one_le_iff_ne_zero.mpr (hpos i)) (by simp; omega)]
        simp only [Finset.mem_univ, if_true]
        exact coeff_affineSubst _ _ _
      have hG0 : coeff (mono lam) G ≠ 0 := by
        rw [hcoeffG]
        exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hg.q_ne_zero))
          (ihd _ (by omega) lamm hlamm rfl)
      rw [hGeq, coeff_smul, smul_eq_mul] at hG0
      exact right_ne_zero_of_mul hG0

/-- Knop's symmetric `P_λ`, the symmetric interpolation polynomial normalized by
`[z^λ] P_λ = 1`, which is the coefficient `p_{λλ}` of `m_λ` (Theorem 2.4 (b)). -/
def P (q t : K) (lam : Fin m → ℕ) : MvPolynomial (Fin m) K :=
  (coeff (mono lam) (interpP q t lam))⁻¹ • interpP q t lam

/-- For generic `q`, `t`, `P_λ` is symmetric. -/
theorem isSymmetric_P {q t : K} (hg : Generic q t) (lam : Fin m → ℕ) : (P q t lam).IsSymmetric :=
  IsSymmetric.smul _ (interpP_spec hg lam).1

/-- For generic `q`, `t`, `P_λ` has total degree at most `|λ|`. -/
theorem totalDegree_P_le {q t : K} (hg : Generic q t) (lam : Fin m → ℕ) :
    (P q t lam).totalDegree ≤ size lam :=
  (totalDegree_smul_le _ _).trans (interpP_spec hg lam).2.1

/-- For generic `q`, `t`, `P_λ(μ̄) = 0` for every partition `μ ≠ λ` with `|μ| ≤ |λ|`. -/
theorem eval_P_eq_zero {q t : K} (hg : Generic q t) {lam mu : Fin m → ℕ} (hmu : Antitone mu)
    (hsz : size mu ≤ size lam) (hne : mu ≠ lam) : eval (bar q t mu) (P q t lam) = 0 := by
  rw [P, eval_smul', (interpP_spec hg lam).2.2 mu hmu hsz, if_neg hne, mul_zero]

/-- For generic `q`, `t` and a partition `λ`, the coefficient of `z^λ` in `P_λ` is `1`. -/
theorem coeff_P_self {q t : K} (hg : Generic q t) {lam : Fin m → ℕ} (hl : Antitone lam) :
    coeff (mono lam) (P q t lam) = 1 := by
  rw [P, coeff_smul, smul_eq_mul, inv_mul_cancel₀ (coeff_interpP_ne_zero hg m lam hl)]

/-- For generic `q`, `t` and a partition `λ`, the value of Knop's symmetric `P_λ` at `λ̄` is
nonzero: `P_λ(λ̄) ≠ 0`. This is the step of Knop's proof of Theorem 2.4 (b) that is analogous to
the case of `E_λ`. -/
theorem eval_P_self_ne_zero {q t : K} (hg : Generic q t) {lam : Fin m → ℕ} (hl : Antitone lam) :
    eval (bar q t lam) (P q t lam) ≠ 0 := by
  rw [P, eval_smul', (interpP_spec hg lam).2.2 lam hl le_rfl, if_pos rfl, mul_one]
  exact inv_ne_zero (coeff_interpP_ne_zero hg m lam hl)

/-- A symmetric polynomial of degree at most `|λ|` vanishing at `μ̄` for every partition
`μ ≠ λ` with `|μ| ≤ |λ|` is a multiple of `P_λ`. -/
theorem eq_smul_P {q t : K} (hg : Generic q t) {lam : Fin m → ℕ} (hl : Antitone lam)
    {f : MvPolynomial (Fin m) K} (hs : f.IsSymmetric) (hf : f.totalDegree ≤ size lam)
    (hv : ∀ mu : Fin m → ℕ, Antitone mu → size mu ≤ size lam → mu ≠ lam →
      eval (bar q t mu) f = 0) :
    f = (eval (bar q t lam) f / eval (bar q t lam) (P q t lam)) • P q t lam := by
  have hP := eval_P_self_ne_zero hg hl
  rw [← sub_eq_zero]
  refine knop_q_alg_9603028v1_thm_2_3_sym_uniqueness hg (hs.sub ((isSymmetric_P hg lam).smul _))
    ((totalDegree_sub _ _).trans (max_le hf ((totalDegree_smul_le _ _).trans
      (totalDegree_P_le hg lam)))) fun mu hmu hsz => ?_
  rw [map_sub, eval_smul']
  by_cases hml : mu = lam
  · subst hml
    rw [div_mul_cancel₀ _ hP, sub_self]
  · rw [hv mu hmu hsz hml, eval_P_eq_zero hg hmu hsz hml, mul_zero, sub_zero]

/-- **Theorem 2.4 (b)** (Knop). For a partition `λ`, `P_λ` is the unique symmetric polynomial of
degree at most `|λ|` with `P_λ(μ̄) = 0` for every partition `μ ≠ λ` with `|μ| ≤ |λ|` and
`[z^λ] P_λ = 1`. Here `[z^λ] P_λ` is the coefficient of `m_λ`. As in part (a), the printed
statement does not bound the degree. -/
theorem knop_q_alg_9603028v1_thm_2_4_b_sym_interp_unique {q t : K} (hg : Generic q t) {lam : Fin m → ℕ} (hl : Antitone lam)
    {f : MvPolynomial (Fin m) K} (hs : f.IsSymmetric) (hf : f.totalDegree ≤ size lam)
    (hv : ∀ mu : Fin m → ℕ, Antitone mu → size mu ≤ size lam → mu ≠ lam →
      eval (bar q t mu) f = 0)
    (hc : coeff (mono lam) f = 1) : f = P q t lam := by
  have h := eq_smul_P hg hl hs hf hv
  rw [h, coeff_smul, coeff_P_self hg hl, smul_eq_mul, mul_one] at hc
  rw [h, hc, one_smul]

end SymmetricP

/-! ## Corollary 2.6 -/

section Cor26

variable {m : ℕ}

theorem E_mem_orbitSpace {q t : K} (hg : Generic q t) {lam nu : Fin m → ℕ} (h : InOrbit lam nu) :
    E q t nu ∈ orbitSpace q t lam :=
  ⟨(totalDegree_E_le hg nu).trans (size_eq_of_inOrbit h).le, fun mu hmu hno =>
    eval_E_eq_zero hg (by rw [size_eq_of_inOrbit h]; exact hmu) (fun h' => hno (h' ▸ h))⟩

/-- Every element of `𝒫_λ` is the combination `Σ_{ν ∈ Wλ} (f(ν̄)/E_ν(ν̄)) E_ν`. -/
theorem eq_sum_E_of_mem_orbitSpace {q t : K} (hg : Generic q t) {lam : Fin m → ℕ}
    {f : MvPolynomial (Fin m) K} (hf : f ∈ orbitSpace q t lam) :
    f = ∑ nu ∈ orbitFin lam, (eval (bar q t nu) f / eval (bar q t nu) (E q t nu)) • E q t nu := by
  classical
  rw [← sub_eq_zero]
  refine knop_q_alg_9603028v1_thm_2_2_uniqueness hg ((totalDegree_sub _ _).trans (max_le hf.1
    ((totalDegree_finset_sum _ _).trans (Finset.sup_le fun nu hnu =>
      (totalDegree_smul_le _ _).trans ((E_mem_orbitSpace hg (mem_orbitFin.mp hnu)).1)))))
    fun mu hmu => ?_
  rw [map_sub, map_sum, sub_eq_zero]
  by_cases ho : InOrbit lam mu
  · rw [Finset.sum_eq_single mu]
    · rw [eval_smul', div_mul_cancel₀ _ (eval_E_self_ne_zero hg mu)]
    · intro nu hnu hne
      rw [eval_smul', eval_E_eq_zero hg (by rw [size_eq_of_inOrbit (mem_orbitFin.mp hnu)]; exact hmu)
        (Ne.symm hne), mul_zero]
    · intro h'
      exact absurd (mem_orbitFin.mpr ho) h'
  · rw [hf.2 mu hmu ho]
    refine (Finset.sum_eq_zero fun nu hnu => ?_).symm
    have hsz : size mu ≤ size nu := by rw [size_eq_of_inOrbit (mem_orbitFin.mp hnu)]; exact hmu
    have hne : mu ≠ nu := fun h' => ho (h' ▸ mem_orbitFin.mp hnu)
    rw [eval_smul', eval_E_eq_zero hg hsz hne, mul_zero]

/-- **Corollary 2.6** (Knop), first part: `{E_{wλ} : w ∈ W}` spans `𝒫_λ`; it is linearly
independent by `knop_q_alg_9603028v1_cor_2_6_e_linear_independent`. -/
theorem knop_q_alg_9603028v1_cor_2_6_e_span_orbit_space {q t : K} (hg : Generic q t) (lam : Fin m → ℕ) :
    orbitSpace q t lam = Submodule.span K ((fun nu => E q t nu) '' {nu | InOrbit lam nu}) := by
  refine le_antisymm (fun f hf => ?_) (Submodule.span_le.mpr ?_)
  · rw [eq_sum_E_of_mem_orbitSpace hg hf]
    exact Submodule.sum_mem _ fun nu hnu => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨nu, mem_orbitFin.mp hnu, rfl⟩)
  · rintro _ ⟨nu, hnu, rfl⟩
    exact E_mem_orbitSpace hg hnu

/-- For generic `q`, `t`, `P_λ` lies in `𝒫_λ`. -/
theorem P_mem_orbitSpace {q t : K} (hg : Generic q t) (lam : Fin m → ℕ) :
    P q t lam ∈ orbitSpace q t lam :=
  ⟨totalDegree_P_le hg lam, fun mu hmu hno => by
    rw [eval_bar_of_isSymmetric q t (isSymmetric_P hg lam)]
    refine eval_P_eq_zero hg (antitone_sortC mu) (by rw [size_sortC]; exact hmu) fun h' => ?_
    exact hno (h' ▸ inOrbit_sortC mu)⟩

/-- **Corollary 2.6** (Knop), last part: `𝒫_λ ∩ 𝒫^W = K P_λ`. -/
theorem knop_q_alg_9603028v1_cor_2_6_orbit_space_inf_sym {q t : K} (hg : Generic q t) {lam : Fin m → ℕ} (hl : Antitone lam)
    (f : MvPolynomial (Fin m) K) :
    (f ∈ orbitSpace q t lam ∧ f.IsSymmetric) ↔ ∃ c : K, f = c • P q t lam := by
  constructor
  · rintro ⟨hf, hs⟩
    exact ⟨_, eq_smul_P hg hl hs hf.1 fun mu hmu hsz hne => hf.2 mu hsz fun h' =>
      hne (eq_of_inOrbit_of_antitone hl hmu h')⟩
  · rintro ⟨c, rfl⟩
    exact ⟨(orbitSpace q t lam).smul_mem c (P_mem_orbitSpace hg lam),
      IsSymmetric.smul c (isSymmetric_P hg lam)⟩

/-- **Corollary 2.6** (Knop), `𝒫 = ⊕_λ 𝒫_λ`, the spanning half: every polynomial lies in the sum
of the `𝒫_λ` over partitions `λ`. -/
theorem knop_q_alg_9603028v1_cor_2_6_direct_sum_spanning {q t : K} (hg : Generic q t) :
    ⨆ lam : {lam : Fin m → ℕ // Antitone lam}, orbitSpace q t lam.1 = ⊤ := by
  rw [eq_top_iff, ← span_E_eq_top hg m, Submodule.span_le]
  rintro _ ⟨nu, rfl⟩
  exact Submodule.mem_iSup_of_mem ⟨sortC nu, antitone_sortC nu⟩
    (E_mem_orbitSpace hg (inOrbit_sortC nu))

/-- **Corollary 2.6** (Knop), `𝒫 = ⊕_λ 𝒫_λ`, the independence half. -/
theorem knop_q_alg_9603028v1_cor_2_6_direct_sum_independent {q t : K} (hg : Generic q t) :
    iSupIndep fun lam : {lam : Fin m → ℕ // Antitone lam} => orbitSpace q t lam.1 := by
  rw [iSupIndep_def]
  intro lam
  have hsup : (⨆ (mu : {lam : Fin m → ℕ // Antitone lam}) (_ : mu ≠ lam),
      orbitSpace q t mu.1) ≤ Submodule.span K ((fun nu => E q t nu) ''
        {nu | sortC nu ≠ lam.1}) := by
    refine iSup₂_le fun mu hmu => ?_
    rw [knop_q_alg_9603028v1_cor_2_6_e_span_orbit_space hg]
    refine Submodule.span_mono (Set.image_mono fun nu hnu => ?_)
    show sortC nu ≠ lam.1
    rw [sortC_eq_of_inOrbit hnu, sortC_of_antitone mu.2]
    exact fun h => hmu (Subtype.ext h)
  refine Disjoint.mono_right hsup ?_
  rw [knop_q_alg_9603028v1_cor_2_6_e_span_orbit_space hg]
  refine (knop_q_alg_9603028v1_cor_2_6_e_linear_independent hg m).disjoint_span_image ?_
  rw [Set.disjoint_left]
  intro nu h1 h2
  apply h2
  show sortC nu = lam.1
  rw [sortC_eq_of_inOrbit h1, sortC_of_antitone lam.2]

end Cor26

/-! ## Corollary 3.8 -/

section Cor38

variable {n : ℕ}

/-- `Ξ_p = p(Ξ_1, …, Ξ_n)` for a polynomial `p` in `n` variables. The order of the factors in
each monomial is immaterial by Corollary 3.7. -/
def XiPoly {q t : K} (hg : Generic q t) (p : MvPolynomial (Fin (n + 1)) K) :
    Module.End K (MvPolynomial (Fin (n + 1)) K) :=
  ∑ d ∈ p.support, coeff d p • ((List.finRange (n + 1)).map fun a => XiLin hg n a ^ d a).prod

theorem XiLin_pow_E {q t : K} (hg : Generic q t) (a : Fin (n + 1)) (lam : Fin (n + 1) → ℕ)
    (k : ℕ) : (XiLin hg n a ^ k) (E q t lam) = (bar q t lam a)⁻¹ ^ k • E q t lam := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, XiLin_apply, knop_q_alg_9603028v1_thm_3_6_xi_eigen hg, map_smul, ih, smul_smul,
      pow_succ, mul_comm]

/-- For generic `q`, `t`, an exponent vector `d` and a list `(a_1, …, a_k)` of indices,
`Ξ_{a_1}^{d_{a_1}} ⋯ Ξ_{a_k}^{d_{a_k}} E_λ = λ̄_{a_1}^{-d_{a_1}} ⋯ λ̄_{a_k}^{-d_{a_k}} E_λ`, with
Lean's indices: `Ξ_a = XiLin a` (Knop's `Ξ_{a+1}`) and `λ̄_a = bar q t λ a`. -/
theorem listProd_XiLin_E {q t : K} (hg : Generic q t) (d : Fin (n + 1) →₀ ℕ)
    (lam : Fin (n + 1) → ℕ) (l : List (Fin (n + 1))) :
    ((l.map fun a => XiLin hg n a ^ d a).prod) (E q t lam) =
      (l.map fun a => (bar q t lam a)⁻¹ ^ d a).prod • E q t lam := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, map_smul, XiLin_pow_E hg,
      smul_smul, List.map_cons, List.prod_cons, mul_comm]

theorem XiPoly_E {q t : K} (hg : Generic q t) (p : MvPolynomial (Fin (n + 1)) K)
    (lam : Fin (n + 1) → ℕ) :
    XiPoly hg p (E q t lam) = eval (fun a => (bar q t lam a)⁻¹) p • E q t lam := by
  rw [XiPoly, LinearMap.sum_apply, eval_eq', Finset.sum_smul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [LinearMap.smul_apply, listProd_XiLin_E hg, smul_smul, Fin.prod_univ_def]

/-- On `𝒫_λ`, `Ξ_p` is multiplication by `p(λ̄^{-1})` for symmetric `p` (Knop, proof of
Corollary 3.8). -/
theorem XiPoly_of_mem_orbitSpace {q t : K} (hg : Generic q t) {lam : Fin (n + 1) → ℕ}
    (hl : Antitone lam) {p : MvPolynomial (Fin (n + 1)) K} (hp : p.IsSymmetric)
    {f : MvPolynomial (Fin (n + 1)) K} (hf : f ∈ orbitSpace q t lam) :
    XiPoly hg p f = eval (fun a => (bar q t lam a)⁻¹) p • f := by
  rw [eq_sum_E_of_mem_orbitSpace hg hf, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun nu hnu => ?_
  have hs : sortC nu = lam := by
    rw [sortC_eq_of_inOrbit (mem_orbitFin.mp hnu), sortC_of_antitone hl]
  have e : (fun a => (bar q t nu a)⁻¹) = (fun a => (bar q t lam a)⁻¹) ∘ kPerm nu := by
    funext a
    rw [bar_eq_bar_sortC q t nu, hs]
    rfl
  have hsc : eval (fun a => (bar q t nu a)⁻¹) p = eval (fun a => (bar q t lam a)⁻¹) p := by
    rw [e, ← eval_rename, hp]
  rw [map_smul, XiPoly_E hg, hsc, smul_comm]

/-- **Corollary 3.8** (Knop). For symmetric `p`, `Ξ_p P_λ = p(λ̄^{-1}) P_λ`. -/
theorem knop_q_alg_9603028v1_cor_3_8_xi_sym_eigen {q t : K} (hg : Generic q t) {lam : Fin (n + 1) → ℕ}
    (hl : Antitone lam) {p : MvPolynomial (Fin (n + 1)) K} (hp : p.IsSymmetric) :
    XiPoly hg p (P q t lam) = eval (fun a => (bar q t lam a)⁻¹) p • P q t lam :=
  XiPoly_of_mem_orbitSpace hg hl hp (P_mem_orbitSpace hg lam)

/-- **Corollary 3.8** (Knop). For symmetric `p`, `Ξ_p` commutes with every `H_i`. -/
theorem knop_q_alg_9603028v1_cor_3_8_xi_sym_commute_hecke {q t : K} (hg : Generic q t) {p : MvPolynomial (Fin (n + 1)) K}
    (hp : p.IsSymmetric) (i : Fin n) : hecke t i * XiPoly hg p = XiPoly hg p * hecke t i := by
  refine linearMap_ext_E hg fun nu => ?_
  have hE := E_mem_orbitSpace hg (inOrbit_sortC nu)
  rw [Module.End.mul_apply, Module.End.mul_apply,
    XiPoly_of_mem_orbitSpace hg (antitone_sortC nu) hp hE,
    XiPoly_of_mem_orbitSpace hg (antitone_sortC nu) hp (hecke_mem_orbitSpace hg i hE), map_smul]

end Cor38

/-! ## Bridge to the congruences model -/

section Bridge

open MacCongruence SymFun

/-- The partition `μ` as a composition with `N` parts, `(μ_1, …, μ_N)`. -/
def ydFun (N : ℕ) (mu : YoungDiagram) : Fin N → ℕ := fun i => mu.rowLen i

/-- `(μ_1, …, μ_N)` is weakly decreasing. -/
theorem antitone_ydFun (N : ℕ) (mu : YoungDiagram) : Antitone (ydFun N mu) :=
  fun _ _ hab => mu.rowLen_anti _ _ hab

/-- For `ℓ(μ) ≤ N`, the composition `(μ_1, …, μ_N)` has size `|μ|`. -/
theorem size_ydFun {N : ℕ} {mu : YoungDiagram} (h : mu.length ≤ N) : size (ydFun N mu) = mu.size := by
  rw [YoungDiagram.size_eq_sum_rowLen, sum_range_length_eq mu (fun _ r => r) (fun _ => rfl) h,
    size, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- For a partition `μ` with `ℓ(μ) ≤ N`, Knop's point `μ̄` is the point `knopPoint N μ`. -/
theorem bar_ydFun (N : ℕ) (mu : YoungDiagram) :
    bar macQ macT (ydFun N mu) = knopPoint N mu := by
  funext i
  rw [bar_of_antitone _ _ (antitone_ydFun N mu)]
  rfl

theorem yd_eq_of_rowLen {mu nu : YoungDiagram} (h : ∀ i, mu.rowLen i = nu.rowLen i) : mu = nu := by
  refine YoungDiagram.ext (Finset.ext fun c => ?_)
  obtain ⟨i, j⟩ := c
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen, h]

/-- The Young diagram of a partition `ν` with `N` parts. -/
def ydOfFun {N : ℕ} (nu : Fin N → ℕ) (hnu : Antitone nu) : YoungDiagram :=
  ShiftedInterp.ydOfAntitone (fun i => if h : i < N then nu ⟨i, h⟩ else 0) (by
    intro _ _ hab
    simp only
    split_ifs with h1 h2 h2
    · exact hnu (Fin.mk_le_mk.mpr hab)
    · omega
    · exact Nat.zero_le _
    · exact le_rfl) N

/-- For a weakly decreasing `ν : Fin N → ℕ` (a partition with `N` parts, some may be `0`), the
first `N` row lengths of its Young diagram are `ν`. -/
theorem ydFun_ydOfFun {N : ℕ} {nu : Fin N → ℕ} (hnu : Antitone nu) :
    ydFun N (ydOfFun nu hnu) = nu := by
  funext i
  exact (ShiftedInterp.rowLen_ydOfAntitone i.isLt).trans (dif_pos i.isLt)

/-- The Young diagram of a weakly decreasing `ν : Fin N → ℕ` (some parts may be `0`) has length at
most `N`. -/
theorem length_ydOfFun_le {N : ℕ} {nu : Fin N → ℕ} (hnu : Antitone nu) :
    (ydOfFun nu hnu).length ≤ N :=
  ShiftedInterp.length_ydOfAntitone_le _ _ N

/-- **Bridge.** For a partition `μ` with `ℓ(μ) ≤ N`, the image `φ_N(J#_μ)` of the integral
shifted Macdonald function in `N` variables is the multiple
`J#_μ(q^μ) / P_μ(μ̄) · P_μ` of Knop's symmetric interpolation polynomial `P_μ` of
Theorem 2.4 (b), with `q = macQ`, `t = macT` and `z = Y`. Here `φ_N` sends `p°_k` to
`p_k(Y_0, …, Y_{N-1}) - Σ_{i<N} t^{-k i}` (`MacShiftLaurent.lean`). -/
theorem toPoly_shiftedMacJ_eq_smul_P {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {N : ℕ} (mu : YoungDiagram) (hmu : mu.length ≤ N) :
    toPoly N (constShift (rhoPowerSum N) (Js mu)) =
      (shiftedEval mu (Js mu) / eval (bar macQ macT (ydFun N mu)) (P macQ macT (ydFun N mu))) •
        P macQ macT (ydFun N mu) := by
  have hg := generic_macQ_macT
  have hsz := size_ydFun hmu
  have h := eq_smul_P hg (antitone_ydFun N mu) (ShiftedInterp.isSymmetric_toPoly N _)
    (f := toPoly N (constShift (rhoPowerSum N) (Js mu)))
    ((ShiftedInterp.totalDegree_toPoly_le (degLE_constShift _ (hJs.deg mu))).trans hsz.ge)
    (fun nu hnu hsz' hne => by
      rw [← ydFun_ydOfFun hnu, bar_ydFun, eval_knopPoint (length_ydOfFun_le hnu)]
      refine hJs.vanish mu _ (fun h' => hne ?_) ?_
      · rw [← ydFun_ydOfFun hnu, h']
      · rw [← size_ydFun (length_ydOfFun_le hnu), ydFun_ydOfFun hnu, ← hsz]
        exact hsz')
  rw [h, bar_ydFun, eval_knopPoint hmu]

/-- The scalar of the bridge is nonzero: `J#_μ(q^μ) ≠ 0` and `P_μ(μ̄) ≠ 0`. -/
theorem bridge_scalar_ne_zero {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {N : ℕ} (mu : YoungDiagram) :
    shiftedEval mu (Js mu) / eval (bar macQ macT (ydFun N mu)) (P macQ macT (ydFun N mu)) ≠ 0 := by
  rw [hJs.diag]
  exact div_ne_zero (mul_ne_zero (ShiftedInterp.uFactor_ne_zero mu)
    (ShiftedInterp.macNorm_ne_zero mu)) (eval_P_self_ne_zero generic_macQ_macT (antitone_ydFun N mu))

end Bridge

end KnopInterp
