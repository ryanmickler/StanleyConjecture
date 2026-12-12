import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import StanleyConj.MacdonaldOperator
import StanleyConj.KernelSymmetry
import StanleyConj.GMonomial

/-!
# The kernel identity for Macdonald's operator `D_n^1`

This file proves the kernel identity of Macdonald VI (3.12) for the operator `D_n^1`, written in
the bases `(g_λ)` and `(m_λ)`. It is the form of the identity used for the self-adjointness of
`D_n^1` (VI (3.11)), and it is used in `MacdonaldExists.lean` and `SchurFacts.lean`.

**Sources.**
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): VI (2.8) for `g_k`
  (p. 311), VI §2, Example 1 (p. 314), VI (3.4) and (3.5) for `D_n^1` and `A_i(x; t)` (p. 315),
  VI (3.11) and (3.12) (p. 317). The proof below is not Macdonald's: it goes through the symmetry
  of the kernel sum of `KernelSymmetry.lean`.

**Statement.** Let `F` be a field of characteristic
`0`, `q, t ∈ F` with `q^r ≠ 1` for every `r ≥ 1` and `t ≠ 0`. For a partition `μ` of length at
most `n`,

`D_n^1 g_μ(x_1, …, x_n) = Σ_λ d_{λμ} g_λ(x_1, …, x_n)`,

the sum over the partitions `λ` of `|μ|` of length at most `n`, where `d_{λμ}` is the
coefficient of `x^μ` in `D_n^1 m_λ(x_1, …, x_n)` (`SymFun.macdonald1995_vi_eq_3_12_kernel_identity_r_1_g_basis`).

Notation. `R = F[x_1, …, x_n]`, `S = R⟦y_1, …, y_n⟧`, `G(z) = Σ_k c_k z^k` with
`c_k = (t; q)_k / (q; q)_k`, and `T_{u,x_i}`, `T_{u,y_j}` are the substitutions `x_i ↦ u x_i`,
`y_j ↦ u y_j`. The kernel is `K = Π_j Σ_k g_k(x) y_j^k ∈ S` (`kerK`), so the coefficient of `y^b`
in `K` is `g_b(x) = Π_j g_{b_j}(x)`. By Macdonald VI §2, Example 1 (`macdonald1995_vi_ex_2_1_g_monomial_expansion`),
`Σ_k g_k(x) z^k = Π_i G(x_i z)` (`gSer_eq_prod`), so `K = Π_{i,j} G(x_i y_j)`.

Proof.
1. The `q`-difference equation `coeff_toPoly_gFun_shift` gives
   `T_{q,x_i} K · Π_j (1 - t x_i y_j) = K · Π_j (1 - x_i y_j)` (`kerK_shX`). The relation
   `G(q z) (1 - t z) = G(z) (1 - z)` (`qbinCoef_succ`) and `gSer_eq_prod` give
   `T_{q,y_j} K · Π_i (1 - t x_i y_j) = K · Π_i (1 - x_i y_j)` (`kerK_shY`).
2. In the fraction field of `S` (a domain), `kernelSum_symm` and
   `a_δ(x) A_i(x; t) = T_{t,x_i} a_δ(x)` (`prod_Ioi_sub_update`) give
   `a_δ(y) M_x = a_δ(x) M_y` (`vdY_mul_kerMx`), where
   `M_x = Σ_i T_{t,x_i} a_δ(x) Π_j (1 - x_i y_j) Π_{k ≠ i} Π_j (1 - t x_k y_j)` and `M_y` is
   the same with `x` and `y` exchanged.
3. With `P = Π_{i,j} (1 - t x_i y_j)`, `N_x = Σ_i T_{t,x_i} a_δ(x) T_{q,x_i} K` and
   `N_y = Σ_j T_{t,y_j} a_δ(y) T_{q,y_j} K`, step 1 gives `P N_x = K M_x` and `P N_y = K M_y`.
   Since `P ≠ 0`, `a_δ(y) N_x = a_δ(x) N_y`.
4. The coefficient of `y^b` in `N_x` is `a_δ(x) D_n^1 g_b(x)`. The part of `K` of degree `m` in
   `y` is `Σ_{|λ| = m} g_λ(x) m_λ(y)`, so the part of `N_y` of degree `m + deg a_δ` is
   `a_δ(y) Σ_{|λ| = m} g_λ(x) D_n^1 m_λ(y)`. Cancelling `a_δ(x)` and `a_δ(y)` and taking the
   coefficient of `y^μ` gives the result.
-/

open Finset MvPolynomial

noncomputable section

namespace SymFun

/-! ### Vandermonde products under the substitution of one variable -/

section Vandermonde

variable {K : Type*} [Field K] {n : ℕ}

/-- Let `v` be injective and `v' = update v i w`. Then `Π_{k<l} (v'_k - v'_l)` equals
`Π_{k<l} (v_k - v_l) · Π_{j ≠ i} (w - v_j) / (v_i - v_j)`. For `w = t v_i` the last product is
`A_i(v; t)` of Macdonald VI (3.5) (`kernelCoeff`). -/
theorem prod_Ioi_sub_update {v : Fin n → K} (hv : Function.Injective v) (i : Fin n) (w : K) :
    ∏ k : Fin n, ∏ l ∈ Ioi k, (Function.update v i w k - Function.update v i w l) =
      (∏ k : Fin n, ∏ l ∈ Ioi k, (v k - v l)) * ∏ j ∈ univ.erase i, (w - v j) / (v i - v j) := by
  classical
  set ρ : Fin n → K := fun j => (w - v j) / (v i - v j) with hρ
  have hne : ∀ {a b : Fin n}, a ≠ b → v a - v b ≠ 0 := fun h => sub_ne_zero.mpr (hv.ne h)
  have hfac : ∀ k : Fin n, ∀ l ∈ Ioi k, Function.update v i w k - Function.update v i w l =
      (v k - v l) * ((if k = i then ρ l else 1) * (if l = i then ρ k else 1)) := by
    intro k l hl
    have hkl : k < l := mem_Ioi.mp hl
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self, Function.update_of_ne hkl.ne', if_pos rfl, if_neg hkl.ne',
        mul_one, hρ]
      field_simp [hne hkl.ne]
    · by_cases hl' : l = i
      · subst hl'
        rw [Function.update_self, Function.update_of_ne hk, if_neg hk, if_pos rfl, one_mul, hρ]
        field_simp [hne hkl.ne, hne hkl.ne']
        ring
      · rw [Function.update_of_ne hk, Function.update_of_ne hl', if_neg hk, if_neg hl', mul_one,
          mul_one]
  rw [prod_congr rfl fun k _ => prod_congr rfl (hfac k)]
  simp only [prod_mul_distrib]
  congr 1
  have h1 : ∏ k : Fin n, ∏ l ∈ Ioi k, (if k = i then ρ l else 1) = ∏ l ∈ Ioi i, ρ l := by
    rw [prod_eq_single i]
    · simp only [if_true]
    · intro k _ hk
      simp only [if_neg hk, prod_const_one]
    · intro h
      exact absurd (mem_univ i) h
  have h2 : ∏ k : Fin n, ∏ l ∈ Ioi k, (if l = i then ρ k else 1) = ∏ k ∈ Iio i, ρ k := by
    simp only [prod_ite_eq', mem_Ioi]
    rw [← prod_filter]
    congr 1
    ext k
    simp
  rw [h1, h2, ← prod_union]
  · congr 1
    ext j
    simp only [mem_union, mem_Ioi, mem_Iio, mem_erase, mem_univ, and_true]
    constructor
    · rintro (h | h)
      · exact h.ne'
      · exact h.ne
    · intro h
      rcases lt_or_gt_of_ne h with h' | h'
      · exact Or.inr h'
      · exact Or.inl h'
  · rw [disjoint_left]
    intro j hj hj'
    exact lt_asymm (mem_Ioi.mp hj) (mem_Iio.mp hj')

end Vandermonde

/-! ### Products of power series in separate variables -/

section Tensor

variable {A : Type*} [CommRing A] {n : ℕ}

/-- For `f_0, …, f_{n-1} ∈ A⟦z⟧`, the power series `Π_j f_j(y_j)` in `y_0, …, y_{n-1}`: the
coefficient of `y^b` is `Π_j [z^{b_j}] f_j`. -/
def tens (f : Fin n → PowerSeries A) : MvPowerSeries (Fin n) A :=
  fun b => ∏ j, PowerSeries.coeff (b j) (f j)

theorem coeff_tens (f : Fin n → PowerSeries A) (b : Fin n →₀ ℕ) :
    MvPowerSeries.coeff b (tens f) = ∏ j, PowerSeries.coeff (b j) (f j) := rfl

/-- `tens` is multiplicative: `Π_j (f_j g_j)(y_j) = Π_j f_j(y_j) · Π_j g_j(y_j)`. -/
theorem tens_mul (f g : Fin n → PowerSeries A) : tens (f * g) = tens f * tens g := by
  classical
  ext b
  rw [MvPowerSeries.coeff_mul, coeff_tens]
  simp only [Pi.mul_apply, PowerSeries.coeff_mul, coeff_tens]
  rw [prod_univ_sum]
  refine sum_nbij'
    (fun P => (Finsupp.equivFunOnFinite.symm fun j => (P j).1,
      Finsupp.equivFunOnFinite.symm fun j => (P j).2))
    (fun p j => (p.1 j, p.2 j)) ?_ ?_ ?_ ?_ ?_
  · intro P hP
    rw [Fintype.mem_piFinset] at hP
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ext j
    simpa [Finset.HasAntidiagonal.mem_antidiagonal] using hP j
  · intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← Finsupp.add_apply, hp]
  · intro P _
    funext j
    simp
  · intro p _
    ext j <;> simp
  · intro P _
    rw [← prod_mul_distrib]
    simp

theorem tens_one : tens (1 : Fin n → PowerSeries A) = 1 := by
  classical
  ext b
  rw [coeff_tens, MvPowerSeries.coeff_one]
  simp only [Pi.one_apply, PowerSeries.coeff_one]
  rw [Finset.prod_boole]
  by_cases hb : b = 0
  · subst hb
    simp
  · rw [if_neg hb, if_neg]
    intro h
    exact hb (Finsupp.ext fun j => h j (mem_univ j))

theorem tens_prod {ι : Type*} (s : Finset ι) (f : ι → Fin n → PowerSeries A) :
    tens (∏ i ∈ s, f i) = ∏ i ∈ s, tens (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tens_one]
  | insert _ _ ha ih => rw [prod_insert ha, prod_insert ha, tens_mul, ih]

theorem coeff_tens_update (f : Fin n → PowerSeries A) (j : Fin n) (φ : PowerSeries A)
    (b : Fin n →₀ ℕ) :
    MvPowerSeries.coeff b (tens (Function.update f j φ)) =
      PowerSeries.coeff (b j) φ * ∏ k ∈ univ.erase j, PowerSeries.coeff (b k) (f k) := by
  classical
  rw [coeff_tens, ← mul_prod_erase univ _ (mem_univ j), Function.update_self]
  congr 1
  exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]

/-- `b` vanishes off `j` exactly when `b = single j (b j)`. -/
theorem forall_erase_eq_zero_iff {b : Fin n →₀ ℕ} {j : Fin n} :
    (∀ k ∈ univ.erase j, b k = 0) ↔ b = Finsupp.single j (b j) := by
  constructor
  · intro h
    ext k
    by_cases hk : k = j
    · subst hk
      simp
    · rw [Finsupp.single_eq_of_ne' (Ne.symm hk)]
      exact h k (mem_erase.mpr ⟨hk, mem_univ k⟩)
  · intro h k hk
    rw [h, Finsupp.single_eq_of_ne' (ne_of_mem_erase hk).symm]

/-- The substitution `z ↦ y_j`, from `A⟦z⟧` to `A⟦y_0, …, y_{n-1}⟧`. -/
def emb (j : Fin n) : PowerSeries A →+* MvPowerSeries (Fin n) A where
  toFun φ := tens (Function.update 1 j φ)
  map_one' := by
    show tens (Function.update 1 j 1) = 1
    rw [Function.update_one]
    exact tens_one
  map_mul' φ ψ := by
    rw [← tens_mul, ← Function.update_mul, mul_one]
  map_zero' := by
    ext b
    rw [coeff_tens_update, map_zero, zero_mul, map_zero]
  map_add' φ ψ := by
    ext b
    rw [map_add, coeff_tens_update, coeff_tens_update, coeff_tens_update, map_add, add_mul]

theorem emb_apply (j : Fin n) (φ : PowerSeries A) : emb j φ = tens (Function.update 1 j φ) :=
  rfl

theorem coeff_emb (j : Fin n) (φ : PowerSeries A) (b : Fin n →₀ ℕ) :
    MvPowerSeries.coeff b (emb j φ) =
      if b = Finsupp.single j (b j) then PowerSeries.coeff (b j) φ else 0 := by
  classical
  rw [emb_apply, coeff_tens_update]
  simp only [Pi.one_apply, PowerSeries.coeff_one]
  rw [Finset.prod_boole]
  by_cases h : ∀ k ∈ univ.erase j, b k = 0
  · rw [if_pos h, if_pos (forall_erase_eq_zero_iff.mp h), mul_one]
  · rw [if_neg h, if_neg (mt forall_erase_eq_zero_iff.mpr h), mul_zero]

theorem emb_C (j : Fin n) (a : A) : emb j (PowerSeries.C a) = MvPowerSeries.C a := by
  classical
  ext b
  rw [coeff_emb, MvPowerSeries.coeff_C, PowerSeries.coeff_C]
  by_cases hb : b = 0
  · subst hb
    simp
  · rw [if_neg hb]
    split_ifs with h1 h2
    · exact absurd (h1.trans (by rw [h2, Finsupp.single_zero])) hb
    · rfl
    · rfl

theorem emb_X (j : Fin n) : emb j (PowerSeries.X : PowerSeries A) = MvPowerSeries.X j := by
  classical
  ext b
  rw [coeff_emb, MvPowerSeries.coeff_X, PowerSeries.coeff_X]
  by_cases hb : b = Finsupp.single j 1
  · rw [if_pos hb]
    subst hb
    simp
  · rw [if_neg hb]
    split_ifs with h1 h2
    · exact absurd (h1.trans (by rw [h2])) hb
    · rfl
    · rfl

/-- `Π_j f(y_j) = Π_j emb j f`. -/
theorem tens_const (φ : PowerSeries A) : tens (fun _ : Fin n => φ) = ∏ j, emb j φ := by
  classical
  have h : (fun _ : Fin n => φ) = ∏ j, Function.update (1 : Fin n → PowerSeries A) j φ := by
    funext k
    rw [prod_apply, prod_eq_single k]
    · rw [Function.update_self]
    · intro j _ hj
      rw [Function.update_of_ne (Ne.symm hj)]
      rfl
    · intro h
      exact absurd (mem_univ k) h
  rw [h, tens_prod]
  rfl

end Tensor

/-! ### The substitution `y_j ↦ u y_j` -/

section Rescale

variable {σ A : Type*} [CommRing A]

/-- The function underlying `rescaleVar`. -/
def rescaleVarFun (u : A) (j : σ) (f : MvPowerSeries σ A) : MvPowerSeries σ A :=
  fun b => u ^ (b j) * MvPowerSeries.coeff b f

/-- The substitution `y_j ↦ u y_j`: it multiplies the coefficient of `y^b` by `u^{b_j}`. -/
def rescaleVar (u : A) (j : σ) : MvPowerSeries σ A →+* MvPowerSeries σ A where
  toFun := rescaleVarFun u j
  map_one' := by
    classical
    ext b
    show u ^ (b j) * MvPowerSeries.coeff b 1 = MvPowerSeries.coeff b 1
    rw [MvPowerSeries.coeff_one]
    split_ifs with h
    · rw [h]
      simp
    · rw [mul_zero]
  map_mul' f g := by
    classical
    ext b
    show u ^ (b j) * MvPowerSeries.coeff b (f * g) =
      MvPowerSeries.coeff b (rescaleVarFun u j f * rescaleVarFun u j g)
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    show u ^ (b j) * _ = (u ^ (p.1 j) * _) * (u ^ (p.2 j) * _)
    rw [← hp, Finsupp.add_apply, pow_add]
    ring
  map_zero' := by
    ext b
    show u ^ (b j) * MvPowerSeries.coeff b 0 = MvPowerSeries.coeff b 0
    rw [map_zero, mul_zero]
  map_add' f g := by
    ext b
    show u ^ (b j) * MvPowerSeries.coeff b (f + g) =
      u ^ (b j) * MvPowerSeries.coeff b f + u ^ (b j) * MvPowerSeries.coeff b g
    rw [map_add, mul_add]

theorem coeff_rescaleVar (u : A) (j : σ) (f : MvPowerSeries σ A) (b : σ →₀ ℕ) :
    MvPowerSeries.coeff b (rescaleVar u j f) = u ^ (b j) * MvPowerSeries.coeff b f := rfl

end Rescale

/-! ### The series `Σ_k g_k(x) z^k` in one variable `z` -/

section Univariate

/-- `1 - c z`. -/
def linSer {A : Type*} [CommRing A] (c : A) : PowerSeries A :=
  1 - PowerSeries.C c * PowerSeries.X

/-- The constant coefficient of `f · (1 - c z)` is the constant coefficient of `f`. -/
theorem coeff_zero_mul_linSer {A : Type*} [CommRing A] (f : PowerSeries A) (c : A) :
    PowerSeries.coeff 0 (f * linSer c) = PowerSeries.coeff 0 f := by
  rw [linSer, show f * (1 - PowerSeries.C c * PowerSeries.X) =
    f - PowerSeries.C c * (f * PowerSeries.X) by ring, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_zero_mul_X, mul_zero, sub_zero]

/-- The coefficient of `z^{k+1}` in `f · (1 - c z)` is `[z^{k+1}] f - c [z^k] f`. -/
theorem coeff_succ_mul_linSer {A : Type*} [CommRing A] (f : PowerSeries A) (c : A) (k : ℕ) :
    PowerSeries.coeff (k + 1) (f * linSer c) =
      PowerSeries.coeff (k + 1) f - c * PowerSeries.coeff k f := by
  rw [linSer, show f * (1 - PowerSeries.C c * PowerSeries.X) =
    f - PowerSeries.C c * (f * PowerSeries.X) by ring, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_mul_X]

variable {F : Type*} [Field F] {n : ℕ}

/-- `g_k(x_1, …, x_n)`. -/
def gx (q t : F) (n k : ℕ) : MvPolynomial (Fin n) F := toPoly n (gFun q t k)

/-- `Σ_k g_k(x_1, …, x_n) z^k`. -/
def gSer (q t : F) (n : ℕ) : PowerSeries (MvPolynomial (Fin n) F) := PowerSeries.mk (gx q t n)

/-- `G(x_i z) = Σ_k c_k x_i^k z^k` with `c_k = (t; q)_k / (q; q)_k` (`qbinCoef`). -/
def gOneSer (q t : F) (i : Fin n) : PowerSeries (MvPolynomial (Fin n) F) :=
  PowerSeries.mk fun k => C (qbinCoef q t k) * X i ^ k

theorem qShift_eq_shiftOp (q : F) (i : Fin n) : qShift q i = shiftOp q {i} := by
  refine MvPolynomial.algHom_ext fun j => ?_
  rw [qShift, shiftOp, aeval_X, aeval_X]
  simp only [Finset.mem_singleton]

theorem gx_zero (q t : F) : gx q t n 0 = 1 := by
  rw [gx, gFun_zero, map_one]

variable [CharZero F] {q t : F}

/-- `T_{q,x_i} G(x; z) · (1 - t x_i z) = G(x; z) (1 - x_i z)` for `G(x; z) = Σ_k g_k(x) z^k`.
On the coefficient of `z^{k+1}` this is the `q`-difference equation
`coeff_toPoly_gFun_shift`. -/
theorem gSer_shift (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) (i : Fin n) :
    PowerSeries.map (shiftOp q {i}).toRingHom (gSer q t n) * linSer (C t * X i) =
      gSer q t n * linSer (X i) := by
  refine PowerSeries.ext fun k => ?_
  cases k with
  | zero =>
    rw [coeff_zero_mul_linSer, coeff_zero_mul_linSer, PowerSeries.coeff_map]
    simp only [gSer, PowerSeries.coeff_mk, gx_zero, map_one]
  | succ k =>
    rw [coeff_succ_mul_linSer, coeff_succ_mul_linSer, PowerSeries.coeff_map,
      PowerSeries.coeff_map]
    simp only [gSer, PowerSeries.coeff_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have h := coeff_toPoly_gFun_shift (t := t) hq i (k := k + 1) (by omega)
    rw [Nat.add_sub_cancel, qShift_eq_shiftOp] at h
    simp only [gx]
    linear_combination h

/-- `Σ_k g_k(x) z^k = Π_i G(x_i z)` (Macdonald VI §2, Example 1, `macdonald1995_vi_ex_2_1_g_monomial_expansion`). -/
theorem gSer_eq_prod (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) : gSer q t n = ∏ i, gOneSer q t i := by
  classical
  refine PowerSeries.ext fun k => ?_
  rw [PowerSeries.coeff_prod]
  simp only [gSer, gOneSer, PowerSeries.coeff_mk]
  have hmon : ∀ l : Fin n →₀ ℕ,
      ∏ i, (C (qbinCoef q t (l i)) * X i ^ (l i) : MvPolynomial (Fin n) F) =
        monomial l (∏ i, qbinCoef q t (l i)) := by
    intro l
    rw [prod_mul_distrib, ← map_prod, monomial_eq,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [hmon]
  ext α
  rw [gx, macdonald1995_vi_ex_2_1_g_monomial_expansion hq, coeff_sum]
  simp only [coeff_monomial]
  rw [sum_ite_eq']
  simp only [mem_finsuppAntidiag, subset_univ, and_true, degree_eq_sum_univ]

omit [CharZero F] in
/-- `G(q x_i z) (1 - t x_i z) = G(x_i z) (1 - x_i z)`, from `qbinCoef_succ`. -/
theorem gOneSer_rescale (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) (i : Fin n) :
    PowerSeries.rescale (C q) (gOneSer q t i) * linSer (C t * X i) =
      gOneSer q t i * linSer (X i) := by
  refine PowerSeries.ext fun k => ?_
  cases k with
  | zero =>
    rw [coeff_zero_mul_linSer, coeff_zero_mul_linSer, PowerSeries.coeff_rescale]
    simp [gOneSer, qbinCoef_zero]
  | succ k =>
    rw [coeff_succ_mul_linSer, coeff_succ_mul_linSer, PowerSeries.coeff_rescale,
      PowerSeries.coeff_rescale]
    simp only [gOneSer, PowerSeries.coeff_mk]
    have h := congrArg (C : F → MvPolynomial (Fin n) F) (qbinCoef_succ t hq k)
    simp only [map_mul, map_sub, map_one, map_pow] at h
    linear_combination (-(X i ^ (k + 1))) * h

/-- `G(x; q z) Π_i (1 - t x_i z) = G(x; z) Π_i (1 - x_i z)` for `G(x; z) = Σ_k g_k(x) z^k`. -/
theorem gSer_rescale (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) :
    PowerSeries.rescale (C q) (gSer q t n) * ∏ i, linSer (C t * X i) =
      gSer q t n * ∏ i, linSer (X i) := by
  rw [gSer_eq_prod hq, map_prod, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => gOneSer_rescale hq i

end Univariate

/-! ### The kernel `K = Π_{i,j} G(x_i y_j)` and its functional equations -/

section KernelSeries

variable {F : Type*} [Field F] {n : ℕ}

/-- `R⟦y_1, …, y_n⟧` with `R = F[x_1, …, x_n]`. -/
abbrev SerXY (F : Type*) [Field F] (n : ℕ) := MvPowerSeries (Fin n) (MvPolynomial (Fin n) F)

/-- `g_b(x) = Π_j g_{b_j}(x_1, …, x_n)` for an exponent vector `b`. -/
def gVec (q t : F) (b : Fin n →₀ ℕ) : MvPolynomial (Fin n) F := ∏ j, gx q t n (b j)

/-- The kernel `K = Σ_b g_b(x) y^b`, which is `Π_{i,j} G(x_i y_j)` (`gSer_eq_prod`). -/
def kerK (q t : F) (n : ℕ) : SerXY F n := tens fun _ => gSer q t n

theorem coeff_kerK (q t : F) (b : Fin n →₀ ℕ) :
    MvPowerSeries.coeff b (kerK q t n) = gVec q t b := by
  simp only [kerK, coeff_tens, gSer, PowerSeries.coeff_mk, gVec]

/-- `T_{u,x_i}`, acting on the coefficients in `R`. -/
def shX (u : F) (i : Fin n) : SerXY F n →+* SerXY F n :=
  MvPowerSeries.map (σ := Fin n) (shiftOp u {i}).toRingHom

/-- `T_{u,y_j}`. -/
def shY (u : F) (j : Fin n) : SerXY F n →+* SerXY F n := rescaleVar (C u) j

theorem coeff_shX (u : F) (i : Fin n) (f : SerXY F n) (b : Fin n →₀ ℕ) :
    MvPowerSeries.coeff b (shX u i f) = shiftOp u {i} (MvPowerSeries.coeff b f) :=
  MvPowerSeries.coeff_map _ _ _

theorem coeff_shY (u : F) (j : Fin n) (f : SerXY F n) (b : Fin n →₀ ℕ) :
    MvPowerSeries.coeff b (shY u j f) = C u ^ (b j) * MvPowerSeries.coeff b f := rfl

/-- `Π_j (1 - u x_i y_j)`. -/
def exS (u : F) (i : Fin n) : SerXY F n := tens fun _ => linSer (C u * X i)

/-- `Π_i (1 - u x_i y_j)`. -/
def eyS (u : F) (j : Fin n) : SerXY F n := emb j (∏ i, linSer (C u * X i))

theorem shX_tens (u : F) (i : Fin n) (f : Fin n → PowerSeries (MvPolynomial (Fin n) F)) :
    shX u i (tens f) = tens fun j => PowerSeries.map (shiftOp u {i}).toRingHom (f j) := by
  refine MvPowerSeries.ext fun b => ?_
  rw [coeff_shX, coeff_tens, coeff_tens, map_prod]
  simp only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

theorem shY_tens (u : F) (j : Fin n) (f : Fin n → PowerSeries (MvPolynomial (Fin n) F)) :
    shY u j (tens f) = tens (Function.update f j (PowerSeries.rescale (C u) (f j))) := by
  classical
  refine MvPowerSeries.ext fun b => ?_
  rw [coeff_shY, coeff_tens_update, coeff_tens, PowerSeries.coeff_rescale,
    ← mul_prod_erase univ _ (mem_univ j), mul_assoc]

variable [CharZero F] {q t : F}

/-- `T_{q,x_i} K · Π_j (1 - t x_i y_j) = K · Π_j (1 - x_i y_j)`. -/
theorem kerK_shX (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) (i : Fin n) :
    shX q i (kerK q t n) * exS t i = kerK q t n * exS 1 i := by
  rw [kerK, shX_tens, exS, exS, ← tens_mul, ← tens_mul]
  refine congrArg tens (funext fun j => ?_)
  simp only [Pi.mul_apply, map_one, one_mul]
  exact gSer_shift hq i

/-- `T_{q,y_j} K · Π_i (1 - t x_i y_j) = K · Π_i (1 - x_i y_j)`. -/
theorem kerK_shY (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) (j : Fin n) :
    shY q j (kerK q t n) * eyS t j = kerK q t n * eyS 1 j := by
  classical
  have hK : kerK q t n = tens (Function.update (fun _ => gSer q t n) j (gSer q t n)) := by
    rw [kerK]
    refine congrArg tens (funext fun k => ?_)
    by_cases hk : k = j
    · subst hk
      rw [Function.update_self]
    · rw [Function.update_of_ne hk]
  have hL : shY q j (kerK q t n) * eyS t j = tens (Function.update ((fun _ => gSer q t n) * 1) j
      (PowerSeries.rescale (C q) (gSer q t n) * ∏ i, linSer (C t * X i))) := by
    rw [hK, shY_tens, Function.update_idem, Function.update_self, eyS, emb_apply, ← tens_mul,
      ← Function.update_mul]
  have hR : kerK q t n * eyS 1 j = tens (Function.update ((fun _ => gSer q t n) * 1) j
      (gSer q t n * ∏ i, linSer (C 1 * X i))) := by
    rw [hK, eyS, emb_apply, ← tens_mul, ← Function.update_mul]
  rw [hL, hR]
  simp only [map_one, one_mul]
  rw [gSer_rescale hq]

end KernelSeries

/-! ### The products `Π_j (1 - u x_i y_j)`, `Π_i (1 - u x_i y_j)` and the polynomials in `y` -/

section Products

variable {F : Type*} [Field F] {n : ℕ}

theorem emb_linSer {A : Type*} [CommRing A] (j : Fin n) (c : A) :
    emb j (linSer c) = 1 - MvPowerSeries.C c * MvPowerSeries.X j := by
  rw [linSer, map_sub, map_one, map_mul, emb_C, emb_X]

theorem exS_eq (u : F) (i : Fin n) :
    exS u i = ∏ j, (1 - MvPowerSeries.C (C u * X i) * MvPowerSeries.X j) := by
  rw [exS, tens_const]
  exact prod_congr rfl fun j _ => emb_linSer j _

theorem eyS_eq (u : F) (j : Fin n) :
    eyS u j = ∏ i, (1 - MvPowerSeries.C (C u * X i) * MvPowerSeries.X j) := by
  rw [eyS, map_prod]
  exact prod_congr rfl fun i _ => emb_linSer j _

/-- `Π_i Π_j (1 - u x_i y_j)` as a product of series in separate variables. -/
theorem prod_exS (u : F) :
    ∏ i, exS u i = tens (fun _ : Fin n => ∏ i, linSer (C u * X i)) := by
  simp only [exS]
  rw [← tens_prod]
  refine congrArg tens (funext fun j => ?_)
  rw [prod_apply]

/-- `Π_j Π_i (1 - u x_i y_j)` as a product of series in separate variables. -/
theorem prod_eyS (u : F) :
    ∏ j, eyS u j = tens (fun _ : Fin n => ∏ i, linSer (C u * X i)) := by
  rw [tens_const]
  rfl

theorem constantCoeff_prod_exS (u : F) :
    MvPowerSeries.constantCoeff (∏ i, exS u i : SerXY F n) = 1 := by
  rw [map_prod]
  refine prod_eq_one fun i _ => ?_
  rw [exS_eq, map_prod]
  refine prod_eq_one fun j _ => ?_
  simp

/-- `p(x_1, …, x_n) ↦ p(y_1, …, y_n)`, from `F[x]` to `R⟦y⟧`. -/
def iotaY : MvPolynomial (Fin n) F →+* SerXY F n :=
  (MvPowerSeries.map (σ := Fin n) (C : F →+* MvPolynomial (Fin n) F)).comp
    MvPolynomial.coeToMvPowerSeries.ringHom

theorem coeff_iotaY (p : MvPolynomial (Fin n) F) (b : Fin n →₀ ℕ) :
    MvPowerSeries.coeff b (iotaY p) = C (MvPolynomial.coeff b p) := by
  rw [iotaY, RingHom.comp_apply, MvPowerSeries.coeff_map,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_coe]

theorem iotaY_X (k : Fin n) : iotaY (X k : MvPolynomial (Fin n) F) = MvPowerSeries.X k := by
  rw [iotaY, RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_X, MvPowerSeries.map_X]

theorem iotaY_C (a : F) :
    iotaY (C a : MvPolynomial (Fin n) F) = MvPowerSeries.C (C a) := by
  rw [iotaY, RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_C, MvPowerSeries.map_C]

/-- For a polynomial `p ∈ F[x]`, the substitution `y_j ↦ u y_j` applied to `p(y_1, …, y_n)` gives
`(T_{u,x_j} p)(y_1, …, y_n)`: `T_{u,y_j} p(y) = (T_{u,x_j} p)(y)`. -/
theorem shY_iotaY (u : F) (j : Fin n) (p : MvPolynomial (Fin n) F) :
    shY u j (iotaY p) = iotaY (shiftOp u {j} p) := by
  refine MvPowerSeries.ext fun b => ?_
  rw [coeff_shY, coeff_iotaY, coeff_iotaY, coeff_shiftOp, sum_singleton, map_mul, map_pow]

theorem shY_C (u : F) (j : Fin n) (r : MvPolynomial (Fin n) F) :
    shY u j (MvPowerSeries.C r) = MvPowerSeries.C r := by
  classical
  refine MvPowerSeries.ext fun b => ?_
  rw [coeff_shY, MvPowerSeries.coeff_C]
  split_ifs with h
  · rw [h]
    simp
  · rw [mul_zero]

variable (F n) in
/-- `a_δ(x) = Π_{k<l} (x_k - x_l)`, a constant of `R⟦y⟧`. -/
def vdX : SerXY F n := MvPowerSeries.C (vandermondeProd n F)

variable (F n) in
/-- `a_δ(y) = Π_{k<l} (y_k - y_l)`. -/
def vdY : SerXY F n := iotaY (vandermondeProd n F)

/-- `M_x = Σ_i T_{t,x_i} a_δ(x) · Π_j (1 - x_i y_j) · Π_{k ≠ i} Π_j (1 - t x_k y_j)`. -/
def kerMx (t : F) : SerXY F n :=
  ∑ i, MvPowerSeries.C (shiftOp t {i} (vandermondeProd n F)) * exS 1 i *
    ∏ k ∈ univ.erase i, exS t k

/-- `M_y = Σ_j T_{t,y_j} a_δ(y) · Π_i (1 - x_i y_j) · Π_{l ≠ j} Π_i (1 - t x_i y_l)`. -/
def kerMy (t : F) : SerXY F n :=
  ∑ j, iotaY (shiftOp t {j} (vandermondeProd n F)) * eyS 1 j * ∏ l ∈ univ.erase j, eyS t l

end Products

/-! ### Images of Vandermonde products under ring homomorphisms -/

section VandermondeMap

variable {F : Type*} [Field F] {n : ℕ}

/-- A ring homomorphism `ψ` sends `a_δ = Π_{k<l} (x_k - x_l)` to `Π_{k<l} (ψ(x_k) - ψ(x_l))`. -/
theorem map_vandermondeProd {L : Type*} [CommRing L] (ψ : MvPolynomial (Fin n) F →+* L) :
    ψ (vandermondeProd n F) = ∏ k : Fin n, ∏ l ∈ Ioi k, (ψ (X k) - ψ (X l)) := by
  simp only [vandermondeProd, map_prod, map_sub]

theorem map_shiftOp_vandermondeProd {L : Type*} [CommRing L] (ψ : MvPolynomial (Fin n) F →+* L)
    (t : F) (i : Fin n) :
    ψ (shiftOp t {i} (vandermondeProd n F)) = ∏ k : Fin n, ∏ l ∈ Ioi k,
      (Function.update (fun k => ψ (X k)) i (ψ (C t) * ψ (X i)) k -
        Function.update (fun k => ψ (X k)) i (ψ (C t) * ψ (X i)) l) := by
  classical
  have h : ∀ k, ψ (shiftOp t {i} (X k)) =
      Function.update (fun k => ψ (X k)) i (ψ (C t) * ψ (X i)) k := by
    intro k
    rw [shiftOp_X]
    by_cases hk : k = i
    · subst hk
      rw [if_pos (mem_singleton_self k), Function.update_self, map_mul]
    · rw [if_neg (by simpa using hk), Function.update_of_ne hk]
  rw [vandermondeProd, map_prod, map_prod]
  simp only [map_prod, map_sub, h]

/-- `ψ(T_{t,x_i} a_δ) = ψ(a_δ) · A_i(ψ(x); ψ(t))` for a ring homomorphism `ψ` into a field that
is injective on the variables (Macdonald VI (3.4), (3.5)). -/
theorem map_shiftOp_vandermondeProd_eq {L : Type*} [Field L]
    (ψ : MvPolynomial (Fin n) F →+* L) (hψ : Function.Injective fun k => ψ (X k)) (t : F)
    (i : Fin n) :
    ψ (shiftOp t {i} (vandermondeProd n F)) =
      ψ (vandermondeProd n F) * kernelCoeff (ψ (C t)) (fun k => ψ (X k)) i := by
  rw [map_shiftOp_vandermondeProd, prod_Ioi_sub_update hψ, kernelCoeff, map_vandermondeProd]

end VandermondeMap

/-! ### The identity `a_δ(y) M_x = a_δ(x) M_y` in the fraction field of `R⟦y⟧` -/

section FractionField

variable {F : Type*} [Field F] {n : ℕ}

theorem isDomain_serXY : IsDomain (SerXY F n) := NoZeroDivisors.to_isDomain _

attribute [local instance] isDomain_serXY

variable (F n) in
/-- The fraction field of `R⟦y⟧`. -/
abbrev LF := FractionRing (SerXY F n)

variable (F n) in
/-- `x_i` in the fraction field of `R⟦y⟧`. -/
def xL (i : Fin n) : LF F n :=
  algebraMap (SerXY F n) (LF F n) (MvPowerSeries.C (X i))

variable (F n) in
/-- `y_j` in the fraction field of `R⟦y⟧`. -/
def yL (j : Fin n) : LF F n := algebraMap (SerXY F n) (LF F n) (MvPowerSeries.X j)

variable (n) in
/-- A scalar `a ∈ F` in the fraction field of `R⟦y⟧`. -/
def cL (a : F) : LF F n :=
  algebraMap (SerXY F n) (LF F n) (MvPowerSeries.C (C a))

theorem cL_one : cL n (1 : F) = 1 := by
  rw [cL, map_one, map_one, map_one]

theorem algebraMap_one_sub (u : F) (i j : Fin n) :
    algebraMap (SerXY F n) (LF F n) (1 - MvPowerSeries.C (C u * X i) * MvPowerSeries.X j) =
      1 - cL n u * xL F n i * yL F n j := by
  rw [map_sub, map_one, map_mul, map_mul, map_mul, cL, xL, yL]

theorem algebraMap_exS (u : F) (i : Fin n) :
    algebraMap (SerXY F n) (LF F n) (exS u i) = ∏ j, (1 - cL n u * xL F n i * yL F n j) := by
  rw [exS_eq, map_prod]
  exact prod_congr rfl fun j _ => algebraMap_one_sub u i j

theorem algebraMap_eyS (u : F) (j : Fin n) :
    algebraMap (SerXY F n) (LF F n) (eyS u j) = ∏ i, (1 - cL n u * xL F n i * yL F n j) := by
  rw [eyS_eq, map_prod]
  exact prod_congr rfl fun i _ => algebraMap_one_sub u i j

/-- The map from `R⟦y⟧` into its fraction field is injective. -/
theorem algebraMap_injective :
    Function.Injective (algebraMap (SerXY F n) (LF F n)) :=
  IsFractionRing.injective _ _

theorem mvPowerSeries_C_injective :
    Function.Injective (MvPowerSeries.C (σ := Fin n) (R := MvPolynomial (Fin n) F)) :=
    fun a b h => by
  simpa using congrArg (MvPowerSeries.constantCoeff) h

theorem xL_injective : Function.Injective (xL F n) := fun _ _ h =>
  MvPolynomial.X_injective (mvPowerSeries_C_injective (algebraMap_injective h))

theorem yL_injective : Function.Injective (yL F n) := fun _ _ h =>
  MvPowerSeries.X_inj.mp (algebraMap_injective h)

theorem xL_ne_zero (i : Fin n) : xL F n i ≠ 0 := by
  rw [xL, map_ne_zero_iff _ algebraMap_injective]
  intro h
  exact MvPolynomial.X_ne_zero i (mvPowerSeries_C_injective (h.trans (map_zero _).symm))

theorem yL_ne_zero (j : Fin n) : yL F n j ≠ 0 := by
  classical
  rw [yL, map_ne_zero_iff _ algebraMap_injective]
  intro h
  have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single j 1)) h
  rw [MvPowerSeries.coeff_index_single_self_X, map_zero] at h1
  exact one_ne_zero h1

theorem one_sub_ne_zero (u : F) (i j : Fin n) : 1 - cL n u * xL F n i * yL F n j ≠ 0 := by
  rw [← algebraMap_one_sub, map_ne_zero_iff _ algebraMap_injective]
  intro h
  have h1 := congrArg (MvPowerSeries.constantCoeff) h
  simp at h1

theorem cL_ne_zero {a : F} (ha : a ≠ 0) : cL n a ≠ 0 := by
  rw [cL, map_ne_zero_iff _ algebraMap_injective]
  intro h
  have h1 : (C a : MvPolynomial (Fin n) F) = 0 :=
    mvPowerSeries_C_injective (by rw [h, map_zero])
  exact ha (by simpa using h1)

/-- For `t ≠ 0`, the kernel sum `kernelSum t x y` of `KernelSymmetry.lean` is symmetric in the
variables `x_i`, `y_j` of the fraction field of `R⟦y⟧`: `kernelSum t x y = kernelSum t y x`
(`kernelSum_symm`). -/
theorem kernelSum_symm_LF {t : F} (ht : t ≠ 0) :
    kernelSum (cL n t) (xL F n) (yL F n) = kernelSum (cL n t) (yL F n) (xL F n) :=
  kernelSum_symm (cL_ne_zero ht) xL_injective yL_injective xL_ne_zero yL_ne_zero
    (one_sub_ne_zero t)

theorem algebraMap_vdX_shiftOp (t : F) (i : Fin n) :
    algebraMap (SerXY F n) (LF F n) (MvPowerSeries.C (shiftOp t {i} (vandermondeProd n F))) =
      algebraMap _ _ (vdX F n) * kernelCoeff (cL n t) (xL F n) i := by
  have h := map_shiftOp_vandermondeProd_eq
    ((algebraMap (SerXY F n) (LF F n)).comp MvPowerSeries.C) (n := n) (F := F)
    xL_injective t i
  simp only [RingHom.comp_apply] at h
  exact h

theorem algebraMap_vdY_shiftOp (t : F) (j : Fin n) :
    algebraMap (SerXY F n) (LF F n) (iotaY (shiftOp t {j} (vandermondeProd n F))) =
      algebraMap _ _ (vdY F n) * kernelCoeff (cL n t) (yL F n) j := by
  have h := map_shiftOp_vandermondeProd_eq ((algebraMap (SerXY F n) (LF F n)).comp iotaY)
    (n := n) (F := F) (by
      intro a b hab
      simp only [RingHom.comp_apply, iotaY_X] at hab
      exact yL_injective hab) t j
  simp only [RingHom.comp_apply, iotaY_X, iotaY_C] at h
  exact h

/-- **Step 2.** For `t ≠ 0`, `a_δ(y) M_x = a_δ(x) M_y`, from the symmetry of the kernel sum
`kernelSum t x y = kernelSum t y x` (`kernelSum_symm`). -/
theorem vdY_mul_kerMx {t : F} (ht : t ≠ 0) : vdY F n * kerMx t = vdX F n * kerMy t := by
  classical
  apply algebraMap_injective (F := F) (n := n)
  set φ := algebraMap (SerXY F n) (LF F n)
  have hP : φ (∏ k, exS t k) = φ (∏ l, eyS t l) := by rw [prod_exS, prod_eyS]
  have hPx : ∀ i, φ (exS 1 i) * ∏ k ∈ univ.erase i, φ (exS t k) = φ (∏ k, exS t k) *
      ∏ j, (1 - xL F n i * yL F n j) / (1 - cL n t * xL F n i * yL F n j) := by
    intro i
    have h1 : (∏ j, (1 - cL n t * xL F n i * yL F n j)) *
        ∏ j, (1 - xL F n i * yL F n j) / (1 - cL n t * xL F n i * yL F n j) =
          ∏ j, (1 - cL n 1 * xL F n i * yL F n j) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rw [cL_one, one_mul, mul_div_cancel₀ _ (one_sub_ne_zero t i j)]
    rw [map_prod, ← mul_prod_erase univ _ (mem_univ i), algebraMap_exS, algebraMap_exS]
    linear_combination (-(∏ k ∈ univ.erase i, φ (exS t k))) * h1
  have hPy : ∀ j, φ (eyS 1 j) * ∏ l ∈ univ.erase j, φ (eyS t l) = φ (∏ l, eyS t l) *
      ∏ i, (1 - yL F n j * xL F n i) / (1 - cL n t * yL F n j * xL F n i) := by
    intro j
    have h1 : (∏ i, (1 - cL n t * xL F n i * yL F n j)) *
        ∏ i, (1 - yL F n j * xL F n i) / (1 - cL n t * yL F n j * xL F n i) =
          ∏ i, (1 - cL n 1 * xL F n i * yL F n j) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [cL_one, one_mul, mul_comm (yL F n j), mul_right_comm (cL n t) (yL F n j),
        mul_div_cancel₀ _ (one_sub_ne_zero t i j)]
    rw [map_prod, ← mul_prod_erase univ _ (mem_univ j), algebraMap_eyS, algebraMap_eyS]
    linear_combination (-(∏ l ∈ univ.erase j, φ (eyS t l))) * h1
  have hMx : φ (kerMx t) = φ (vdX F n) * φ (∏ k, exS t k) *
      kernelSum (cL n t) (xL F n) (yL F n) := by
    rw [kerMx, map_sum, kernelSum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, map_prod, mul_assoc, hPx i, algebraMap_vdX_shiftOp]
    ring
  have hMy : φ (kerMy t) = φ (vdY F n) * φ (∏ l, eyS t l) *
      kernelSum (cL n t) (yL F n) (xL F n) := by
    rw [kerMy, map_sum, kernelSum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, map_prod, mul_assoc, hPy j, algebraMap_vdY_shiftOp]
    ring
  rw [map_mul, map_mul, hMx, hMy, hP, kernelSum_symm_LF ht]
  ring

end FractionField

/-! ### Homogeneous parts of power series -/

section Homogeneous

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The part of total degree `m` of a power series. -/
def hcomp (m : ℕ) : MvPowerSeries (Fin n) A →+ MvPowerSeries (Fin n) A where
  toFun φ := fun b => if b.degree = m then MvPowerSeries.coeff b φ else 0
  map_zero' := by
    refine MvPowerSeries.ext fun b => ?_
    show (if b.degree = m then MvPowerSeries.coeff b 0 else 0) = MvPowerSeries.coeff b 0
    rw [map_zero, ite_self]
  map_add' φ ψ := by
    refine MvPowerSeries.ext fun b => ?_
    show (if b.degree = m then MvPowerSeries.coeff b (φ + ψ) else 0) =
      (if b.degree = m then MvPowerSeries.coeff b φ else 0) +
        (if b.degree = m then MvPowerSeries.coeff b ψ else 0)
    rw [map_add]
    split_ifs <;> simp

theorem coeff_hcomp (m : ℕ) (φ : MvPowerSeries (Fin n) A) (b : Fin n →₀ ℕ) :
    MvPowerSeries.coeff b (hcomp m φ) =
      if b.degree = m then MvPowerSeries.coeff b φ else 0 := rfl

/-- If `a` is homogeneous of degree `N`, then the part of degree `m + N` of `a φ` is `a` times
the part of degree `m` of `φ`. -/
theorem hcomp_mul {a : MvPowerSeries (Fin n) A} {N : ℕ}
    (ha : ∀ c : Fin n →₀ ℕ, c.degree ≠ N → MvPowerSeries.coeff c a = 0) (m : ℕ)
    (φ : MvPowerSeries (Fin n) A) : hcomp (m + N) (a * φ) = a * hcomp m φ := by
  classical
  refine MvPowerSeries.ext fun b => ?_
  rw [coeff_hcomp, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  split_ifs with hb
  · refine sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_hcomp]
    by_cases hc : p.1.degree = N
    · have hd := congrArg Finsupp.degree hp
      rw [map_add Finsupp.degree] at hd
      rw [if_pos (by omega)]
    · rw [ha _ hc, zero_mul, zero_mul]
  · symm
    refine sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_hcomp]
    by_cases hc : p.1.degree = N
    · have hd := congrArg Finsupp.degree hp
      rw [map_add Finsupp.degree] at hd
      rw [if_neg (by omega), mul_zero]
    · rw [ha _ hc, zero_mul]

end Homogeneous

/-! ### Steps 3 and 4 -/

section Main

variable {F : Type*} [Field F] {n : ℕ}

attribute [local instance] isDomain_serXY

/-- `N_x f = Σ_i T_{t,x_i} a_δ(x) · T_{q,x_i} f`. -/
def numX (q t : F) (f : SerXY F n) : SerXY F n :=
  ∑ i, MvPowerSeries.C (shiftOp t {i} (vandermondeProd n F)) * shX q i f

/-- `N_y f = Σ_j T_{t,y_j} a_δ(y) · T_{q,y_j} f`. -/
def numY (q t : F) (f : SerXY F n) : SerXY F n :=
  ∑ j, iotaY (shiftOp t {j} (vandermondeProd n F)) * shY q j f

variable (q t) in
/-- `Σ_b D_n^1 g_b(x) y^b`. -/
def dSer : SerXY F n := fun b => macD n 1 q t (gVec q t b)

theorem coeff_dSer (q t : F) (b : Fin n →₀ ℕ) :
    MvPowerSeries.coeff b (dSer q t : SerXY F n) = macD n 1 q t (gVec q t b) := rfl

theorem gVec_eq_toPoly (q t : F) (b : Fin n →₀ ℕ) :
    gVec q t b = toPoly n (∏ j, gFun q t (b j)) := by
  rw [gVec, map_prod]
  rfl

theorem gVec_isSymmetric (q t : F) (b : Fin n →₀ ℕ) : (gVec q t b).IsSymmetric := by
  rw [gVec_eq_toPoly]
  exact toPoly_isSymmetric n _

theorem gVec_mapDomain (q t : F) (σ : Equiv.Perm (Fin n)) (d : Fin n →₀ ℕ) :
    gVec q t (d.mapDomain σ) = gVec q t d := by
  simp only [gVec, Finsupp.mapDomain_equiv_apply]
  exact Equiv.prod_comp σ.symm (fun j => gx q t n (d j))

/-- For `ℓ(λ) ≤ n`, `g_{(λ_1, …, λ_n)}(x) = g_λ(x_1, …, x_n)`. -/
theorem gVec_expVec (q t : F) {lam : YoungDiagram} (h : lam.length ≤ n) :
    gVec q t (expVec lam n) = toPoly n (gProd q t lam) := by
  rw [gVec_eq_toPoly, gProd]
  congr 1
  simp only [expVec_apply']
  rw [Fin.prod_univ_eq_prod_range (fun i => gFun q t (lam.rowLen i)) n]
  refine (prod_subset (range_subset_range.2 h) fun i _ hi => ?_).symm
  rw [YoungDiagram.rowLen_eq_zero_of_length_le (not_lt.1 (mem_range.not.1 hi)), gFun_zero]

/-- For `r = 1`, the numerator `a_δ D_n^1 f` (`macDNum`) is `Σ_i T_{t,x_i} a_δ · T_{q,x_i} f`. -/
theorem macDNum_one (q t : F) (f : MvPolynomial (Fin n) F) :
    macDNum n 1 q t f = ∑ i, shiftOp t {i} (vandermondeProd n F) * shiftOp q {i} f := by
  rw [macDNum, powersetCard_one, sum_map]
  rfl

theorem macDNum_msymmPoly (q t : F) (lam : YoungDiagram) :
    macDNum n 1 q t (msymmPoly n lam) = vandermondeProd n F * macD n 1 q t (msymmPoly n lam) :=
  (macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd (msymmPoly_isSymmetric n lam)).symm

theorem vdX_ne_zero : vdX F n ≠ 0 := by
  intro h
  refine vandermondeProd_ne_zero (R := F) (n := n) (mvPowerSeries_C_injective ?_)
  rw [map_zero]
  exact h

theorem vdY_ne_zero : vdY F n ≠ 0 := by
  intro h
  have h1 := congrArg (MvPowerSeries.coeff (rhoVec n)) h
  rw [vdY, coeff_iotaY, map_zero, MvPolynomial.C_eq_zero] at h1
  exact coeff_rhoVec_vandermondeProd_ne_zero h1

variable (n) in
/-- The degree `n (n - 1) / 2` of `a_δ`, as the number of pairs `k < l`. -/
def vdDeg : ℕ := ∑ i : Fin n, ∑ _j ∈ Ioi i, 1

theorem isHomogeneous_vandermondeProd_vdDeg : (vandermondeProd n F).IsHomogeneous (vdDeg n) :=
  IsHomogeneous.prod _ _ _ fun i _ =>
    IsHomogeneous.prod _ _ _ fun j _ => (isHomogeneous_X F i).sub (isHomogeneous_X F j)

theorem coeff_iotaY_shiftOp_vandermondeProd (u : F) (j : Fin n) {c : Fin n →₀ ℕ}
    (hc : c.degree ≠ vdDeg n) :
    MvPowerSeries.coeff c (iotaY (shiftOp u {j} (vandermondeProd n F))) = 0 := by
  rw [coeff_iotaY, coeff_shiftOp, isHomogeneous_vandermondeProd_vdDeg.coeff_eq_zero hc, mul_zero,
    map_zero]

theorem coeff_vdY {c : Fin n →₀ ℕ} (hc : c.degree ≠ vdDeg n) :
    MvPowerSeries.coeff c (vdY F n) = 0 := by
  rw [vdY, coeff_iotaY, isHomogeneous_vandermondeProd_vdDeg.coeff_eq_zero hc, map_zero]

theorem hcomp_shY (m : ℕ) (u : F) (j : Fin n) (f : SerXY F n) :
    hcomp m (shY u j f) = shY u j (hcomp m f) := by
  refine MvPowerSeries.ext fun b => ?_
  rw [coeff_hcomp, coeff_shY, coeff_shY, coeff_hcomp]
  split_ifs <;> simp

theorem hcomp_numY (q t : F) (m : ℕ) (f : SerXY F n) :
    hcomp (m + vdDeg n) (numY q t f) = numY q t (hcomp m f) := by
  rw [numY, numY, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hcomp_mul (fun c hc => coeff_iotaY_shiftOp_vandermondeProd t j hc), hcomp_shY]

theorem numY_sum (q t : F) {ι : Type*} (s : Finset ι) (f : ι → SerXY F n) :
    numY q t (∑ i ∈ s, f i) = ∑ i ∈ s, numY q t (f i) := by
  simp only [numY, map_sum, mul_sum]
  exact sum_comm

/-- `N_y (r · p(y)) = r · (a_δ D_n^1 p)(y)` for `r ∈ R` and `p ∈ F[x]`. -/
theorem numY_C_mul_iotaY (q t : F) (r p : MvPolynomial (Fin n) F) :
    numY q t (MvPowerSeries.C r * iotaY p) =
      MvPowerSeries.C r * iotaY (macDNum n 1 q t p) := by
  rw [numY, macDNum_one, map_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, shY_C, shY_iotaY, map_mul]
  ring

theorem exists_mem_orbit (d : Fin n →₀ ℕ) :
    ∃ lam : YoungDiagram, lam.length ≤ n ∧ d ∈ orbit n lam := by
  set σ := Tuple.sort (fun i => OrderDual.toDual (d i))
  have hanti : Antitone (fun i => d (σ i)) :=
    monotone_toDual_comp_iff.1 (Tuple.monotone_sort (fun i => OrderDual.toDual (d i)))
  refine ⟨YoungDiagram.ofAntitone (fun i => d (σ i)) hanti,
    YoungDiagram.length_ofAntitone_le _ _, mem_orbit.2 ⟨σ, ?_⟩⟩
  ext j
  obtain ⟨a, rfl⟩ := σ.surjective j
  rw [Finsupp.mapDomain_apply σ.injective, YoungDiagram.expVec_ofAntitone]
  simp

theorem eq_of_mem_orbit_of_mem_orbit {lam lam' : YoungDiagram} (h : lam.length ≤ n)
    (h' : lam'.length ≤ n) {d : Fin n →₀ ℕ} (hd : d ∈ orbit n lam) (hd' : d ∈ orbit n lam') :
    lam = lam' := by
  obtain ⟨σ, rfl⟩ := mem_orbit.1 hd
  exact eq_of_expVec_mem_orbit h' h ((mapDomain_mem_orbit_iff σ).1 hd')

/-- The part of `K` of degree `m` in `y` is `Σ_λ g_λ(x) m_λ(y)`, the sum over the partitions `λ`
of `m` of length at most `n`. -/
theorem hcomp_kerK (q t : F) {m : ℕ} {s : Finset YoungDiagram}
    (hs : ∀ lam, lam ∈ s ↔ lam.size = m ∧ lam.length ≤ n) :
    hcomp m (kerK q t n) =
      ∑ lam ∈ s, MvPowerSeries.C (gVec q t (expVec lam n)) * iotaY (msymmPoly n lam) := by
  classical
  refine MvPowerSeries.ext fun b => ?_
  rw [coeff_hcomp, coeff_kerK, map_sum]
  simp only [MvPowerSeries.coeff_C_mul, coeff_iotaY, coeff_msymmPoly]
  obtain ⟨lam0, hlen, hb⟩ := exists_mem_orbit b
  have hdeg := degree_of_mem_orbit hlen hb
  by_cases hm : b.degree = m
  · rw [if_pos hm, sum_eq_single lam0]
    · rw [if_pos hb, map_one, mul_one]
      obtain ⟨σ, rfl⟩ := mem_orbit.1 hb
      rw [gVec_mapDomain]
    · intro lam hlam hne
      rw [if_neg (fun h => hne (eq_of_mem_orbit_of_mem_orbit ((hs lam).1 hlam).2 hlen h hb)),
        map_zero, mul_zero]
    · intro h
      exact absurd ((hs lam0).2 ⟨hdeg.symm.trans hm, hlen⟩) h
  · rw [if_neg hm]
    symm
    refine sum_eq_zero fun lam hlam => ?_
    rw [if_neg, map_zero, mul_zero]
    intro h
    exact hm ((degree_of_mem_orbit ((hs lam).1 hlam).2 h).trans ((hs lam).1 hlam).1)

variable [CharZero F] {q t : F}

/-- **Step 3**, the `x` side: `P N_x K = K M_x` with `P = Π_{i,j} (1 - t x_i y_j)`. -/
theorem prod_exS_mul_numX (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) :
    (∏ k, exS t k) * numX q t (kerK q t n) = kerK q t n * kerMx t := by
  rw [numX, kerMx, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase univ (exS t) (mem_univ i)]
  linear_combination (MvPowerSeries.C (shiftOp t {i} (vandermondeProd n F)) *
    ∏ k ∈ univ.erase i, exS t k) * kerK_shX (t := t) hq i

/-- **Step 3**, the `y` side: `P N_y K = K M_y`. -/
theorem prod_eyS_mul_numY (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) :
    (∏ l, eyS t l) * numY q t (kerK q t n) = kerK q t n * kerMy t := by
  rw [numY, kerMy, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_prod_erase univ (eyS t) (mem_univ j)]
  linear_combination (iotaY (shiftOp t {j} (vandermondeProd n F)) *
    ∏ l ∈ univ.erase j, eyS t l) * kerK_shY (t := t) hq j

/-- **Step 3.** `a_δ(y) N_x K = a_δ(x) N_y K`. -/
theorem vdY_mul_numX (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) (ht : t ≠ 0) :
    vdY F n * numX q t (kerK q t n) = vdX F n * numY q t (kerK q t n) := by
  have hP : (∏ k, exS t k : SerXY F n) ≠ 0 := by
    intro h
    have h1 := congrArg (MvPowerSeries.constantCoeff) h
    rw [constantCoeff_prod_exS, map_zero] at h1
    exact one_ne_zero h1
  have hPe : (∏ k, exS t k : SerXY F n) = ∏ l, eyS t l := by rw [prod_exS, prod_eyS]
  refine mul_left_cancel₀ hP ?_
  calc (∏ k, exS t k) * (vdY F n * numX q t (kerK q t n))
      = vdY F n * ((∏ k, exS t k) * numX q t (kerK q t n)) := by ring
    _ = kerK q t n * (vdY F n * kerMx t) := by rw [prod_exS_mul_numX hq]; ring
    _ = kerK q t n * (vdX F n * kerMy t) := by rw [vdY_mul_kerMx ht]
    _ = vdX F n * ((∏ l, eyS t l) * numY q t (kerK q t n)) := by
      rw [prod_eyS_mul_numY hq]; ring
    _ = (∏ k, exS t k) * (vdX F n * numY q t (kerK q t n)) := by rw [hPe]; ring

omit [CharZero F] in
/-- The coefficient of `y^b` in `N_x K` is `a_δ(x) D_n^1 g_b(x)`. -/
theorem numX_kerK : numX q t (kerK q t n) = vdX F n * dSer q t := by
  refine MvPowerSeries.ext fun b => ?_
  rw [numX, map_sum, vdX, MvPowerSeries.coeff_C_mul, coeff_dSer,
    macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd (gVec_isSymmetric q t b), macDNum_one]
  refine sum_congr rfl fun i _ => ?_
  rw [MvPowerSeries.coeff_C_mul, coeff_shX, coeff_kerK]

theorem vdY_mul_dSer (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) (ht : t ≠ 0) :
    vdY F n * dSer q t = numY q t (kerK q t n) := by
  have h := vdY_mul_numX (n := n) hq ht
  rw [numX_kerK] at h
  refine mul_left_cancel₀ (vdX_ne_zero (F := F) (n := n)) ?_
  linear_combination h

end Main

/-! ### The kernel identity -/

section macdonald1995_vi_eq_3_12_kernel_identity_d1

variable {F : Type*} [Field F]

attribute [local instance] isDomain_serXY

/-- **The kernel identity for `D_n^1`** (Macdonald VI (3.12) with `r = 1`, in the form used for
VI (3.11)). Let `q^r ≠ 1` for every `r ≥ 1`, `t ≠ 0`, and let `μ` be a partition of length at
most `n`. Then `D_n^1 g_μ(x_1, …, x_n) = Σ_λ d_{λμ} g_λ(x_1, …, x_n)`, the sum over the
partitions `λ` of `|μ|` of length at most `n`, where `d_{λμ}` is the coefficient of `x^μ` in
`D_n^1 m_λ(x_1, …, x_n)`. Here `g_λ` is the product of the `g_k` of Macdonald VI (2.8), with the
monomial expansion of VI §2, Example 1.

Macdonald VI (3.12), p. 317, is `D_n(X)_x Π(x, y) = D_n(X)_y Π(x, y)`. The Lean statement is the
coefficient of `X` in it, written in the bases `(g_λ)`, `(m_λ)` as in the proof of VI (2.13).
It is proved by steps 1 to 4 of the module docstring. -/
theorem macdonald1995_vi_eq_3_12_kernel_identity_r_1_g_basis [CharZero F] {q t : F} (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) (ht : t ≠ 0)
    {n : ℕ} (μ : YoungDiagram) (hμ : μ.length ≤ n) (s : Finset YoungDiagram)
    (hs : ∀ lam, lam ∈ s ↔ lam.size = μ.size ∧ lam.length ≤ n) :
    macD n 1 q t (toPoly n (gProd q t μ)) =
      ∑ lam ∈ s, coeff (expVec μ n) (macD n 1 q t (msymmPoly n lam)) • toPoly n (gProd q t lam) := by
  classical
  have h2 := congrArg (hcomp (μ.size + vdDeg n)) (vdY_mul_dSer (n := n) hq ht)
  rw [hcomp_mul (fun c hc => coeff_vdY hc), hcomp_numY, hcomp_kerK q t hs, numY_sum] at h2
  simp only [numY_C_mul_iotaY, macDNum_msymmPoly] at h2
  have h3 : hcomp μ.size (dSer q t : SerXY F n) = ∑ lam ∈ s,
      MvPowerSeries.C (gVec q t (expVec lam n)) * iotaY (macD n 1 q t (msymmPoly n lam)) := by
    refine mul_left_cancel₀ (vdY_ne_zero (F := F) (n := n)) ?_
    rw [h2, mul_sum]
    refine sum_congr rfl fun lam _ => ?_
    rw [map_mul, vdY]
    ring
  have h4 := congrArg (MvPowerSeries.coeff (expVec μ n)) h3
  rw [coeff_hcomp, if_pos (degree_expVec hμ), coeff_dSer, map_sum] at h4
  simp only [MvPowerSeries.coeff_C_mul, coeff_iotaY] at h4
  rw [← gVec_expVec q t hμ, h4]
  refine sum_congr rfl fun lam hlam => ?_
  rw [gVec_expVec q t ((hs lam).1 hlam).2, smul_eq_C_mul, mul_comm]

end macdonald1995_vi_eq_3_12_kernel_identity_d1

end SymFun
