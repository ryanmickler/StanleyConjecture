import Mathlib.Algebra.MvPolynomial.PDeriv
import StanleyConj.MonomialBasis
import StanleyConj.Macdonald

/-!
# The functions `g_n(x; q, t)` and the duality of Macdonald VI (2.11)

This file defines the Macdonald functions `g_n(x; q, t)` and proves their power sum expansion
and their duality with the monomial symmetric functions under the Macdonald scalar product. The
duality is used in `MacdonaldExistence.lean`, `MacNormFormula.lean` and `MacOneRow.lean`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995),
Chapter VI §2, pp. 309–311, equations (2.1) and (2.6)–(2.11).

For a field `F` and `q, t ∈ F`, `macWeight q t ρ = z_ρ Π_k ((1 - q^k)/(1 - t^k))^{ρ(k)}` is
`z_ρ(q,t)` of Macdonald VI (2.1), the weight in the Cauchy identity VI (2.6).

* `SymFun.gCoef q t r = (1 - t^r)/(1 - q^r)`.
* `SymFun.gFun q t n` is `g_n(x; q, t)`, defined by `g_0 = 1` and
  `n g_n = Σ_{r=1}^n gCoef q t r · p_r g_{n-r}`. This recursion is equivalent to
  `Σ_n g_n y^n = exp(Σ_{r ≥ 1} gCoef q t r · p_r y^r / r)`, and by the computation in the proof
  of VI (2.6) the right-hand side is `Π_i (t x_i y; q)_∞ / (x_i y; q)_∞`, the generating
  function of Macdonald VI (2.8).
* `SymFun.gComp q t α = g_{α_1} ⋯ g_{α_N}` for `α : Fin N → ℕ`, and
  `SymFun.gProd q t λ = g_λ = g_{λ_1} ⋯ g_{λ_{ℓ(λ)}}`.

Results. In the last three, `q^r ≠ 1` and `t^r ≠ 1` for every `r ≥ 1`.
* `SymFun.macdonald1995_vi_eq_2_9_g_power_sum_expansion` (Macdonald VI (2.9)): `g_n = Σ_{|σ| = n} z_σ(q,t)^{-1} p_σ`, with no
  hypothesis on `q` and `t`.
* `SymFun.macWeight_add`: `z_{σ+τ}(q,t) = z_σ(q,t) z_τ(q,t) Π_k binom(σ_k + τ_k, σ_k)`.
* `SymFun.macWeight_mul_coeff_gComp`: `z_ρ(q,t) [p_ρ](g_{α_1} ⋯ g_{α_N})` is the coefficient of
  `x^α` in `p_ρ(x_1, …, x_N)`. This is the coefficient of `p_ρ(x) y^α` in the identity
  `Π_j Σ_n g_n(x) y_j^n = Σ_ρ z_ρ(q,t)^{-1} p_ρ(x) p_ρ(y)` of Macdonald VI (2.6) and (2.10).
* `SymFun.macForm_gProd_eq_monCoeff` (Macdonald VI (2.11)): for every `f`, `⟨g_λ, f⟩_{q,t}` is
  the coefficient of `x^λ` in `f(x_1, …, x_N)`, where `N = |λ|`.
* `SymFun.macdonald1995_vi_eq_2_11_g_dual_to_monomial` (Macdonald VI (2.11)): `⟨g_λ, m_μ⟩_{q,t} = δ_{λμ}`.

Proof of `macWeight_mul_coeff_gComp`, by induction on `ρ`, adding one part at a time. Let `e_r`
be the partition with the single part `r`. By VI (2.9), `r ∂g_n/∂p_r = gCoef q t r · g_{n-r}`
for `r ≤ n`, and `∂g_n/∂p_r = 0` for `r > n`. Also
`z_{ρ+e_r}(q,t) = z_ρ(q,t) · r (ρ_r + 1) (1 - q^r)/(1 - t^r)`. With the Leibniz rule,
`z_{ρ+e_r}(q,t) [p_{ρ+e_r}] Π_j g_{α_j} = Σ_{j : α_j ≥ r} z_ρ(q,t) [p_ρ] Π_i g_{α_i - r δ_{ij}}`.
The coefficient of `x^α` in `p_r p_ρ` satisfies the same recursion.
-/

open MvPolynomial

noncomputable section

namespace PowType

theorem size_add (σ τ : PowType) : (σ + τ).size = σ.size + τ.size := by
  unfold size
  exact Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

theorem size_single (r : ℕ+) (m : ℕ) : size (Finsupp.single r m) = (r : ℕ) * m := by
  unfold size
  exact Finsupp.sum_single_index (mul_zero _)

theorem size_zero : (0 : PowType).size = 0 := by
  simp [size]

theorem size_eq_zero_iff (σ : PowType) : σ.size = 0 ↔ σ = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h]; exact size_zero⟩
  unfold size Finsupp.sum at h
  rw [Finset.sum_eq_zero_iff] at h
  ext k
  by_contra hk
  have h1 := h k (Finsupp.mem_support_iff.2 hk)
  rcases Nat.mul_eq_zero.1 h1 with h2 | h2
  · exact k.ne_zero h2
  · exact hk h2

/-- A part `k` of `σ` satisfies `k ≤ |σ|`. -/
theorem le_size_of_mem_support {σ : PowType} {k : ℕ+} (hk : k ∈ σ.support) :
    (k : ℕ) ≤ σ.size := by
  have h1 : (k : ℕ) * σ k ≤ σ.size :=
    Finset.single_le_sum (f := fun i : ℕ+ => (i : ℕ) * σ i) (fun _ _ => Nat.zero_le _) hk
  have h2 : 1 ≤ σ k := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hk)
  calc (k : ℕ) = (k : ℕ) * 1 := (mul_one _).symm
    _ ≤ (k : ℕ) * σ k := Nat.mul_le_mul_left _ h2
    _ ≤ σ.size := h1

/-- Induction on a partition, adding one part at a time. -/
theorem induction_single {P : PowType → Prop} (h0 : P 0)
    (hs : ∀ (τ : PowType) (r : ℕ+), P τ → P (τ + Finsupp.single r 1)) (ρ : PowType) : P ρ := by
  have key : ∀ (a : ℕ+) (b : ℕ) (f : PowType), P f → P (Finsupp.single a b + f) := by
    intro a b f hf
    induction b with
    | zero => simpa using hf
    | succ b ih =>
      have h := hs _ a ih
      rwa [add_right_comm, ← Finsupp.single_add] at h
  exact Finsupp.induction ρ h0 fun a b f _ _ ih => key a b f ih

/-- For `σ` with all parts at most `M`, `Σ_{r=1}^{M} g(r, σ_r) = Σ_k g(k, σ_k)`. -/
theorem sum_fin_succPNat {M' : Type*} [AddCommMonoid M'] (σ : PowType) {M : ℕ}
    (hM : ∀ k ∈ σ.support, (k : ℕ) ≤ M) (g : ℕ+ → ℕ → M') (hg : ∀ k, g k 0 = 0) :
    ∑ r : Fin M, g (Nat.succPNat r) (σ (Nat.succPNat r)) = σ.sum g := by
  classical
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin M)), ∀ b ∈ (Finset.univ : Finset (Fin M)),
      Nat.succPNat (a : ℕ) = Nat.succPNat (b : ℕ) → a = b := by
    intro a _ b _ h
    have h' := congrArg PNat.val h
    simp only [Nat.succPNat_coe, Nat.succ_eq_add_one, add_left_inj] at h'
    exact Fin.ext h'
  rw [← Finset.sum_image (f := fun k => g k (σ k)) hinj]
  unfold Finsupp.sum
  symm
  apply Finset.sum_subset
  · intro k hk
    rw [Finset.mem_image]
    have hkM := hM k hk
    have hkpos := k.pos
    refine ⟨⟨(k : ℕ) - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    apply PNat.eq
    simp only [Nat.succPNat_coe, Nat.succ_eq_add_one]
    omega
  · intro k _ hk
    rw [Finsupp.notMem_support_iff.1 hk, hg]

end PowType

namespace SymFun

variable {F : Type*} [Field F]

/-! ### Definitions -/

/-- `(1 - t^r)/(1 - q^r)`, so that the generating function of Macdonald VI (2.8) is
`Σ_n g_n y^n = exp(Σ_{r ≥ 1} gCoef q t r · p_r y^r / r)`. -/
def gCoef (q t : F) (r : ℕ) : F := (1 - t ^ r) / (1 - q ^ r)

/-- `g_n(x; q, t)` (Macdonald VI (2.8)), defined by `g_0 = 1` and
`n g_n = Σ_{r=1}^n gCoef q t r · p_r g_{n-r}`. -/
def gFun (q t : F) : ℕ → SymFun F
  | 0 => 1
  | n + 1 => ((n + 1 : ℕ) : F)⁻¹ •
      ∑ r : Fin (n + 1), gCoef q t ((r : ℕ) + 1) • (p (Nat.succPNat r) * gFun q t (n - (r : ℕ)))
decreasing_by omega

/-- `g_{α_1} ⋯ g_{α_N}` for `α : Fin N → ℕ`. -/
def gComp (q t : F) {N : ℕ} (α : Fin N → ℕ) : SymFun F := ∏ j, gFun q t (α j)

/-- `g_λ = g_{λ_1} ⋯ g_{λ_{ℓ(λ)}}` (Macdonald VI, p. 311, before (2.9)). -/
def gProd (q t : F) (lam : YoungDiagram) : SymFun F :=
  ∏ i ∈ Finset.range lam.length, gFun q t (lam.rowLen i)

/-- `g_0 = 1`. -/
theorem gFun_zero (q t : F) : gFun q t 0 = 1 := by
  rw [gFun]

/-- The defining recursion of `g_n`:
`g_{n+1} = (n+1)⁻¹ Σ_{r=1}^{n+1} gCoef q t r · p_r g_{n+1-r}`. -/
theorem gFun_succ (q t : F) (n : ℕ) :
    gFun q t (n + 1) = ((n + 1 : ℕ) : F)⁻¹ •
      ∑ r : Fin (n + 1), gCoef q t ((r : ℕ) + 1) •
        (p (Nat.succPNat r) * gFun q t (n - (r : ℕ))) := by
  rw [gFun]

/-! ### Degrees -/

/-- `g_n` is homogeneous of degree `n`. -/
theorem isHomogeneous_gFun (q t : F) (n : ℕ) : IsHomogeneous (gFun q t n) n := by
  unfold IsHomogeneous
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [gFun_zero]
      exact isWeightedHomogeneous_one F _
    | succ n =>
      rw [gFun_succ]
      have hsum : IsWeightedHomogeneous (fun k : ℕ+ => (k : ℕ))
          (∑ r : Fin (n + 1), gCoef q t ((r : ℕ) + 1) •
            (p (Nat.succPNat r) * gFun q t (n - (r : ℕ))) : SymFun F) (n + 1) := by
        refine IsWeightedHomogeneous.sum _ _ _ fun r _ => ?_
        have h1 := (isWeightedHomogeneous_X F (fun k : ℕ+ => (k : ℕ)) (Nat.succPNat r)).mul
          (ih (n - r) (by omega))
        have hdeg : ((Nat.succPNat (r : ℕ) : ℕ+) : ℕ) + (n - r) = n + 1 := by
          simp only [Nat.succPNat_coe]
          omega
        rw [hdeg] at h1
        exact (mem_weightedHomogeneousSubmodule _ _ _ _).1
          (Submodule.smul_mem _ _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h1))
      exact (mem_weightedHomogeneousSubmodule _ _ _ _).1
        (Submodule.smul_mem _ _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 hsum))

/-- `g_λ` is homogeneous of degree `|λ|`. -/
theorem isHomogeneous_gProd (q t : F) (lam : YoungDiagram) :
    IsHomogeneous (gProd q t lam) lam.size := by
  unfold gProd IsHomogeneous
  rw [YoungDiagram.size_eq_sum_rowLen]
  exact IsWeightedHomogeneous.prod _ _ _ fun i _ => isHomogeneous_gFun q t _

/-! ### The weights `z_ρ(q,t)` -/

/-- `z_ρ(q,t) = Π_{k ∈ s} k^{ρ_k} ρ_k! ((1 - q^k)/(1 - t^k))^{ρ_k}` (Macdonald VI (2.1)) for
any finite set `s` containing the parts of `ρ`. -/
theorem macWeight_eq_prod (q t : F) (ρ : PowType) {s : Finset ℕ+} (hs : ρ.support ⊆ s) :
    macWeight q t ρ = ∏ k ∈ s, ((((k : ℕ) ^ ρ k * (ρ k).factorial : ℕ) : F) *
      ((1 - q ^ (k : ℕ)) / (1 - t ^ (k : ℕ))) ^ ρ k) := by
  unfold macWeight PowType.zee
  rw [Nat.cast_finsuppProd, Finsupp.prod_of_support_subset _ hs _ (fun _ _ => by simp),
    Finsupp.prod_of_support_subset _ hs _ (fun _ _ => by simp), ← Finset.prod_mul_distrib]

theorem macWeight_zero (q t : F) : macWeight q t 0 = 1 := by
  simp [macWeight, PowType.zee]

/-- `z_{τ+e_r}(q,t) = z_τ(q,t) · r (τ_r + 1) (1 - q^r)/(1 - t^r)`, where `e_r` is the partition
with the single part `r`. -/
theorem macWeight_add_single (q t : F) (τ : PowType) (r : ℕ+) :
    macWeight q t (τ + Finsupp.single r 1) = macWeight q t τ *
      (((r : ℕ) : F) * ((τ r : F) + 1) * ((1 - q ^ (r : ℕ)) / (1 - t ^ (r : ℕ)))) := by
  classical
  set s := insert r τ.support with hsdef
  have hs1 : τ.support ⊆ s := Finset.subset_insert _ _
  have hs2 : (τ + Finsupp.single r 1).support ⊆ s := by
    intro k hk
    rw [Finset.mem_insert, Finsupp.mem_support_iff]
    rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hk
    by_cases hkr : k = r
    · exact Or.inl hkr
    · right
      rwa [Finsupp.single_eq_of_ne' (Ne.symm hkr), add_zero] at hk
  have hr : r ∈ s := Finset.mem_insert_self _ _
  rw [macWeight_eq_prod q t _ hs2, macWeight_eq_prod q t _ hs1, ← Finset.mul_prod_erase s _ hr,
    ← Finset.mul_prod_erase s _ hr]
  have hrest : ∏ k ∈ s.erase r, ((((k : ℕ) ^ (τ + Finsupp.single r 1 : PowType) k *
      ((τ + Finsupp.single r 1 : PowType) k).factorial : ℕ) : F) *
      ((1 - q ^ (k : ℕ)) / (1 - t ^ (k : ℕ))) ^ (τ + Finsupp.single r 1 : PowType) k) =
      ∏ k ∈ s.erase r, ((((k : ℕ) ^ τ k * (τ k).factorial : ℕ) : F) *
      ((1 - q ^ (k : ℕ)) / (1 - t ^ (k : ℕ))) ^ τ k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne' (Finset.ne_of_mem_erase hk).symm, add_zero]
  rw [hrest, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  push_cast
  ring

/-- `z_{σ+τ}(q,t) = z_σ(q,t) z_τ(q,t) Π_k binom(σ_k + τ_k, σ_k)`. -/
theorem macWeight_add (q t : F) (σ τ : PowType) :
    macWeight q t (σ + τ) = macWeight q t σ * macWeight q t τ *
      ∏ k ∈ (σ + τ).support, ((Nat.choose (σ k + τ k) (σ k) : ℕ) : F) := by
  classical
  set s := (σ + τ).support with hsdef
  have hσ : σ.support ⊆ s := fun k hk => by
    rw [hsdef, Finsupp.mem_support_iff, Finsupp.add_apply]
    rw [Finsupp.mem_support_iff] at hk
    omega
  have hτ : τ.support ⊆ s := fun k hk => by
    rw [hsdef, Finsupp.mem_support_iff, Finsupp.add_apply]
    rw [Finsupp.mem_support_iff] at hk
    omega
  rw [macWeight_eq_prod q t _ (subset_refl s), macWeight_eq_prod q t _ hσ,
    macWeight_eq_prod q t _ hτ, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Finsupp.add_apply]
  have h := Nat.add_choose_mul_factorial_mul_factorial (τ k) (σ k)
  rw [add_comm (τ k) (σ k)] at h
  have h' : (((σ k + τ k).factorial : ℕ) : F) =
      ((Nat.choose (σ k + τ k) (σ k) : ℕ) : F) * ((τ k).factorial : F) * ((σ k).factorial : F) := by
    rw [← h]
    push_cast
    ring
  push_cast
  rw [h', pow_add, pow_add]
  ring

/-! ### Coefficients of `g_n`: Macdonald VI (2.9) -/

/-- `c⁻¹ W⁻¹ = a (W a c)⁻¹` for `a ≠ 0`, with no condition on `W` and `c`. -/
private theorem inv_mul_inv_eq {a W c : F} (ha : a ≠ 0) : c⁻¹ * W⁻¹ = a * (W * (a * c))⁻¹ := by
  have h : a * (W * (a * c))⁻¹ = (a * a⁻¹) * (c⁻¹ * W⁻¹) := by
    rw [mul_inv, mul_inv]
    ring
  rw [h, mul_inv_cancel₀ ha, one_mul]

theorem gCoef_eq_inv (q t : F) (r : ℕ) :
    gCoef q t r = ((1 - q ^ r) / (1 - t ^ r))⁻¹ := by
  rw [gCoef, inv_div]

/-- **Macdonald VI (2.9), p. 311.** The power sum expansion `g_n = Σ_{|σ| = n} z_σ(q,t)^{-1} p_σ`,
stated for the coefficient of `p_σ` in `g_n`. Macdonald defines `g_n` by the product (2.8) and
deduces (2.9) from (2.6). Here `g_n` is `gFun`, defined by the recursion of the module docstring,
and the statement is proved by induction on `n` from that recursion. -/
theorem macdonald1995_vi_eq_2_9_g_power_sum_expansion [CharZero F] (q t : F) (n : ℕ) (σ : PowType) :
    coeff σ (gFun q t n) = if σ.size = n then (macWeight q t σ)⁻¹ else 0 := by
  classical
  induction n using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    cases n with
    | zero =>
      rw [gFun_zero, coeff_one]
      by_cases h : σ = 0
      · subst h
        simp [macWeight_zero, PowType.size_zero]
      · rw [if_neg (Ne.symm h), if_neg (by rwa [PowType.size_eq_zero_iff])]
    | succ n =>
      have hterm : ∀ r : Fin (n + 1), coeff σ (gCoef q t ((r : ℕ) + 1) •
          (p (Nat.succPNat r) * gFun q t (n - (r : ℕ)))) =
          if σ.size = n + 1 then
            ((((Nat.succPNat r : ℕ+) : ℕ) : F) * (σ (Nat.succPNat r) : F)) * (macWeight q t σ)⁻¹
          else 0 := by
        intro r
        rw [coeff_smul, smul_eq_mul, p, coeff_X_mul']
        by_cases hs : σ (Nat.succPNat r) = 0
        · rw [if_neg (Finsupp.notMem_support_iff.2 hs), hs]
          simp
        · rw [if_pos (Finsupp.mem_support_iff.2 hs), ih (n - r) (by omega)]
          obtain ⟨τ, rfl⟩ : ∃ τ : PowType, σ = τ + Finsupp.single (Nat.succPNat r) 1 :=
            ⟨_, (Finsupp.sub_add_single_one_cancel hs).symm⟩
          have hsize : PowType.size (τ + Finsupp.single (Nat.succPNat r) 1) =
              τ.size + ((r : ℕ) + 1) := by
            rw [PowType.size_add, PowType.size_single, Nat.succPNat_coe, mul_one]
          rw [add_tsub_cancel_right, hsize, macWeight_add_single, Finsupp.add_apply,
            Finsupp.single_eq_same]
          by_cases hn : τ.size + ((r : ℕ) + 1) = n + 1
          · rw [if_pos (by omega), if_pos hn, gCoef_eq_inv]
            have ha : (((Nat.succPNat r : ℕ+) : ℕ) : F) * (((τ (Nat.succPNat r) + 1 : ℕ)) : F) ≠ 0 :=
              mul_ne_zero (Nat.cast_ne_zero.2 (Nat.succPNat r).ne_zero)
                (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
            have hcast : ((Nat.succPNat (r : ℕ) : ℕ+) : ℕ) = (r : ℕ) + 1 := Nat.succPNat_coe _
            rw [inv_mul_inv_eq ha, hcast]
            push_cast
            ring
          · rw [if_neg (by omega), if_neg hn, mul_zero]
      rw [gFun_succ, coeff_smul, coeff_sum, Finset.sum_congr rfl fun r _ => hterm r]
      by_cases hn : σ.size = n + 1
      · simp only [if_pos hn]
        rw [← Finset.sum_mul, smul_eq_mul]
        have hsum : ∑ r : Fin (n + 1),
            ((((Nat.succPNat r : ℕ+) : ℕ) : F) * (σ (Nat.succPNat r) : F)) = (σ.size : F) := by
          rw [PowType.sum_fin_succPNat σ (fun k hk => hn ▸ PowType.le_size_of_mem_support hk)
            (fun k m => (((k : ℕ) : F) * (m : F))) (fun k => by simp), PowType.size,
            Nat.cast_finsupp_sum]
          push_cast
          rfl
        rw [hsum, hn, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)),
          one_mul]
      · simp only [if_neg hn, Finset.sum_const_zero, smul_zero]

/-! ### Partial derivatives -/

/-- `[p_ρ] ∂f/∂p_r = (ρ_r + 1) [p_{ρ + e_r}] f`, where `e_r` is the partition with the single
part `r`. -/
theorem coeff_pderiv (r : ℕ+) (f : SymFun F) (ρ : PowType) :
    coeff ρ (pderiv r f) = ((ρ r : F) + 1) * coeff (ρ + Finsupp.single r 1) f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases hs : s r = 0
    · have hne : s ≠ ρ + Finsupp.single r 1 := by
        intro h
        have h' := congrArg (fun d => d r) h
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h'
        omega
      rw [if_neg hne, hs]
      simp
    · obtain ⟨τ, rfl⟩ : ∃ τ : PowType, s = τ + Finsupp.single r 1 :=
        ⟨_, (Finsupp.sub_add_single_one_cancel hs).symm⟩
      rw [add_tsub_cancel_right, Finsupp.add_apply, Finsupp.single_eq_same]
      by_cases h : τ = ρ
      · subst h
        simp only [if_true]
        push_cast
        ring
      · rw [if_neg h, if_neg (fun h' => h (add_right_cancel h'))]
        ring
  | add f g hf hg =>
    rw [map_add, coeff_add, coeff_add, hf, hg, mul_add]

/-- The Leibniz rule for a finite product. -/
theorem pderiv_prod {ι : Type*} [DecidableEq ι] (i : ℕ+) (s : Finset ι) (f : ι → SymFun F) :
    pderiv i (∏ j ∈ s, f j) = ∑ j ∈ s, (∏ k ∈ s.erase j, f k) * pderiv i (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      mul_comm (pderiv i (f a)), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hj ha).symm,
      Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

/-- `r ∂g_n/∂p_r = gCoef q t r · g_{n-r}` for `r ≤ n`, and `0` for `r > n`. -/
theorem smul_pderiv_gFun [CharZero F] (q t : F) (r : ℕ+) (n : ℕ) :
    ((r : ℕ) : F) • pderiv r (gFun q t n) =
      if (r : ℕ) ≤ n then gCoef q t r • gFun q t (n - r) else 0 := by
  ext ρ
  rw [coeff_smul, smul_eq_mul, coeff_pderiv, macdonald1995_vi_eq_2_9_g_power_sum_expansion, PowType.size_add, PowType.size_single,
    mul_one, macWeight_add_single]
  by_cases hrn : (r : ℕ) ≤ n
  · rw [if_pos hrn, coeff_smul, smul_eq_mul, macdonald1995_vi_eq_2_9_g_power_sum_expansion]
    by_cases h : PowType.size ρ = n - r
    · rw [if_pos (by omega), if_pos h, gCoef_eq_inv]
      have ha : ((r : ℕ) : F) * ((ρ r : F) + 1) ≠ 0 := by
        refine mul_ne_zero (Nat.cast_ne_zero.2 r.ne_zero) ?_
        exact_mod_cast Nat.succ_ne_zero (ρ r)
      rw [inv_mul_inv_eq ha]
      ring
    · rw [if_neg (by omega), if_neg h]
      ring
  · rw [if_neg hrn, if_neg (by omega), coeff_zero]
    ring

/-- `r ∂(g_{e_1} ⋯ g_{e_N})/∂p_r = gCoef q t r · Σ_{j : e_j ≥ r} Π_i g_{e_i - r δ_{ij}}`. -/
theorem smul_pderiv_gComp [CharZero F] (q t : F) {N : ℕ} (r : ℕ+) (e : Fin N →₀ ℕ) :
    ((r : ℕ) : F) • pderiv r (gComp q t ⇑e) =
      ∑ j, if (r : ℕ) ≤ e j then gCoef q t r • gComp q t ⇑(e - Finsupp.single j (r : ℕ))
        else 0 := by
  classical
  unfold gComp
  rw [pderiv_prod, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_smul_comm, smul_pderiv_gFun]
  by_cases h : (r : ℕ) ≤ e j
  · rw [if_pos h, if_pos h, mul_smul_comm]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
    congr 1
    · rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
    · refine Finset.prod_congr rfl fun k hk => ?_
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne' (Finset.ne_of_mem_erase hk).symm,
        tsub_zero]
  · rw [if_neg h, if_neg h, mul_zero]

/-! ### The Cauchy identity, coefficientwise -/

theorem pMon_zero : (pMon 0 : SymFun F) = 1 := rfl

/-- `p_{τ+e_r}(x_1, …, x_N) = Σ_j x_j^r p_τ(x_1, …, x_N)`. -/
theorem toPoly_pMon_add_single (N : ℕ) (τ : PowType) (r : ℕ+) :
    toPoly N (pMon (τ + Finsupp.single r 1) : SymFun F) =
      ∑ j : Fin N, X j ^ (r : ℕ) * toPoly N (pMon τ) := by
  rw [pMon, monomial_add_single, pow_one, map_mul, ← pMon, ← Finset.sum_mul, mul_comm]
  congr 1
  simp [toPoly, psum]

/-- `macWeight_mul_coeff_gComp` with the exponent vector given as `e : Fin N →₀ ℕ`. -/
theorem macWeight_mul_coeff_gComp_aux [CharZero F] {q t : F}
    (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) (ht : ∀ r : ℕ, 0 < r → t ^ r ≠ 1) (N : ℕ)
    (ρ : PowType) : ∀ e : Fin N →₀ ℕ,
      macWeight q t ρ * coeff ρ (gComp q t ⇑e) = coeff e (toPoly N (pMon ρ)) := by
  classical
  induction ρ using PowType.induction_single with
  | h0 =>
    intro e
    rw [macWeight_zero, one_mul, pMon_zero, map_one, coeff_one, ← constantCoeff_eq,
      gComp, map_prod]
    simp only [constantCoeff_eq, macdonald1995_vi_eq_2_9_g_power_sum_expansion, PowType.size_zero, macWeight_zero, inv_one]
    rw [Finset.prod_boole]
    simp only [Finset.mem_univ, true_implies]
    congr 1
    exact propext ⟨fun h => by ext j; exact h j, fun h j => by rw [← h]; rfl⟩
  | hs τ r ih =>
    intro e
    have hc : (1 - q ^ (r : ℕ)) / (1 - t ^ (r : ℕ)) * gCoef q t r = 1 := by
      rw [gCoef_eq_inv]
      refine mul_inv_cancel₀ (div_ne_zero ?_ ?_)
      · exact sub_ne_zero.2 (hq r r.pos).symm
      · exact sub_ne_zero.2 (ht r r.pos).symm
    have hd := congrArg (coeff τ) (smul_pderiv_gComp q t r e)
    rw [coeff_smul, smul_eq_mul, coeff_pderiv, coeff_sum] at hd
    rw [macWeight_add_single, toPoly_pMon_add_single, coeff_sum]
    calc macWeight q t τ * (((r : ℕ) : F) * ((τ r : F) + 1) *
          ((1 - q ^ (r : ℕ)) / (1 - t ^ (r : ℕ)))) * coeff (τ + Finsupp.single r 1) (gComp q t ⇑e)
        = macWeight q t τ * ((1 - q ^ (r : ℕ)) / (1 - t ^ (r : ℕ))) *
          (((r : ℕ) : F) * (((τ r : F) + 1) * coeff (τ + Finsupp.single r 1) (gComp q t ⇑e))) := by
          ring
      _ = ∑ j : Fin N, macWeight q t τ * ((1 - q ^ (r : ℕ)) / (1 - t ^ (r : ℕ))) *
          coeff τ (if (r : ℕ) ≤ e j then gCoef q t r • gComp q t ⇑(e - Finsupp.single j (r : ℕ))
            else 0) := by
          rw [hd, Finset.mul_sum]
      _ = ∑ j : Fin N, coeff e (X j ^ (r : ℕ) * toPoly N (pMon τ)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [X_pow_eq_monomial, coeff_monomial_mul']
          by_cases h : (r : ℕ) ≤ e j
          · rw [if_pos h, if_pos (Finsupp.single_le_iff.2 h), coeff_smul, smul_eq_mul, one_mul,
              ← ih]
            calc macWeight q t τ * ((1 - q ^ (r : ℕ)) / (1 - t ^ (r : ℕ))) *
                  (gCoef q t r * coeff τ (gComp q t ⇑(e - Finsupp.single j (r : ℕ))))
                = ((1 - q ^ (r : ℕ)) / (1 - t ^ (r : ℕ)) * gCoef q t r) *
                  (macWeight q t τ * coeff τ (gComp q t ⇑(e - Finsupp.single j (r : ℕ)))) := by
                  ring
              _ = _ := by rw [hc, one_mul]
          · rw [if_neg h, if_neg (fun h' => h (Finsupp.single_le_iff.1 h')), coeff_zero, mul_zero]

/-- **The Cauchy identity, coefficientwise** (Macdonald VI (2.6), (2.10)). Let `q^r ≠ 1` and
`t^r ≠ 1` for every `r ≥ 1`. For `α : Fin N → ℕ` and a partition `ρ`,
`z_ρ(q,t) [p_ρ](g_{α_1} ⋯ g_{α_N})` is the coefficient of `x^α` in `p_ρ(x_1, …, x_N)`. -/
theorem macWeight_mul_coeff_gComp [CharZero F] {q t : F}
    (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) (ht : ∀ r : ℕ, 0 < r → t ^ r ≠ 1) {N : ℕ}
    (α : Fin N → ℕ) (ρ : PowType) :
    macWeight q t ρ * coeff ρ (gComp q t α) =
      coeff (Finsupp.equivFunOnFinite.symm α) (toPoly N (pMon ρ)) :=
  macWeight_mul_coeff_gComp_aux hq ht N ρ (Finsupp.equivFunOnFinite.symm α)

/-! ### The duality: Macdonald VI (2.11) -/

/-- `g_λ = g_{λ_1} ⋯ g_{λ_N}` for `N = |λ|`, since `λ_i = 0` for `i > ℓ(λ)` and `g_0 = 1`. -/
theorem gProd_eq_gComp (q t : F) (lam : YoungDiagram) :
    gProd q t lam = gComp q t (fun i : Fin lam.size => lam.rowLen i) := by
  unfold gProd gComp
  rw [Fin.prod_univ_eq_prod_range (fun i => gFun q t (lam.rowLen i))]
  refine Finset.prod_subset (Finset.range_subset_range.2 (YoungDiagram.length_le_size lam))
    fun i _ hi => ?_
  rw [YoungDiagram.rowLen_eq_zero_of_length_le (not_lt.1 (Finset.mem_range.not.1 hi)),
    gFun_zero]

/-- **Macdonald VI (2.11).** Let `q^r ≠ 1` and `t^r ≠ 1` for every `r ≥ 1`. For every `f`,
`⟨g_λ, f⟩_{q,t}` is the coefficient of `x^λ = x_1^{λ_1} ⋯ x_N^{λ_N}` in `f(x_1, …, x_N)`,
where `N = |λ|`. No homogeneity of `f` is assumed. -/
theorem macForm_gProd_eq_monCoeff [CharZero F] {q t : F}
    (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) (ht : ∀ r : ℕ, 0 < r → t ^ r ≠ 1)
    (lam : YoungDiagram) (f : SymFun F) :
    macForm q t (gProd q t lam) f = monCoeff lam.size lam f := by
  classical
  unfold macForm monCoeff
  rw [diagForm_comm]
  unfold diagForm
  conv_rhs => rw [f.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [show (monomial ρ (coeff ρ f) : SymFun F) = coeff ρ f • pMon ρ by
      rw [pMon, smul_monomial, smul_eq_mul, mul_one],
    map_smul, coeff_smul, smul_eq_mul, expVec, ← macWeight_mul_coeff_gComp hq ht,
    ← gProd_eq_gComp]
  ring

open Classical in
/-- **Macdonald VI (2.11), p. 311.** The `g_λ` are dual to the monomial basis: `⟨g_λ, m_μ⟩_{q,t} =
δ_{λμ}` for all partitions `λ, μ`, where `q^r ≠ 1` and `t^r ≠ 1` for every `r ≥ 1`. This is the
printed statement, with `g_λ` as `gProd` and `m_μ` as `monomialSF μ`. It is proved from
`macForm_gProd_eq_monCoeff`, and by degree when `|μ| ≠ |λ|`. -/
theorem macdonald1995_vi_eq_2_11_g_dual_to_monomial [CharZero F] {q t : F}
    (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) (ht : ∀ r : ℕ, 0 < r → t ^ r ≠ 1)
    (lam μ : YoungDiagram) :
    macForm q t (gProd q t lam) (monomialSF μ) = if lam = μ then 1 else 0 := by
  by_cases hs : μ.size = lam.size
  · rw [macForm_gProd_eq_monCoeff hq ht, ← hs,
      monCoeff_monomialSF μ lam (by rw [hs]; exact YoungDiagram.length_le_size lam)]
  · rw [if_neg (fun h => hs (by rw [h])), macForm]
    exact diagForm_eq_zero_of_isHomogeneous _ (isHomogeneous_gProd q t lam)
      (isHomogeneous_monomialSF μ) (Ne.symm hs)

end SymFun
