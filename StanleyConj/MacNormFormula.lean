import StanleyConj.MacSkewDuality
import StanleyConj.MWPairFormProof

/-!
# Macdonald's norm formula, from Okounkov's duality

This file proves Macdonald's norm formula `⟨P_λ, P_λ⟩_{q,t} = c'_λ / c_λ`
(`macdonald1995_vi_eq_6_19_norm_formula_holds`), with `c_λ`, `c'_λ` the hook products of
Macdonald VI (8.1), (8.1'). It is Macdonald VI (6.19) with (4.11), and equivalent to
`⟨J_λ, J_λ⟩_{q,t} = c_λ c'_λ`, VI (8.7). The norm formula is used for the Jack norm at the Jack
limit (`JackLimitMain.lean`), in the Matveev–Wei files (`MWFormula.lean`, `MWRule.lean`) and in
`MacSkewDualityMain.lean`. The proof does not use the book's proof. It uses Okounkov's duality `ϖ`,
with `σ = dualAut` (the automorphism `q ↦ t⁻¹`, `t ↦ q⁻¹` of `ℚ(q,t)`), `ϖ = varpi` (the
`σ`-semilinear automorphism of `SymFun QQt` with `ϖ(a p_ρ) = σ(a) γ_ρ p_ρ`),
`γ_ρ = Π_i (1 - t^{-ρ_i}) / (1 - q^{ρ_i})`, `w_ρ(q,t) = ⟨p_ρ, p_ρ⟩_{q,t}` (`macWeight`),
`θ_τ = q^{-n(τ)-|τ|} t^{-n(τ')-|τ|}` (`dualFactor`), `τ ⊢ d`, `τ'` its conjugate, and
`c'_λ = Π_{s ∈ λ} (1 - q^{a(s)+1} t^{l(s)})`:
1. `macForm_varpi_left`: `γ_ρ w_ρ(q,t) = w_ρ(1/t, t)`, so `⟨ϖ f, g⟩_{q,t} = ⟨σ f, g⟩_{1/t,t}`.
2. `gFun_inv_eq`: `g_n(1/t, t) = (-t)^n e_n`; with VI (2.11), `⟨e_κ, f⟩_{1/t,t}` is `(-t)^{-|κ|}`
   times the coefficient of `m_κ` in `f` (`macForm_eProd_eq_monCoeff`).
3. `macForm_inv_triangular_macP`: for `A` monic and triangular at `τ`,
   `⟨A, P_{τ'}⟩_{1/t,t} = (-t)^{-d}`, from the expansion of `P_{τ'}` in the `e_κ` (Macdonald I (2.3)
   and the expansion `P_ν = Σ_κ d(ν; κ) e_κ` (`eq_sum_eCoeff`) with `d(ν; κ) = 0` unless `κ' ≤ ν`
   (`eCoeff_eq_zero_of_not_domLE`) and `d(ν; ν') = 1` (`eCoeff_transpose_self`), all in
   `MWPairFormProof.lean`) and I (1.11)
   (`macdonald1995_i_eq_1_11_dominance_reversed_by_transpose`). Compare Macdonald VI §5,
   Example 2, equation (1) (p. 330).
4. `varpi_macJ`: `σ(c_τ) ϖ(P_τ) = θ_τ c_{τ'} P_{τ'}`.
5. `dualAut_macC`: `σ(c_τ) = (-t)^d θ_τ c'_{τ'}`; hence `⟨P_{τ'}, P_{τ'}⟩ = c'_{τ'} / c_{τ'}`.
The norm formula is not used on the way. The step `varpi_macJ` rests on
`bendali_daddario_2404_03904v2_thm_4_1_shifted_mac_top_part` (the top-degree part of the shifted
Macdonald function) and on interpolation uniqueness.
Exact Sage evidence for the identities: `checks/norm_formula_route.sage` (n ≤ 8).

**Sources.**
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): I (1.11), I (2.3),
  VI (2.8), (2.11), (4.11), (6.19) (p. 339), (8.1), (8.1'), (8.7), VI §5 Example 2.
* A. Okounkov, arXiv:q-alg/9605013v2, §6 (the duality `ϖ`, Proposition 6.1 and Theorem IV), used
  through `varpi_macJ` of `MacSkewDuality.lean`.
* H. Ben Dali and M. D'Adderio, arXiv:2404.03904v2, Theorem 4.1, used through `varpi_macJ`.
-/

open MvPolynomial SymFun

noncomputable section

namespace MacNorm

open MacCongruence Finset

open MacCongruence Finset

/-- `σ(c_τ) = (-t)^{|τ|} θ_τ c'_{τ'}`, where `c_τ = Π_{s ∈ τ} (1 - q^{a(s)} t^{l(s)+1})`,
`c'_{τ'} = Π_{s ∈ τ'} (1 - q^{a(s)+1} t^{l(s)})` is the product of the upper hooks of the conjugate
`τ'`, and `θ_τ = q^{-n(τ)-|τ|} t^{-n(τ')-|τ|}` (`dualFactor`). -/
theorem dualAut_macC (τ : YoungDiagram) :
    dualAut (macC macQ macT τ) = (-macT) ^ τ.size * dualFactor τ *
      ∏ c ∈ τ.transpose.cells, macUpper macQ macT τ.transpose c := by
  have key : ∀ c ∈ τ.cells, dualAut (macLower macQ macT τ c) =
      -(macQ ^ (τ.leg c + 1) * macT ^ τ.arm c)⁻¹ * macUpper macQ macT τ.transpose c.swap := by
    intro c _
    simp only [macUpper, macLower, map_sub, map_one, map_mul, map_pow, dualAut_macQ,
      dualAut_macT]
    rw [← YoungDiagram.arm_eq_leg_transpose, ← leg_eq_arm_transpose]
    have hq := macQ_ne_zero
    have ht := macT_ne_zero
    simp only [inv_pow]
    field_simp
    ring
  rw [macC, map_prod, Finset.prod_congr rfl key, Finset.prod_mul_distrib, prod_cells_transpose]
  congr 1
  rw [Finset.prod_congr rfl fun c _ => neg_eq_neg_one_mul (macQ ^ (τ.leg c + 1) * macT ^ τ.arm c)⁻¹,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_inv_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
    sum_leg_eq_nPart, sum_arm_eq_nPart_transpose, Finset.sum_const, smul_eq_mul, mul_one,
    dualFactor]
  have hcard : τ.cells.card = τ.size := rfl
  rw [hcard]
  have hq : macQ ^ (nPart τ + τ.size) ≠ 0 := pow_ne_zero _ macQ_ne_zero
  have ht : macT ^ τ.size ≠ 0 := pow_ne_zero _ macT_ne_zero
  have ht' : macT ^ nPart τ.transpose ≠ 0 := pow_ne_zero _ macT_ne_zero
  rw [neg_pow, pow_add macT]
  field_simp
  ring

theorem prod_gammaK_mul_macWeight (ρ : PowType) :
    (ρ.prod fun k e => gammaK k ^ e) * macWeight macQ macT ρ = macWeight macT⁻¹ macT ρ := by
  unfold macWeight
  rw [mul_left_comm, ← Finsupp.prod_mul]
  congr 1
  refine Finsupp.prod_congr fun k _ => ?_
  rw [← mul_pow, gammaK, inv_pow]
  congr 1
  have h1 := one_sub_macQ_pow_ne_zero' k
  field_simp

/-- For all `f, g`, `⟨ϖ f, g⟩_{q,t} = ⟨σ f, g⟩_{1/t,t}`, where `σ f` applies `σ` to the
coefficients of `f`. -/
theorem macForm_varpi_left (f g : SymFun QQt) :
    macForm macQ macT (varpi f) g = macForm macT⁻¹ macT (MvPolynomial.map dualAut f) g := by
  unfold macForm
  have h1 : (varpi f).support ⊆ f.support := fun ρ hρ => by
    rw [MvPolynomial.mem_support_iff] at hρ ⊢
    rw [coeff_varpi] at hρ
    intro h; rw [h, map_zero, mul_zero] at hρ; exact hρ rfl
  have h2 : (MvPolynomial.map dualAut f).support ⊆ f.support := fun ρ hρ => by
    rw [MvPolynomial.mem_support_iff] at hρ ⊢
    rw [coeff_map] at hρ
    intro h; rw [h, map_zero] at hρ; exact hρ rfl
  rw [diagForm_eq_sum_of_subset _ h1, diagForm_eq_sum_of_subset _ h2]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [coeff_varpi, coeff_map, ← prod_gammaK_mul_macWeight]
  ring




theorem gCoef_inv (r : ℕ) (hr : 0 < r) : gCoef macT⁻¹ macT r = -macT ^ r := by
  have ht : macT ^ r ≠ 0 := pow_ne_zero _ macT_ne_zero
  have h1 : (1 - macT⁻¹ ^ r : QQt) ≠ 0 := by
    have := one_sub_macT_inv_pow_ne_zero' ⟨r, hr⟩
    simpa using this
  rw [gCoef, div_eq_iff h1, inv_pow]
  field_simp
  ring

/-- `g_n(x; 1/t, t) = (-t)^n e_n` for every `n`, where `g_n` is the function of Macdonald VI (2.8)
(`gFun`). -/
theorem gFun_inv_eq (n : ℕ) : gFun macT⁻¹ macT n = (-macT) ^ n • (eFun n : SymFun QQt) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [gFun_zero, eFun_zero, pow_zero, one_smul]
    rw [gFun_succ, eFun_eq (Nat.succ_ne_zero n)]
    have hL : ∑ r : Fin (n + 1), gCoef macT⁻¹ macT ((r : ℕ) + 1) •
        (p (Nat.succPNat r) * gFun macT⁻¹ macT (n - (r : ℕ))) =
        ∑ r ∈ Finset.range (n + 1), (-macT) ^ (n + 1) • ((-1 : SymFun QQt) ^ r *
          eFun (n - r) * pNat (r + 1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun r => gCoef macT⁻¹ macT (r + 1) •
        (p (Nat.succPNat r) * gFun macT⁻¹ macT (n - r)))]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrn : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
      rw [ih (n - r) (by omega), gCoef_inv (r + 1) (Nat.succ_pos r)]
      have hp : (p (Nat.succPNat r) : SymFun QQt) = pNat (r + 1) := by
        simp [pNat, Nat.succPNat]
      rw [hp, mul_smul_comm, smul_smul]
      have hsplit : (-macT : QQt) ^ (n + 1) = (-macT) ^ (r + 1) * (-macT) ^ (n - r) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit]
      rw [show ((-1 : SymFun QQt) ^ r * eFun (n - r) * pNat (r + 1)) =
          (C ((-1 : QQt) ^ r)) * (pNat (r + 1) * eFun (n - r)) by simp [map_pow]; ring]
      rw [← smul_eq_C_mul, smul_smul]
      congr 1
      have h2 : ((-1 : QQt) ^ r) ^ 2 = 1 := by rw [← pow_mul, pow_mul']; simp
      rw [neg_pow macT (r + 1), pow_succ (-1 : QQt) r]
      linear_combination (macT * macT ^ r * macT ^ (n - r) * (-1 : QQt) ^ (n - r)) * h2
    have hR : ((Finset.HasAntidiagonal.antidiagonal (n + 1)).filter fun a => a.1 < n + 1).sum
        (fun a => (-1 : SymFun QQt) ^ a.1 * eFun a.1 * pNat a.2) =
        ∑ r ∈ Finset.range (n + 1), (-1 : SymFun QQt) ^ (n - r) * eFun (n - r) *
          pNat (r + 1) := by
      rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => if i < n + 1 then (-1 : SymFun QQt) ^ i * eFun i * pNat j else 0),
        Finset.sum_range_succ, if_neg (lt_irrefl _), add_zero]
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrn : r < n + 1 := Finset.mem_range.1 hr
      rw [if_pos (by omega)]
      congr 2 <;> omega
    rw [hL, hR]
    simp only [Nat.succ_eq_add_one, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrn : r < n + 1 := Finset.mem_range.1 hr
    have hs : (-1 : SymFun QQt) ^ (n + 1 + 1) * ((-1) ^ (n - r) * eFun (n - r) * pNat (r + 1)) =
        (-1) ^ r * eFun (n - r) * pNat (r + 1) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_add,
        show n + 1 + 1 + (n - r) = r + 2 * (n - r + 1) by omega, pow_add, pow_mul]
      simp
    rw [hs, smul_comm]

theorem gProd_inv_eq (κ : YoungDiagram) :
    gProd macT⁻¹ macT κ = (-macT) ^ κ.size • (eProd κ : SymFun QQt) := by
  unfold gProd eProd YoungDiagram.rowLens
  simp only [gFun_inv_eq, smul_eq_C_mul]
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
    ← YoungDiagram.size_eq_sum_rowLen, List.map_map, prod_map_range']
  rfl

/-- For every partition `κ` and every `f`, `⟨e_κ, f⟩_{1/t,t} = (-t)^{-|κ|}` times the coefficient
of `x^κ` in `f(x_1, …, x_{|κ|})`, that is, of `m_κ` in `f`. -/
theorem macForm_eProd_eq_monCoeff (κ : YoungDiagram) (f : SymFun QQt) :
    macForm macT⁻¹ macT (eProd κ) f = ((-macT) ^ κ.size)⁻¹ * monCoeff κ.size κ f := by
  have hq : ∀ r : ℕ, 0 < r → (macT⁻¹ : QQt) ^ r ≠ 1 := fun r hr h => by
    apply macT_pow_ne_one' ⟨r, hr⟩
    rw [inv_pow] at h
    simpa using (inv_eq_one.1 h)
  have ht : ∀ r : ℕ, 0 < r → (macT : QQt) ^ r ≠ 1 := fun r hr => macT_pow_ne_one' ⟨r, hr⟩
  have h := macForm_gProd_eq_monCoeff hq ht κ f
  rw [gProd_inv_eq, macForm_smul_left] at h
  have h0 : ((-macT : QQt) ^ κ.size) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 macT_ne_zero)
  rw [← h, inv_mul_cancel_left₀ h0]




/-- Terms of index at least `ℓ(σ)` vanish. -/
theorem sum_range_extend (σ : YoungDiagram) (g : ℕ → ℕ) (hg : g 0 = 0) {M : ℕ}
    (hM : σ.length ≤ M) :
    ∑ i ∈ range M, g (σ.rowLen i) = ∑ i ∈ range σ.length, g (σ.rowLen i) := by
  rw [← Finset.sum_range_add_sum_Ico _ hM, Finset.sum_eq_zero (s := Ico σ.length M), add_zero]
  intro i hi
  rw [YoungDiagram.rowLen_eq_zero_of_length_le (Finset.mem_Ico.1 hi).1, hg]

theorem sum_colLen_eq_sum_min (σ : YoungDiagram) (k : ℕ) {M : ℕ} (hM : σ.length ≤ M) :
    ∑ j ∈ range k, σ.colLen j = ∑ i ∈ range M, min (σ.rowLen i) k := by
  have h := YoungDiagram.sum_min_colLen σ.transpose k
  simp only [YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose] at h
  rw [← h, sum_range_extend σ (fun x => min x k) (by simp) hM]
  rfl

/-- **Macdonald I (1.11), p. 7.** Conjugation reverses dominance: if `μ ≤ λ` in dominance order,
then `λ' ≤ μ'`. The book states the equivalence `λ ≥ μ ⟺ μ' ≥ λ'`. The Lean statement is one
direction, which gives the other when applied to the conjugates. -/
theorem macdonald1995_i_eq_1_11_dominance_reversed_by_transpose {μ lam : YoungDiagram} (h : μ.DomLE lam) :
    lam.transpose.DomLE μ.transpose := by
  obtain ⟨hs, hp⟩ := h
  refine ⟨by rw [YoungDiagram.size_transpose, YoungDiagram.size_transpose, hs], fun k => ?_⟩
  simp only [YoungDiagram.rowLen_transpose]
  set M := μ.length + lam.length with hMdef
  rw [sum_colLen_eq_sum_min lam k (M := M) (by omega), sum_colLen_eq_sum_min μ k (M := M) (by omega)]
  have hsize : ∀ σ : YoungDiagram, σ.length ≤ M → ∑ i ∈ range M, σ.rowLen i = σ.size := by
    intro σ hσ
    exact (sum_range_extend σ (fun x => x) rfl hσ).trans (YoungDiagram.size_eq_sum_rowLen σ).symm
  have hsplit : ∀ σ : YoungDiagram, ∑ i ∈ range M, min (σ.rowLen i) k +
      ∑ i ∈ range M, (σ.rowLen i - k) = ∑ i ∈ range M, σ.rowLen i := by
    intro σ
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by omega
  have key : ∑ i ∈ range M, (μ.rowLen i - k) ≤ ∑ i ∈ range M, (lam.rowLen i - k) := by
    set r := μ.colLen k with hrdef
    have hr : r ≤ M := (μ.colLen_anti 0 k (Nat.zero_le _)).trans (by
      show μ.length ≤ M; omega)
    have h1 : ∑ i ∈ range M, (μ.rowLen i - k) = ∑ i ∈ range r, (μ.rowLen i - k) := by
      rw [← Finset.sum_range_add_sum_Ico _ hr, Finset.sum_eq_zero (s := Ico r M), add_zero]
      intro i hi
      have hi' : r ≤ i := (Finset.mem_Ico.1 hi).1
      have : ¬ k < μ.rowLen i := by
        rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
        omega
      omega
    have h2 : ∑ i ∈ range r, (μ.rowLen i - k) + r * k = ∑ i ∈ range r, μ.rowLen i := by
      have : ∑ i ∈ range r, (μ.rowLen i - k) + ∑ _i ∈ range r, k =
          ∑ i ∈ range r, μ.rowLen i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have : k < μ.rowLen i := by
          rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
          exact Finset.mem_range.1 hi
        omega
      rwa [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    have h3 : ∑ i ∈ range r, lam.rowLen i ≤ ∑ i ∈ range r, (lam.rowLen i - k) + r * k := by
      have : ∑ i ∈ range r, lam.rowLen i ≤ ∑ i ∈ range r, (lam.rowLen i - k) +
          ∑ _i ∈ range r, k := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => by omega
      rwa [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    have h4 : ∑ i ∈ range r, (lam.rowLen i - k) ≤ ∑ i ∈ range M, (lam.rowLen i - k) :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hr)
    have h5 := hp r
    omega
  have e1 := hsplit lam
  have e2 := hsplit μ
  rw [hsize lam (by omega)] at e1
  rw [hsize μ (by omega)] at e2
  omega




/-- Let `P` be the Macdonald family and `τ ⊢ d`, and read the coefficients of monomials in `d`
variables. If the coefficient of `m_τ` in `A` is `1` and every `m_μ` with `ℓ(μ) ≤ d` and nonzero
coefficient in `A` has `μ ≤ τ` in dominance order, then `⟨A, P_{τ'}⟩_{1/t,t} = (-t)^{-d}`. -/
theorem macForm_inv_triangular_macP {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (τ : YoungDiagram) (A : SymFun QQt)
    (hmon : monCoeff τ.size τ A = 1)
    (htri : ∀ μ : YoungDiagram, μ.length ≤ τ.size → monCoeff τ.size μ A ≠ 0 → μ.DomLE τ) :
    macForm macT⁻¹ macT A (P τ.transpose) = ((-macT) ^ τ.size)⁻¹ := by
  classical
  have hsz : τ.transpose.size = τ.size := YoungDiagram.size_transpose τ
  have hmemP : ∀ σ : YoungDiagram, σ ∈ YoungDiagram.partitionsOf τ.transpose.size ↔
      σ.size = τ.transpose.size := fun σ => Set.Finite.mem_toFinset _
  have hlin : ∀ (s : Finset YoungDiagram) (c : YoungDiagram → QQt)
      (g : YoungDiagram → SymFun QQt), macForm macT⁻¹ macT A (∑ κ ∈ s, c κ • g κ) =
        ∑ κ ∈ s, c κ * macForm macT⁻¹ macT A (g κ) := by
    intro s c g
    unfold macForm diagForm
    simp only [coeff_sum, coeff_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ρ _ => by ring
  have hcomm : ∀ κ, macForm macT⁻¹ macT A (eProd κ) =
      ((-macT) ^ κ.size)⁻¹ * monCoeff κ.size κ A := fun κ => by
    rw [← macForm_eProd_eq_monCoeff]; unfold macForm; exact diagForm_comm _ _ _
  rw [eq_sum_eCoeff hP τ.transpose, hlin, Finset.sum_eq_single τ]
  · have h1 := eCoeff_transpose_self hP τ.transpose
    rw [YoungDiagram.transpose_transpose] at h1
    rw [h1, hcomm, hmon, one_mul, mul_one]
  · intro κ hκ hne
    have hκs : κ.size = τ.transpose.size := (hmemP κ).1 hκ
    by_cases he : eCoeff P τ.transpose κ = 0
    · rw [he, zero_mul]
    have hd1 : κ.transpose.DomLE τ.transpose := by
      by_contra h
      exact he (eCoeff_eq_zero_of_not_domLE hP hκs h)
    rw [hcomm, hκs, hsz]
    by_cases hm : monCoeff τ.size κ A = 0
    · rw [hm, mul_zero, mul_zero]
    have hd2 : κ.DomLE τ :=
      htri κ ((YoungDiagram.length_le_size κ).trans (le_of_eq (hκs.trans hsz))) hm
    have heq : κ.transpose = τ.transpose := domLE_antisymm hd1 (macdonald1995_i_eq_1_11_dominance_reversed_by_transpose hd2)
    exact absurd (by rw [← YoungDiagram.transpose_transpose κ, heq,
      YoungDiagram.transpose_transpose]) hne
  · intro h
    exact absurd ((hmemP τ).2 hsz.symm) h

theorem macForm_map_dualAut_macP {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (τ : YoungDiagram) :
    macForm macT⁻¹ macT (MvPolynomial.map dualAut (P τ)) (P τ.transpose) =
      ((-macT) ^ τ.size)⁻¹ := by
  have hA := hP.map dualAut
  exact macForm_inv_triangular_macP hP τ _ (hA.monic τ) (fun μ hμ h => hA.triangular τ μ hμ h)

theorem macForm_macP_transpose {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (τ : YoungDiagram) :
    macForm macQ macT (P τ.transpose) (P τ.transpose) =
      (∏ c ∈ τ.transpose.cells, macUpper macQ macT τ.transpose c) /
        macC macQ macT τ.transpose := by
  have hJ := varpi_macJ hP τ
  unfold macJ at hJ
  rw [varpi_smul] at hJ
  have hc : dualAut (macC macQ macT τ) ≠ 0 := (map_ne_zero _).2 (macC_ne_zero τ)
  have h2 : varpi (P τ) = (dualAut (macC macQ macT τ))⁻¹ •
      (dualFactor τ • (macC macQ macT τ.transpose • P τ.transpose)) := by
    rw [← hJ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h1 : macForm macQ macT (varpi (P τ)) (P τ.transpose) = ((-macT) ^ τ.size)⁻¹ := by
    rw [macForm_varpi_left]; exact macForm_map_dualAut_macP hP τ
  rw [h2, macForm_smul_left, macForm_smul_left, macForm_smul_left, dualAut_macC] at h1
  have he := dualFactor_ne_zero τ
  have hc' := macC_ne_zero τ.transpose
  have ht : (-macT : QQt) ^ τ.size ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 macT_ne_zero)
  have hU : ∏ c ∈ τ.transpose.cells, macUpper macQ macT τ.transpose c ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun _ _ =>
      one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inl (Nat.succ_ne_zero _))
  generalize macForm macQ macT (P τ.transpose) (P τ.transpose) = N at h1 ⊢
  generalize ∏ c ∈ τ.transpose.cells, macUpper macQ macT τ.transpose c = U at h1 hU ⊢
  generalize macC macQ macT τ.transpose = C at h1 hc' ⊢
  generalize dualFactor τ = e at h1 he
  generalize (-macT : QQt) ^ τ.size = T at h1 ht
  rw [eq_div_iff hc']
  field_simp at h1
  apply mul_left_cancel₀ (mul_ne_zero ht he)
  linear_combination T * e * h1

/-- Proof of `macdonald1995_vi_eq_6_19_norm_formula` (Macdonald VI (6.19), p. 339, with (4.11)):
`⟨P_λ, P_λ⟩_{q,t} = c'_λ / c_λ`. It is `macForm_macP_transpose` (the norm of `P_{τ'}`, step 5 of
the module docstring) at `τ = λ'`. -/
theorem macdonald1995_vi_eq_6_19_norm_formula_proof : macdonald1995_vi_eq_6_19_norm_formula := by
  intro P hP lam
  have h := macForm_macP_transpose hP lam.transpose
  rwa [YoungDiagram.transpose_transpose] at h

end MacNorm

namespace MacCongruence

/-- Proof of `macdonald1995_vi_eq_6_19_norm_formula`, Macdonald's norm formula
`⟨P_λ, P_λ⟩_{q,t} = c'_λ / c_λ` (Macdonald VI (6.19) with (4.11), equivalent to (8.7)), in the
namespace `MacCongruence`. It is `MacNorm.macdonald1995_vi_eq_6_19_norm_formula_proof`. -/
theorem macdonald1995_vi_eq_6_19_norm_formula_holds : macdonald1995_vi_eq_6_19_norm_formula := MacNorm.macdonald1995_vi_eq_6_19_norm_formula_proof

end MacCongruence
