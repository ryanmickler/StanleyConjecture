import StanleyConj.JackLimitMain
import StanleyConj.JackStanleyCited

/-!
# Stanley's duality for Jack functions, proved

This file proves Stanley's duality for Jack functions, Stanley (1989), Corollary 3.5 (Macdonald
VI (10.24)): if `J_λ = Σ_ρ c_{λρ}(α) p_ρ`, then `J_{λ'} = Σ_ρ (−α)^{|λ|−ℓ(ρ)} c_{λρ}(1/α) p_ρ`.
The statement is `SymFun.stanley1989_cor_3_5_jack_duality` (`JackStanleyCited.lean`) and the proof
is `SymFun.stanley1989_cor_3_5_jack_duality_of_limit`.

Notation: `α = jackAlpha`, `ι = invAlpha` (the automorphism `α ↦ 1/α` of `ℚ(α)`), `P` the Jack
family (`IsJackP`), `J_λ = c_λ(α) P_λ`, `c'_λ(α) = Π_{s ∈ λ} h^*_λ(s)` the product of the upper
hooks (`jackCU`), `λ'` the conjugate partition, `n = |λ|`, `e_μ = e_{μ_1} e_{μ_2} ⋯` (`eProd`),
and `g_n(x; q, t)` the function of Macdonald VI (2.8) (`gFun`), `g_κ = g_{κ_1} g_{κ_2} ⋯`
(`gProd`).

* `DualityProof.dmap`: the ring endomorphism of `SymFun ℚ(α)` that applies `ι` to the
  coefficients and sends `p_k` to `(−α)^{k−1} p_k` (the map `SymFun.dualMap` of
  `JackVPieriDerive.lean`, restated here because that file imports this one).
* `DualityProof.monCoeff_dmap`: the coefficient of `m_μ` in `dmap g` is
  `α^{|μ|} ι⟨e_μ, g⟩_α`. Proof: with `u = −α`, Macdonald VI (2.11) at `(q, t) = (u^{-1}, u)`
  (`macForm_gProd_eq_monCoeff`), `g_n(u^{-1}, u) = (−u)^n e_n` (`gFun_inv_eq_gen`), and
  `⟨e_μ, dmap g⟩_{u^{-1},u} = ι⟨e_μ, g⟩_α`, because
  `(−α)^{k−1} (1 − u^{−k})/(1 − u^k) = 1/α` for every `k ≥ 1` (`dmap_factor`).
* `DualityProof.jackForm_eProd_P_eq_zero`, `DualityProof.jackForm_eProd_P_self`:
  `⟨e_μ, P_{λ'}⟩_α = 0` unless `μ ≤ λ` in dominance order, and `⟨e_λ, P_{λ'}⟩_α = ⟨P_{λ'}, P_{λ'}⟩_α`.
  Proof: `e_{σ'} − P_σ` is a combination of the `P_κ` with `κ < σ` (Macdonald I (2.3) and
  `mem_span_of_monCoeff`), and conjugation reverses dominance (Macdonald I (1.11)).
* `DualityProof.isJackP_dualFamily`: the family `λ ↦ c_λ^{-1} dmap(J_{λ'})` is a Jack family.
  Triangularity and monicity from the two items above with the norm formula
  `⟨P_{λ'}, P_{λ'}⟩_α = c'_{λ'}/c_{λ'}` (`jackForm_P_self`) and `α^n ι(c'_{λ'}) = c_λ`;
  orthogonality from `⟨dmap f, dmap g⟩_α = α^{2d} ι⟨f, g⟩_α` (`jackForm_dmap`).
* `DualityProof.dmap_jackJ_transpose`: `dmap(J_{λ'}) = J_λ`, by the uniqueness of the Jack family
  (`JackLimit.jackP_unique`).

**Sources.**
* R. P. Stanley, Adv. Math. 77 (1989), 76–115: Corollary 3.5, p. 86.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): VI (10.24), p. 381,
  VI (2.8), (2.9), (2.11), p. 311, I (1.11), p. 7, I (2.3), p. 20.
-/

open YoungDiagram MvPolynomial

noncomputable section

namespace SymFun

namespace DualityProof

/-! ### Power types -/

/-- For a power type `ρ` (a partition indexing `p_ρ`), the length `ℓ(ρ)` is at most the size
`|ρ|`. -/
theorem powLength_le_powSize (ρ : PowType) : ρ.length ≤ ρ.size := by
  unfold PowType.length PowType.size Finsupp.sum
  exact Finset.sum_le_sum fun k _ => Nat.le_mul_of_pos_left _ k.pos

/-- `Σ_k (k − 1) ρ(k) + ℓ(ρ) = |ρ|`. -/
theorem sum_pred_mul_add_length (ρ : PowType) :
    (ρ.sum fun k m => ((k : ℕ) - 1) * m) + ρ.length = ρ.size := by
  unfold PowType.length PowType.size Finsupp.sum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  show ((k : ℕ) - 1) * ρ k + ρ k = (k : ℕ) * ρ k
  obtain ⟨n, hn⟩ : ∃ n, (k : ℕ) = n + 1 := ⟨(k : ℕ) - 1, by have := k.pos; omega⟩
  rw [hn, Nat.add_sub_cancel]
  ring

/-- A nonzero coefficient of a homogeneous `f` of degree `n` sits at a `ρ` with `|ρ| = n`. -/
theorem size_of_coeff_ne_zero {f : SymFun (RatFunc ℚ)} {n : ℕ} (hf : IsHomogeneous f n)
    {ρ : PowType} (h : coeff ρ f ≠ 0) : ρ.size = n := by
  have e : PowType.size ρ = Finsupp.weight (fun k : ℕ+ => (k : ℕ)) ρ := by
    simp only [PowType.size, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [e]
  exact hf h

/-- The image of a monomial under `p_k ↦ a_k p_k`. -/
theorem aeval_scale_monomial (a : ℕ+ → RatFunc ℚ) (ρ : PowType) (c : RatFunc ℚ) :
    MvPolynomial.aeval (fun k : ℕ+ => C (a k) * X k) (monomial ρ c : SymFun (RatFunc ℚ)) =
      monomial ρ (c * ρ.prod fun k m => a k ^ m) := by
  rw [aeval_monomial, monomial_eq, algebraMap_eq, C_mul, mul_assoc]
  congr 1
  simp only [mul_pow, Finsupp.prod_mul, ← map_pow]
  rw [map_finsuppProd]

/-- The `p_ρ`-coefficient of the image of `g` under `p_k ↦ a_k p_k`. -/
theorem coeff_aeval_scale (a : ℕ+ → RatFunc ℚ) (g : SymFun (RatFunc ℚ)) (ρ : PowType) :
    coeff ρ (MvPolynomial.aeval (fun k : ℕ+ => C (a k) * X k) g) =
      coeff ρ g * ρ.prod fun k m => a k ^ m := by
  classical
  conv_lhs => rw [g.as_sum]
  rw [map_sum, coeff_sum]
  simp only [aeval_scale_monomial, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, zero_mul]

/-! ### The map `dmap` -/

/-- The ring endomorphism of Stanley's duality (Stanley (1989), Corollary 3.5): `α ↦ 1/α` on the
coefficients, followed by `p_k ↦ (−α)^{k−1} p_k`. It sends `J_{λ'}` to `J_λ`
(`dmap_jackJ_transpose`). -/
def dmap : SymFun (RatFunc ℚ) →+* SymFun (RatFunc ℚ) :=
  (MvPolynomial.aeval fun k : ℕ+ => C ((-jackAlpha) ^ ((k : ℕ) - 1)) * X k :
      SymFun (RatFunc ℚ) →ₐ[RatFunc ℚ] SymFun (RatFunc ℚ)).toRingHom.comp
    (MvPolynomial.map invAlpha)

/-- `[p_ρ] dmap f = ι([p_ρ] f) Π_k ((−α)^{k−1})^{ρ(k)}`. -/
theorem coeff_dmap_prod (f : SymFun (RatFunc ℚ)) (ρ : PowType) :
    coeff ρ (dmap f) =
      invAlpha (coeff ρ f) * ρ.prod fun k m => ((-jackAlpha) ^ ((k : ℕ) - 1)) ^ m := by
  have h1 : dmap f = MvPolynomial.aeval
      (fun k : ℕ+ => C ((-jackAlpha) ^ ((k : ℕ) - 1)) * X k) (MvPolynomial.map invAlpha f) := rfl
  rw [h1, coeff_aeval_scale, coeff_map]

/-- `[p_ρ] dmap f = (−α)^{|ρ|−ℓ(ρ)} ι([p_ρ] f)`. -/
theorem coeff_dmap (f : SymFun (RatFunc ℚ)) (ρ : PowType) :
    coeff ρ (dmap f) = (-jackAlpha) ^ (ρ.size - ρ.length) * invAlpha (coeff ρ f) := by
  have h1 : dmap f = MvPolynomial.aeval
      (fun k : ℕ+ => C ((-jackAlpha) ^ ((k : ℕ) - 1)) * X k) (MvPolynomial.map invAlpha f) := rfl
  rw [h1, coeff_aeval_scale, coeff_map, mul_comm]
  congr 1
  have h2 := sum_pred_mul_add_length ρ
  rw [show ρ.size - ρ.length = ρ.sum fun k m => ((k : ℕ) - 1) * m by omega]
  unfold Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun k _ => (pow_mul _ _ _).symm

/-- `dmap (c f) = ι(c) dmap f`. -/
theorem dmap_smul (c : RatFunc ℚ) (f : SymFun (RatFunc ℚ)) :
    dmap (c • f) = invAlpha c • dmap f := by
  ext ρ
  rw [coeff_smul, coeff_dmap_prod, coeff_dmap_prod, coeff_smul, smul_eq_mul, smul_eq_mul, map_mul]
  ring

/-- If `f` is homogeneous of degree `n`, then so is `dmap f`. -/
theorem isHomogeneous_dmap {f : SymFun (RatFunc ℚ)} {n : ℕ} (hf : IsHomogeneous f n) :
    IsHomogeneous (dmap f) n := by
  intro d hd
  apply hf
  intro h0
  apply hd
  rw [coeff_dmap_prod, h0, map_zero, zero_mul]

/-- `⟨dmap f, dmap g⟩_α = α^{2d} ι⟨f, g⟩_α` when every `p_ρ` in `f` has `|ρ| = d`. -/
theorem jackForm_dmap {f g : SymFun (RatFunc ℚ)} {d : ℕ}
    (hf : ∀ ρ ∈ f.support, PowType.size ρ = d) :
    jackForm jackAlpha (dmap f) (dmap g) =
      jackAlpha ^ (2 * d) * invAlpha (jackForm jackAlpha f g) := by
  have hsub : (dmap f).support ⊆ f.support := by
    intro ρ hρ
    rw [mem_support_iff] at hρ ⊢
    intro h0
    apply hρ
    rw [coeff_dmap, h0, map_zero, mul_zero]
  rw [jackForm, diagForm_eq_sum_of_subset _ hsub, jackForm, diagForm, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [coeff_dmap, coeff_dmap, jackWeight, map_mul, map_mul, map_mul,
    map_natCast, map_pow, invAlpha_X]
  have hd := hf ρ hρ
  have hl := powLength_le_powSize ρ
  obtain ⟨e, hρe⟩ : ∃ e, ρ.size = e + ρ.length := ⟨ρ.size - ρ.length, by omega⟩
  rw [← hd, hρe, Nat.add_sub_cancel, neg_pow]
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rcases neg_one_pow_eq_or (RatFunc ℚ) e with h | h <;>
  · rw [h]
    simp only [inv_pow]
    field_simp
    ring

/-! ### `g_n(1/t, t) = (−t)^n e_n` -/

section GInv

variable {F : Type*} [Field F]

theorem gCoef_inv_gen {t : F} (ht : t ≠ 0) {r : ℕ} (h1 : (1 - t⁻¹ ^ r : F) ≠ 0) :
    gCoef t⁻¹ t r = -t ^ r := by
  have htr : t ^ r ≠ 0 := pow_ne_zero _ ht
  rw [gCoef, div_eq_iff h1, inv_pow]
  field_simp
  ring

/-- For `t ≠ 0` in a field `F` with `t^{-r} ≠ 1` for every `r ≥ 1`, `g_n(1/t, t) = (−t)^n e_n`,
with `g_n` of Macdonald VI (2.8) (the computation of `MacNorm.gFun_inv_eq` for any such `t`). -/
theorem gFun_inv_eq_gen {t : F} (ht : t ≠ 0) (h1 : ∀ r : ℕ, 0 < r → (1 - t⁻¹ ^ r : F) ≠ 0)
    (n : ℕ) : gFun t⁻¹ t n = (-t) ^ n • (eFun n : SymFun F) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [gFun_zero, eFun_zero, pow_zero, one_smul]
    rw [gFun_succ, eFun_eq (Nat.succ_ne_zero n)]
    have hL : ∑ r : Fin (n + 1), gCoef t⁻¹ t ((r : ℕ) + 1) •
        (p (Nat.succPNat r) * gFun t⁻¹ t (n - (r : ℕ))) =
        ∑ r ∈ Finset.range (n + 1), (-t) ^ (n + 1) • ((-1 : SymFun F) ^ r *
          eFun (n - r) * pNat (r + 1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun r => gCoef t⁻¹ t (r + 1) •
        (p (Nat.succPNat r) * gFun t⁻¹ t (n - r)))]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrn : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
      rw [ih (n - r) (by omega), gCoef_inv_gen ht (h1 (r + 1) (Nat.succ_pos r))]
      have hp : (p (Nat.succPNat r) : SymFun F) = pNat (r + 1) := by
        simp [pNat, Nat.succPNat]
      rw [hp, mul_smul_comm, smul_smul]
      have hsplit : (-t : F) ^ (n + 1) = (-t) ^ (r + 1) * (-t) ^ (n - r) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit]
      rw [show ((-1 : SymFun F) ^ r * eFun (n - r) * pNat (r + 1)) =
          (C ((-1 : F) ^ r)) * (pNat (r + 1) * eFun (n - r)) by simp [map_pow]; ring]
      rw [← smul_eq_C_mul, smul_smul]
      congr 1
      have h2 : ((-1 : F) ^ r) ^ 2 = 1 := by rw [← pow_mul, pow_mul']; simp
      rw [neg_pow t (r + 1), pow_succ (-1 : F) r]
      linear_combination (t * t ^ r * t ^ (n - r) * (-1 : F) ^ (n - r)) * h2
    have hR : ((Finset.HasAntidiagonal.antidiagonal (n + 1)).filter fun a => a.1 < n + 1).sum
        (fun a => (-1 : SymFun F) ^ a.1 * eFun a.1 * pNat a.2) =
        ∑ r ∈ Finset.range (n + 1), (-1 : SymFun F) ^ (n - r) * eFun (n - r) *
          pNat (r + 1) := by
      rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => if i < n + 1 then (-1 : SymFun F) ^ i * eFun i * pNat j else 0),
        Finset.sum_range_succ, if_neg (lt_irrefl _), add_zero]
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrn : r < n + 1 := Finset.mem_range.1 hr
      rw [if_pos (by omega)]
      congr 2; omega
    rw [hL, hR]
    simp only [Nat.succ_eq_add_one, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrn : r < n + 1 := Finset.mem_range.1 hr
    have hs : (-1 : SymFun F) ^ (n + 1 + 1) * ((-1) ^ (n - r) * eFun (n - r) * pNat (r + 1)) =
        (-1) ^ r * eFun (n - r) * pNat (r + 1) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_add,
        show n + 1 + 1 + (n - r) = r + 2 * (n - r + 1) by omega, pow_add, pow_mul]
      simp
    rw [hs, smul_comm]

/-- For `t ≠ 0` in a field `F` with `t^{-r} ≠ 1` for every `r ≥ 1`, and every partition `κ`,
`g_κ(1/t, t) = (−t)^{|κ|} e_κ`, with `g_κ = g_{κ_1} g_{κ_2} ⋯` and `e_κ = e_{κ_1} e_{κ_2} ⋯`. -/
theorem gProd_inv_eq_gen {t : F} (ht : t ≠ 0) (h1 : ∀ r : ℕ, 0 < r → (1 - t⁻¹ ^ r : F) ≠ 0)
    (κ : YoungDiagram) : gProd t⁻¹ t κ = (-t) ^ κ.size • (eProd κ : SymFun F) := by
  unfold gProd eProd YoungDiagram.rowLens
  simp only [gFun_inv_eq_gen ht h1, smul_eq_C_mul]
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
    ← YoungDiagram.size_eq_sum_rowLen, List.map_map, prod_map_range']
  rfl

end GInv

/-! ### The coefficient of `m_μ` in `dmap g` -/

/-- `(−α)^r ≠ 1` for `r ≥ 1`. -/
theorem neg_alpha_pow_ne_one {r : ℕ} (hr : 0 < r) : ((-jackAlpha) ^ r : RatFunc ℚ) ≠ 1 := by
  intro h
  have e : ((-jackAlpha) ^ r : RatFunc ℚ) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) ((-Polynomial.X) ^ r) := by
    rw [map_pow, map_neg, RatFunc.algebraMap_X]
  rw [e, ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ))] at h
  have h2 := RatFunc.algebraMap_injective ℚ h
  have h3 := congrArg Polynomial.natDegree h2
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_neg, Polynomial.natDegree_X,
    Polynomial.natDegree_one] at h3
  omega

theorem neg_alpha_ne_zero : (-jackAlpha : RatFunc ℚ) ≠ 0 := neg_ne_zero.2 RatFunc.X_ne_zero

theorem neg_alpha_inv_pow_ne_one {r : ℕ} (hr : 0 < r) :
    (((-jackAlpha)⁻¹) ^ r : RatFunc ℚ) ≠ 1 := by
  rw [inv_pow, ne_eq, inv_eq_one]
  exact neg_alpha_pow_ne_one hr

theorem one_sub_neg_alpha_inv_pow_ne_zero (r : ℕ) (hr : 0 < r) :
    (1 - ((-jackAlpha)⁻¹) ^ r : RatFunc ℚ) ≠ 0 :=
  sub_ne_zero.2 (Ne.symm (neg_alpha_inv_pow_ne_one hr))

/-- `m_μ`-coefficients as a Macdonald pairing at `(q, t) = (u^{-1}, u)`, `u = −α`:
`[m_μ] f = α^{|μ|} ⟨e_μ, f⟩_{u^{-1}, u}` (Macdonald VI (2.11) with `g_n(u^{-1}, u) = α^n e_n`). -/
theorem monCoeff_eq_macForm_eProd (μ : YoungDiagram) (f : SymFun (RatFunc ℚ)) :
    monCoeff μ.size μ f =
      jackAlpha ^ μ.size * macForm (-jackAlpha)⁻¹ (-jackAlpha) (eProd μ) f := by
  haveI : CharZero (RatFunc ℚ) := algebraRat.charZero _
  rw [← macForm_gProd_eq_monCoeff (fun r hr => neg_alpha_inv_pow_ne_one hr)
    (fun r hr => neg_alpha_pow_ne_one hr) μ f,
    gProd_inv_eq_gen neg_alpha_ne_zero one_sub_neg_alpha_inv_pow_ne_zero μ, neg_neg,
    macForm_smul_left]

/-- `(−α)^{k−1} (1 − u^{−k})/(1 − u^k) = 1/α` with `u = −α`, for `k ≥ 1`. -/
theorem dmap_factor (k : ℕ+) :
    (-jackAlpha) ^ ((k : ℕ) - 1) *
        ((1 - ((-jackAlpha)⁻¹) ^ (k : ℕ)) / (1 - (-jackAlpha) ^ (k : ℕ))) =
      (jackAlpha⁻¹ : RatFunc ℚ) := by
  obtain ⟨j, hj⟩ : ∃ j, (k : ℕ) = j + 1 := ⟨(k : ℕ) - 1, by have := k.pos; omega⟩
  have hd : (1 - (-jackAlpha) ^ (j + 1) : RatFunc ℚ) ≠ 0 :=
    sub_ne_zero.2 (Ne.symm (neg_alpha_pow_ne_one (Nat.succ_pos j)))
  have hu := neg_alpha_ne_zero
  rw [hj, Nat.add_sub_cancel,
    show (jackAlpha⁻¹ : RatFunc ℚ) = -(-jackAlpha)⁻¹ by rw [inv_neg, neg_neg]]
  generalize (-jackAlpha : RatFunc ℚ) = u at hd hu ⊢
  rw [mul_div_assoc', div_eq_iff hd]
  have h1 : u⁻¹ * u = 1 := inv_mul_cancel₀ hu
  have h2 : u ^ j * u⁻¹ ^ j = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu, one_pow]
  rw [pow_succ, pow_succ]
  linear_combination (-u⁻¹) * h2 + (-u ^ j) * h1

/-- `Π_k ((−α)^{k−1})^{ρ(k)} · Π_k ((1 − u^{−k})/(1 − u^k))^{ρ(k)} = α^{−ℓ(ρ)}`. -/
theorem prod_dmap_mul_prod_macWeight (ρ : PowType) :
    ((ρ.prod fun k m => ((-jackAlpha) ^ ((k : ℕ) - 1)) ^ m) *
      ρ.prod fun k m => ((1 - ((-jackAlpha)⁻¹) ^ (k : ℕ)) / (1 - (-jackAlpha) ^ (k : ℕ))) ^ m) =
      (jackAlpha⁻¹ : RatFunc ℚ) ^ ρ.length := by
  rw [← Finsupp.prod_mul]
  unfold PowType.length Finsupp.prod Finsupp.sum
  try dsimp only
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← mul_pow, dmap_factor]

/-- The `p_ρ`-coefficients of `e_μ` are fixed by `α ↦ 1/α`: they are rational numbers. -/
theorem invAlpha_coeff_eProd (μ : YoungDiagram) (ρ : PowType) :
    invAlpha (coeff ρ (eProd μ : SymFun (RatFunc ℚ))) = coeff ρ (eProd μ : SymFun (RatFunc ℚ)) := by
  have h : MvPolynomial.map invAlpha (eProd μ : SymFun (RatFunc ℚ)) = eProd μ := by
    have hf : (⇑(MvPolynomial.map invAlpha) ∘ eFun : ℕ → SymFun (RatFunc ℚ)) = eFun :=
      funext fun k => JackLimit.map_eFun invAlpha k
    unfold eProd
    rw [map_list_prod, List.map_map, hf]
  rw [← coeff_map, h]

/-- `⟨e_μ, dmap g⟩_{u^{-1}, u} = ι⟨e_μ, g⟩_α` with `u = −α`. -/
theorem macForm_eProd_dmap (μ : YoungDiagram) (g : SymFun (RatFunc ℚ)) :
    macForm (-jackAlpha)⁻¹ (-jackAlpha) (eProd μ) (dmap g) =
      invAlpha (jackForm jackAlpha (eProd μ) g) := by
  unfold macForm jackForm diagForm
  rw [map_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [coeff_dmap_prod, macWeight, jackWeight, map_mul, map_mul, map_mul, map_natCast, map_pow,
    invAlpha_X, invAlpha_coeff_eProd, ← prod_dmap_mul_prod_macWeight ρ]
  ring

/-- **The coefficient of `m_μ` in `dmap g`** is `α^{|μ|} ι⟨e_μ, g⟩_α`. -/
theorem monCoeff_dmap (μ : YoungDiagram) (g : SymFun (RatFunc ℚ)) :
    monCoeff μ.size μ (dmap g) = jackAlpha ^ μ.size * invAlpha (jackForm jackAlpha (eProd μ) g) := by
  rw [monCoeff_eq_macForm_eProd, macForm_eProd_dmap]

/-! ### `⟨e_μ, P_{λ'}⟩_α` -/

/-- `e_{σ'} − P_σ` is a combination of the `P_κ` with `κ < σ` (Macdonald I (2.3)). -/
theorem eProd_transpose_sub_mem_span {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (hP : IsJackP jackAlpha P) (σ : YoungDiagram) :
    (eProd σ.transpose - P σ : SymFun (RatFunc ℚ)) ∈
      Submodule.span (RatFunc ℚ) (P '' {κ | κ.DomLE σ ∧ κ ≠ σ}) := by
  haveI : CharZero (RatFunc ℚ) := algebraRat.charZero _
  have hP' : IsOrthoTriangular (jackForm jackAlpha) P := hP
  have hf : IsHomogeneous (eProd σ.transpose - P σ : SymFun (RatFunc ℚ)) σ.size := by
    have h1 := isHomogeneous_eProd (F := RatFunc ℚ) σ.transpose
    rw [YoungDiagram.size_transpose] at h1
    exact (weightedHomogeneousSubmodule (RatFunc ℚ) (fun k : ℕ+ => (k : ℕ)) σ.size).sub_mem h1
      (hP'.homogeneous σ)
  refine mem_span_of_monCoeff hP' σ σ.domMeasure _ hf fun κ hκ hne => ?_
  rw [monCoeff_sub] at hne
  have hdom : κ.DomLE σ := by
    by_contra hd
    apply hne
    have h1 : monCoeff σ.size κ (eProd σ.transpose : SymFun (RatFunc ℚ)) = 0 :=
      macdonald1995_i_eq_2_3_e_transpose_coeff_eq_zero σ κ hκ hd
    have h2 : monCoeff σ.size κ (P σ) = 0 := by
      by_contra h2
      exact hd (hP'.triangular σ κ hκ h2)
    rw [h1, h2, sub_zero]
  have hκσ : κ ≠ σ := by
    intro he
    apply hne
    rw [he]
    have h1 : monCoeff σ.size σ (eProd σ.transpose : SymFun (RatFunc ℚ)) = 1 :=
      macdonald1995_i_eq_2_3_e_transpose_coeff_self σ (YoungDiagram.length_le_size σ)
    rw [h1, hP'.monic σ, sub_self]
  exact ⟨hdom, hκσ, YoungDiagram.domMeasure_lt hdom hκσ⟩

/-- `⟨e_{σ'}, P_ν⟩_α = ⟨P_σ, P_ν⟩_α` unless `ν < σ`. -/
theorem jackForm_eProd_P {P : YoungDiagram → SymFun (RatFunc ℚ)} (hP : IsJackP jackAlpha P)
    (σ ν : YoungDiagram) (hν : ¬ (ν.DomLE σ ∧ ν ≠ σ)) :
    jackForm jackAlpha (eProd σ.transpose) (P ν) = jackForm jackAlpha (P σ) (P ν) := by
  have hP' : IsOrthoTriangular (jackForm jackAlpha) P := hP
  have h0 : diagForm (jackWeight jackAlpha) (P ν) (eProd σ.transpose - P σ) = 0 := by
    refine diagForm_eq_zero_of_mem_span _ ?_ (eProd_transpose_sub_mem_span hP σ)
    rintro _ ⟨κ, hκ, rfl⟩
    have hne : ν ≠ κ := by
      rintro rfl
      exact hν hκ
    exact hP'.orthogonal ν κ hne
  rw [diagForm_comm, diagForm_sub_left] at h0
  exact sub_eq_zero.1 h0

/-- `⟨e_μ, P_{λ'}⟩_α = 0` unless `μ ≤ λ` in dominance order. -/
theorem jackForm_eProd_P_eq_zero {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (hP : IsJackP jackAlpha P) {μ lam : YoungDiagram} (h : ¬ μ.DomLE lam) :
    jackForm jackAlpha (eProd μ) (P lam.transpose) = 0 := by
  have hP' : IsOrthoTriangular (jackForm jackAlpha) P := hP
  have hν : ¬ (lam.transpose.DomLE μ.transpose ∧ lam.transpose ≠ μ.transpose) := by
    rintro ⟨hd, -⟩
    apply h
    have h2 := MacNorm.macdonald1995_i_eq_1_11_dominance_reversed_by_transpose hd
    rwa [transpose_transpose, transpose_transpose] at h2
  have hne : μ.transpose ≠ lam.transpose := by
    intro he
    apply h
    have h2 : μ = lam := by rw [← transpose_transpose μ, he, transpose_transpose]
    rw [h2]
    exact YoungDiagram.DomLE.refl lam
  have e := jackForm_eProd_P hP μ.transpose lam.transpose hν
  rw [transpose_transpose] at e
  rw [e]
  exact hP'.orthogonal _ _ hne

/-- For a Jack family `P` and every partition `λ`, `⟨e_λ, P_{λ'}⟩_α = ⟨P_{λ'}, P_{λ'}⟩_α`, with
`λ'` the conjugate of `λ`. -/
theorem jackForm_eProd_P_self {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (hP : IsJackP jackAlpha P) (lam : YoungDiagram) :
    jackForm jackAlpha (eProd lam) (P lam.transpose) =
      jackForm jackAlpha (P lam.transpose) (P lam.transpose) := by
  have e := jackForm_eProd_P hP lam.transpose lam.transpose (fun h => h.2 rfl)
  rwa [transpose_transpose] at e

/-! ### Hooks -/

/-- The arm of the cell `(j, i)` in the conjugate `κ'` is the leg of the cell `(i, j)` in `κ`. -/
theorem arm_transpose_swap (κ : YoungDiagram) (s : ℕ × ℕ) :
    κ.transpose.arm s.swap = κ.leg s := by
  simp [arm, leg, rowLen_transpose]

/-- The leg of the cell `(j, i)` in the conjugate `κ'` is the arm of the cell `(i, j)` in `κ`. -/
theorem leg_transpose_swap (κ : YoungDiagram) (s : ℕ × ℕ) :
    κ.transpose.leg s.swap = κ.arm s := by
  simp [arm, leg, colLen_transpose]

/-- `α ι(h^*_{κ'}(s')) = h_*^κ(s)`, with `s'` the transposed cell. -/
theorem alpha_mul_invAlpha_jackUpper (κ : YoungDiagram) (s : ℕ × ℕ) :
    jackAlpha * invAlpha (jackUpper jackAlpha κ.transpose s.swap) = jackLower jackAlpha κ s := by
  rw [jackUpper, jackLower, arm_transpose_swap, leg_transpose_swap]
  simp only [map_add, map_mul, map_natCast, map_one, invAlpha_X]
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  field_simp
  ring

/-- `α^{|λ|} ι(c'_{λ'}(α)) = c_λ(α)`: the product of the upper hooks of the conjugate `λ'`, with
`α` replaced by `1/α` and multiplied by `α^{|λ|}`, is the product of the lower hooks of `λ`. -/
theorem pow_mul_invAlpha_jackCU_transpose (lam : YoungDiagram) :
    jackAlpha ^ lam.size * invAlpha (jackCU jackAlpha lam.transpose) = jackC jackAlpha lam := by
  rw [jackCU, jackC, map_prod, MacCongruence.prod_cells_transpose,
    show jackAlpha ^ lam.size = ∏ _s ∈ lam.cells, jackAlpha from (Finset.prod_const _).symm,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ => alpha_mul_invAlpha_jackUpper lam s

/-! ### The family `λ ↦ c_λ^{-1} dmap(J_{λ'})` -/

/-- `λ ↦ c_λ(α)^{-1} dmap(J_{λ'})`. -/
def dualFamily (P : YoungDiagram → SymFun (RatFunc ℚ)) (lam : YoungDiagram) :
    SymFun (RatFunc ℚ) :=
  (jackC jackAlpha lam)⁻¹ • dmap (jackJ jackAlpha P lam.transpose)

theorem dualFamily_eq (P : YoungDiagram → SymFun (RatFunc ℚ)) (lam : YoungDiagram) :
    dualFamily P lam =
      ((jackC jackAlpha lam)⁻¹ * invAlpha (jackC jackAlpha lam.transpose)) •
        dmap (P lam.transpose) := by
  rw [dualFamily, jackJ, dmap_smul, smul_smul]

theorem monCoeff_dualFamily (P : YoungDiagram → SymFun (RatFunc ℚ)) (lam μ : YoungDiagram) :
    monCoeff μ.size μ (dualFamily P lam) =
      (jackC jackAlpha lam)⁻¹ * invAlpha (jackC jackAlpha lam.transpose) *
        (jackAlpha ^ μ.size * invAlpha (jackForm jackAlpha (eProd μ) (P lam.transpose))) := by
  rw [dualFamily_eq, monCoeff_smul, monCoeff_dmap]

/-- **`λ ↦ c_λ^{-1} dmap(J_{λ'})` is a Jack family.** -/
theorem isJackP_dualFamily {P : YoungDiagram → SymFun (RatFunc ℚ)} (hP : IsJackP jackAlpha P) :
    IsJackP jackAlpha (dualFamily P) := by
  have hP' : IsOrthoTriangular (jackForm jackAlpha) P := hP
  have hhom : ∀ lam, IsHomogeneous (dualFamily P lam) lam.size := by
    intro lam
    rw [dualFamily_eq]
    have h := isHomogeneous_dmap (hP'.homogeneous lam.transpose)
    rw [YoungDiagram.size_transpose] at h
    exact (weightedHomogeneousSubmodule (RatFunc ℚ) (fun k : ℕ+ => (k : ℕ)) lam.size).smul_mem _ h
  unfold IsJackP
  refine ⟨hhom, fun lam => ?_, fun lam μ hμ hne => ?_, fun lam μ hne => ?_⟩
  · -- monic
    rw [monCoeff_dualFamily, jackForm_eProd_P_self hP, jackForm_P_self hP, map_div₀]
    have hc := jackC_alpha_ne_zero lam
    have hc' : invAlpha (jackC jackAlpha lam.transpose) ≠ 0 :=
      (map_ne_zero _).2 (jackC_alpha_ne_zero _)
    have key := pow_mul_invAlpha_jackCU_transpose lam
    rw [show jackAlpha ^ lam.size * (invAlpha (jackCU jackAlpha lam.transpose) /
        invAlpha (jackC jackAlpha lam.transpose)) =
        (jackAlpha ^ lam.size * invAlpha (jackCU jackAlpha lam.transpose)) /
          invAlpha (jackC jackAlpha lam.transpose) by ring, key]
    field_simp
  · -- triangular
    have hs : μ.size = lam.size := size_eq_of_monCoeff_ne_zero (hhom lam) hμ hne
    rw [← hs, monCoeff_dualFamily] at hne
    by_contra hd
    apply hne
    rw [jackForm_eProd_P_eq_zero hP hd, map_zero, mul_zero, mul_zero]
  · -- orthogonal
    have hne' : lam.transpose ≠ μ.transpose := fun h =>
      hne (by rw [← transpose_transpose lam, h, transpose_transpose])
    have hsupp : ∀ ρ ∈ (P lam.transpose).support, PowType.size ρ = lam.size := by
      intro ρ hρ
      have h := size_of_coeff_ne_zero (hP'.homogeneous lam.transpose) (mem_support_iff.1 hρ)
      rwa [YoungDiagram.size_transpose] at h
    have h0 : jackForm jackAlpha (dmap (P lam.transpose)) (dmap (P μ.transpose)) = 0 := by
      rw [jackForm_dmap hsupp, hP'.orthogonal _ _ hne', map_zero, mul_zero]
    rw [dualFamily_eq, dualFamily_eq]
    unfold jackForm at h0 ⊢
    rw [diagForm_smul_right, diagForm_comm, diagForm_smul_right, diagForm_comm, h0, mul_zero,
      mul_zero]

/-- **Stanley's duality as an identity of symmetric functions**: `dmap(J_{λ'}) = J_λ`. This is
Stanley (1989), Corollary 3.5 (p. 86) for `λ'`: `J_λ = Σ_ρ (−α)^{|λ|−ℓ(ρ)} ι(c_{λ'ρ}) p_ρ`. -/
theorem dmap_jackJ_transpose {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (hP : IsJackP jackAlpha P) (lam : YoungDiagram) :
    dmap (jackJ jackAlpha P lam.transpose) = jackJ jackAlpha P lam := by
  have h := congrFun (JackLimit.jackP_unique hP (isJackP_dualFamily hP)) lam
  have hc := jackC_alpha_ne_zero lam
  conv_rhs => rw [jackJ, h]
  rw [dualFamily, smul_smul, mul_inv_cancel₀ hc, one_smul]

end DualityProof

/-- Proof of `stanley1989_cor_3_5_jack_duality` (`JackStanleyCited.lean`), Stanley (1989),
Corollary 3.5 (Macdonald VI (10.24)). From `DualityProof.dmap_jackJ_transpose`, and for
`|ρ| ≠ |λ|` both sides are `0`. -/
theorem stanley1989_cor_3_5_jack_duality_of_limit : stanley1989_cor_3_5_jack_duality := by
  intro P hP lam ρ
  have h := DualityProof.dmap_jackJ_transpose hP lam.transpose
  rw [transpose_transpose] at h
  rw [← h, DualityProof.coeff_dmap]
  by_cases h0 : coeff ρ (jackJ jackAlpha P lam) = 0
  · rw [h0, map_zero, mul_zero, mul_zero]
  · have hhom : IsHomogeneous (jackJ jackAlpha P lam) lam.size := by
      have hP' : IsOrthoTriangular (jackForm jackAlpha) P := hP
      unfold jackJ
      exact (weightedHomogeneousSubmodule (RatFunc ℚ) (fun k : ℕ+ => (k : ℕ)) lam.size).smul_mem _
        (hP'.homogeneous lam)
    rw [DualityProof.size_of_coeff_ne_zero hhom h0]

/-- Proof of `stanley1989_cor_3_5_jack_duality` (`JackStanleyCited.lean`), the same as
`stanley1989_cor_3_5_jack_duality_of_limit`: the family `λ ↦ c_λ⁻¹ dmap(J_{λ'})` is a Jack family,
so it equals the Jack family by uniqueness.

Source: Stanley, Adv. Math. 77 (1989), Corollary 3.5 (p. 86), "an alternative statement of
Theorem 3.3" (p. 85; due to Macdonald). Let `J_λ = Σ_μ c_{λμ}(α) p_μ` (Stanley (14)); then
`J_{λ'} = Σ_μ (−α)^{|λ|−ℓ(μ)} c_{λμ}(1/α) p_μ`. Equivalently Macdonald VI (10.24),
`ω_α J_λ^{(α)} = α^{|λ|} J_{λ'}^{(1/α)}`. In `stanley1989_cor_3_5_jack_duality`, `c_{λμ}(1/α)` is
`invAlpha (c_{λμ}(α))`, and for `|ρ| ≠ |λ|` both coefficients are `0`. -/
theorem stanley1989_cor_3_5_jack_duality_holds : stanley1989_cor_3_5_jack_duality := stanley1989_cor_3_5_jack_duality_of_limit

end SymFun

end
