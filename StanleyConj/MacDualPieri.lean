import StanleyConj.MacNormFormula

/-!
# The duality `ϖ` on `e_r` and on `P_τ`

Proves the identities for the duality `ϖ` on `e_r` and on `P_τ` that give the horizontal Pieri
formula from the vertical one (`MacHPieri.lean`). Macdonald obtains the horizontal formula from the
vertical one by duality in the proof of VI (6.24), pp. 340–341. Here `σ = dualAut` is the ring
automorphism of `ℚ(q,t)` with `σ(q) = t⁻¹`, `σ(t) = q⁻¹`, and `ϖ = varpi` is the `σ`-semilinear
ring automorphism of symmetric functions with
`ϖ(a p_ρ) = σ(a) γ_ρ p_ρ`, `γ_ρ = Π_i γ_{ρ_i}` and `γ_k = (1 - t^{-k}) / (1 - q^k)`, both
defined in `MacSkewDuality.lean`. `g_n(q,t)` is the function `gFun` of Macdonald VI (2.8), and
`ψ'_{λ/μ}` is the coefficient of the vertical Pieri formula, Macdonald VI (6.13).
* `MacDual.varpi_eFun`: `ϖ(e_n) = (-t)^{-n} g_n(q,t)`;
* `MacDual.varpi_macP`: `ϖ(P_τ) = (-t)^{-|τ|} b_{τ'} P_{τ'}`, with
  `b_λ = c_λ / c'_λ` (`MacDual.bNorm`), from `varpi_macJ` and `MacNorm.dualAut_macC`;
* `MacDual.mul_gFun_of_vertical`: for a family `P` with the vertical Pieri formula,
  `P_μ g_r = Σ_κ σ(ψ'_{κ'/μ'}) (b_κ / b_μ) P_κ`, the sum over the `κ` with `κ'/μ'` a vertical
  `r`-strip.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), Chapter
VI: (2.8), p. 311, (6.13), p. 336, (6.24), pp. 340–341. The lemmas are proved here from the
definitions of `MacSkewDuality.lean`.
-/

open MvPolynomial SymFun YoungDiagram

noncomputable section

namespace MacDual

open MacCongruence

/-- `γ_k = -t^{-k} (1 - t^k) / (1 - q^k)`. -/
theorem gammaK_eq (k : ℕ+) :
    gammaK k = -(macT ^ (k : ℕ))⁻¹ * gCoef macQ macT (k : ℕ) := by
  have ht : (macT : QQt) ^ (k : ℕ) ≠ 0 := pow_ne_zero _ macT_ne_zero
  have hq := one_sub_macQ_pow_ne_zero' k
  rw [gammaK, gCoef, inv_pow]
  field_simp
  ring

/-- `ϖ(p_{r+1}) = γ_{r+1} p_{r+1}` with `γ_{r+1} = -t^{-(r+1)} (1 - t^{r+1}) / (1 - q^{r+1})`. -/
theorem varpi_pNat (r : ℕ) :
    varpi (pNat (r + 1) : SymFun QQt) =
      C (-(macT ^ (r + 1))⁻¹ * gCoef macQ macT (r + 1)) * pNat (r + 1) := by
  have hp : (pNat (r + 1) : SymFun QQt) = X (Nat.succPNat r) := by
    simp [pNat, Nat.succPNat, p]
  rw [hp, varpi_X, gammaK_eq]
  rfl

/-- `ϖ(e_n) = (-t)^{-n} g_n(q,t)`, with `g_n` of Macdonald VI (2.8). -/
theorem varpi_eFun (n : ℕ) :
    varpi (eFun n : SymFun QQt) = C (((-macT) ^ n)⁻¹) * gFun macQ macT n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [eFun_zero, gFun_zero, map_one, pow_zero, inv_one, C_1, one_mul]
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
    have hG : gFun macQ macT (n + 1) = C (((n + 1 : ℕ) : QQt)⁻¹) *
        ∑ r ∈ Finset.range (n + 1), C (gCoef macQ macT (r + 1)) *
          (pNat (r + 1) * gFun macQ macT (n - r)) := by
      rw [gFun_succ, smul_eq_C_mul,
        Fin.sum_univ_eq_sum_range (fun r => gCoef macQ macT (r + 1) •
          (p (Nat.succPNat r) * gFun macQ macT (n - r)))]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      have hp : (p (Nat.succPNat r) : SymFun QQt) = pNat (r + 1) := by
        simp [pNat, Nat.succPNat]
      rw [smul_eq_C_mul, hp]
    rw [eFun_eq (Nat.succ_ne_zero n), hR, hG, varpi_smul, smul_eq_C_mul, map_inv₀, map_natCast,
      map_mul, map_pow, map_neg, map_one, map_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrn : r < n + 1 := Finset.mem_range.1 hr
    rw [map_mul, map_mul, map_pow, map_neg, map_one, ih (n - r) (by omega), varpi_pNat]
    have hm1 : (-1 : SymFun QQt) = C (-1 : QQt) := by rw [C_neg, C_1]
    rw [hm1, ← C_pow, ← C_pow]
    have hcoef : ((n + 1 : ℕ) : QQt)⁻¹ * ((-1) ^ (n + 1 + 1) * ((-1) ^ (n - r) *
        ((-macT) ^ (n - r))⁻¹ * (-(macT ^ (r + 1))⁻¹ * gCoef macQ macT (r + 1)))) =
        ((-macT) ^ (n + 1))⁻¹ * (((n + 1 : ℕ) : QQt)⁻¹ * gCoef macQ macT (r + 1)) := by
      have ht := macT_ne_zero
      have e1 : (-macT : QQt) ^ (n + 1) = (-macT) ^ (n - r) * (-macT) ^ (r + 1) := by
        rw [← pow_add]; congr 1; omega
      have e2 : (-1 : QQt) ^ (n + 1 + 1) = (-1) ^ (n - r) * (-1) ^ (r + 1) * (-1) := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      have h2 : ((-1 : QQt) ^ (n - r)) ^ 2 = 1 := by rw [← pow_mul, pow_mul']; simp
      have h3 : ((-1 : QQt) ^ (n - r))⁻¹ = (-1) ^ (n - r) :=
        inv_eq_of_mul_eq_one_right (by rw [← sq]; exact h2)
      have h4 : ((-1 : QQt) ^ (r + 1))⁻¹ = (-1) ^ (r + 1) := by
        have h5 : ((-1 : QQt) ^ (r + 1)) ^ 2 = 1 := by rw [← pow_mul, pow_mul']; simp
        exact inv_eq_of_mul_eq_one_right (by rw [← sq]; exact h5)
      rw [e1, e2, neg_pow macT (n - r), neg_pow macT (r + 1)]
      simp only [mul_inv, h3, h4]
      generalize ((n + 1 : ℕ) : QQt)⁻¹ = N
      generalize (-1 : QQt) ^ (n - r) = A at h2 ⊢
      generalize (-1 : QQt) ^ (r + 1) = B
      generalize (macT ^ (n - r) : QQt)⁻¹ = u
      generalize (macT ^ (r + 1) : QQt)⁻¹ = v
      generalize gCoef macQ macT (r + 1) = g
      linear_combination (N * B * u * v * g * A) * h2
    calc C ((↑(n + 1) : QQt)⁻¹) * (C ((-1) ^ (n + 1 + 1)) *
          (C ((-1) ^ (n - r)) * (C ((-macT) ^ (n - r))⁻¹ * gFun macQ macT (n - r)) *
            (C (-(macT ^ (r + 1))⁻¹ * gCoef macQ macT (r + 1)) * pNat (r + 1))))
        = C ((↑(n + 1) : QQt)⁻¹ * ((-1) ^ (n + 1 + 1) * ((-1) ^ (n - r) *
          ((-macT) ^ (n - r))⁻¹ * (-(macT ^ (r + 1))⁻¹ * gCoef macQ macT (r + 1))))) *
            (pNat (r + 1) * gFun macQ macT (n - r)) := by
          simp only [C_mul]; ring
      _ = _ := by rw [hcoef]; simp only [C_mul]; ring

/-- `b_λ(q,t) = c_λ / c'_λ` (Macdonald VI (6.19)). -/
def bNorm (lam : YoungDiagram) : QQt :=
  macC macQ macT lam / ∏ c ∈ lam.cells, macUpper macQ macT lam c

/-- The product `c'_λ` of the upper hooks `1 - q^{a+1} t^l` of `λ` is nonzero in `ℚ(q,t)`. -/
theorem prod_macUpper_ne_zero (lam : YoungDiagram) :
    ∏ c ∈ lam.cells, macUpper macQ macT lam c ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ =>
    one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inl (Nat.succ_ne_zero _))

/-- `b_λ(q,t) = c_λ / c'_λ` is nonzero. -/
theorem bNorm_ne_zero (lam : YoungDiagram) : bNorm lam ≠ 0 :=
  div_ne_zero (macC_ne_zero lam) (prod_macUpper_ne_zero lam)

/-- For a Macdonald family `P`, `ϖ(P_τ) = (-t)^{-|τ|} b_{τ'} P_{τ'}`, with `τ'` the conjugate of
`τ` and `b_λ = c_λ / c'_λ` (`bNorm`). -/
theorem varpi_macP {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (τ : YoungDiagram) :
    varpi (P τ) = (((-macT) ^ τ.size)⁻¹ * bNorm τ.transpose) • P τ.transpose := by
  have hJ := varpi_macJ hP τ
  unfold macJ at hJ
  rw [varpi_smul] at hJ
  have hc : dualAut (macC macQ macT τ) ≠ 0 := (map_ne_zero _).2 (macC_ne_zero τ)
  have h2 : varpi (P τ) = (dualAut (macC macQ macT τ))⁻¹ •
      (dualFactor τ • (macC macQ macT τ.transpose • P τ.transpose)) := by
    rw [← hJ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [h2, smul_smul, smul_smul, MacNorm.dualAut_macC, bNorm]
  congr 1
  have he := dualFactor_ne_zero τ
  have ht : (-macT : QQt) ^ τ.size ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 macT_ne_zero)
  have hU := prod_macUpper_ne_zero τ.transpose
  field_simp

/-- The image under `ϖ` of the vertical Pieri formula at `(μ', r)`. For a Macdonald family `P`,
if `P_{μ'} e_r = Σ_{λ ∈ s} a_λ P_λ` with `|λ| = |μ| + r` for every `λ ∈ s`, then
`P_μ g_r = Σ_{λ ∈ s} σ(a_λ) (b_{λ'} / b_μ) P_{λ'}`. -/
theorem mul_gFun_of_vertical {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {μ : YoungDiagram} {r : ℕ} {s : Finset YoungDiagram} {a : YoungDiagram → QQt}
    (hs : ∀ lam ∈ s, lam.size = μ.size + r)
    (h : P μ.transpose * eFun r = ∑ lam ∈ s, a lam • P lam) :
    P μ * gFun macQ macT r =
      ∑ lam ∈ s, (dualAut (a lam) * (bNorm lam.transpose / bNorm μ)) • P lam.transpose := by
  have h1 := congrArg varpi h
  rw [map_mul, varpi_macP hP, varpi_eFun, YoungDiagram.transpose_transpose, map_sum] at h1
  have ht : ∀ k : ℕ, (-macT : QQt) ^ k ≠ 0 := fun k => pow_ne_zero _ (neg_ne_zero.2 macT_ne_zero)
  have hb := bNorm_ne_zero μ
  have hμs : μ.transpose.size = μ.size := size_transpose' μ
  rw [hμs] at h1
  set k : QQt := ((-macT) ^ μ.size)⁻¹ * bNorm μ * ((-macT) ^ r)⁻¹ with hk
  have hk0 : k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero (ht _)) hb) (inv_ne_zero (ht _))
  have h3 : C k * (P μ * gFun macQ macT r) = ∑ x ∈ s, varpi (a x • P x) := by
    rw [← h1, smul_eq_C_mul, hk, C_mul, C_mul]
    ring
  have h4 : P μ * gFun macQ macT r = C k⁻¹ * ∑ x ∈ s, varpi (a x • P x) := by
    rw [← h3, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hk0, C_1, one_mul]
  rw [h4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun lam hlam => ?_
  rw [varpi_smul, varpi_macP hP, smul_smul, ← smul_eq_C_mul, smul_smul, hs lam hlam, hk, pow_add]
  congr 1
  have h5 := ht μ.size
  have h6 := ht r
  field_simp

end MacDual

end
