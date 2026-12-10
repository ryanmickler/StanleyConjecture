import StanleyConj.Hook21Pieri
import StanleyConj.Hook21MacBox
import StanleyConj.MacNormFormula
import StanleyConj.WeightZero

/-!
# The double Pieri rule for `ν = (2, 1^k)` (Macdonald case)

Proves the double Pieri rule for the Macdonald polynomials: `P_{(2,1^k)} = e_1 e_{k+1} - c_k e_{k+2}`
for an explicit scalar `c_k`, and the expression of `⟨J_μ J_{(2,1^k)}, J_λ⟩_{q,t}` through the
coefficients `ψ'` of Macdonald's vertical Pieri rule. The Jack case is `Hook21Pieri.lean`, which this
file follows.

**Sources.**
* `wall_factorization_2.tex` (version of 7 December 2026), Proposition 2.5 (`prop:doublepieri`),
  which is ours and unpublished.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), Chapter VI: the
  vertical Pieri rule (6.24)(iv) on pp. 340–341
  (`macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds`, `MacVPieri.lean`), the formula (6.19) for
  `b_λ` on p. 339 (`MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds`), and `c_λ`, `c'_λ`
  of (8.1), (8.1′) on p. 352.

* `Hook21Mac.orthoP_rect_one`: `P_{(1^r)} = e_r` for every family with `IsOrthoTriangular`, in
  particular for the Macdonald family.
* `Hook21Mac.macForm_mul_eFun`: `⟨P_μ e_r, P_λ⟩_{q,t} = ψ'_{λ/μ} ⟨P_λ, P_λ⟩_{q,t}` if `λ/μ` is a
  vertical `r`-strip, and `0` otherwise.
* `Hook21Mac.cKM k = ψ'_{(1^{k+2})/(1^{k+1})}`, equal to
  `(1 - q)(1 - t^{k+2}) / ((1 - t)(1 - q t^{k+1}))` (`cKM_eq`).
* `Hook21Mac.macP_hook21`: `P_{(2,1^k)} = e_1 e_{k+1} - c_k e_{k+2}`.
* `Hook21Mac.gPM k μ λ = Σ_ρ ψ'_{ρ/μ} ψ'_{λ/ρ} - c_k [λ/μ a vertical (k+2)-strip] ψ'_{λ/μ}`, the
  sum over the `ρ` with `ρ/μ` a vertical `(k+1)`-strip and `λ/ρ` one box: `g^P_T` of the
  proposition.
* `Hook21Mac.macPair_hook21`: `g_T = ⟨J_μ J_{(2,1^k)}, J_λ⟩_{q,t} = c_μ c_{(2,1^k)} c'_λ g^P_T` for
  every `μ` and `λ`, with `c'_λ` the product of the upper hooks of `λ` (`macCU`).
-/

open YoungDiagram SymFun

noncomputable section

namespace UnionCorr

namespace Hook21Mac

section Ortho

variable {F : Type*} [Field F]

/-- **`P_{(1^r)} = e_r`** for every family with `IsOrthoTriangular`: `(1^r)` is the least
partition of `r` in dominance order, so `P_{(1^r)} = m_{(1^r)} = e_r`. The proof is the proof of
`SymFun.macdonald1995_vi_sec_10_jack_p_one_column_eq_e`, which uses only the triangularity. -/
theorem orthoP_rect_one {form : SymFun F → SymFun F → F} {P : YoungDiagram → SymFun F}
    (hP : IsOrthoTriangular form P) (r : ℕ) : P (rect 1 r) = eFun r := by
  have : CharZero F := IsOrthoTriangular.charZero hP
  classical
  have hsize : (rect 1 r).size = r := by rw [PairForm.size_rect, one_mul]
  have hlen : (rect 1 r).length ≤ r := by
    have := YoungDiagram.length_le_size (rect 1 r)
    rwa [hsize] at this
  have hhomP := hP.homogeneous (rect 1 r)
  rw [hsize] at hhomP
  have hsub : IsHomogeneous (P (rect 1 r) - eFun r) r :=
    (MvPolynomial.weightedHomogeneousSubmodule F (fun k : ℕ+ => (k : ℕ)) r).sub_mem hhomP
      (isHomogeneous_eFun r)
  refine sub_eq_zero.1 (eq_zero_of_monCoeff hsub fun μ hμ => ?_)
  have hall : expVec (rect 1 r) r = ∑ i : Fin r, Finsupp.single i 1 := by
    ext i
    simp [expVec, rowLen_rect, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have he : monCoeff r μ (eFun r : SymFun F) = if μ = rect 1 r then 1 else 0 := by
    rw [monCoeff, toPoly_eFun, esymm_card_eq_monomial, MvPolynomial.coeff_monomial, ← hall]
    by_cases h : μ = rect 1 r
    · rw [if_pos (by rw [h]), if_pos h]
    · rw [if_neg (fun h' => h (expVec_injOn hμ hlen h'.symm)), if_neg h]
  have hPc : monCoeff r μ (P (rect 1 r)) = if μ = rect 1 r then 1 else 0 := by
    by_cases h : μ = rect 1 r
    · rw [if_pos h, h]
      have := hP.monic (rect 1 r)
      rwa [hsize] at this
    · rw [if_neg h]
      by_contra hne
      have hdom := hP.triangular (rect 1 r) μ (by rw [hsize]; exact hμ)
        (by rw [hsize]; exact hne)
      have h0 := hdom.2 1
      simp only [Finset.sum_range_one, rowLen_rect] at h0
      have h1 : μ.rowLen 0 ≤ 1 := by split_ifs at h0 <;> omega
      have hμeq := eq_rect_one_of_rowLen_zero_le_one h1
      have hs := congrArg YoungDiagram.size hμeq
      rw [PairForm.size_rect, one_mul, hdom.1, hsize] at hs
      exact h (hμeq.trans (by rw [← hs]))
  rw [monCoeff_sub, he, hPc, sub_self]

end Ortho

variable {P : YoungDiagram → SymFun QQt}

open Classical in
/-- For `r ≥ 1`, from Macdonald's vertical Pieri formula VI (6.24)(iv):
`⟨P_μ e_r, P_λ⟩_{q,t} = ψ'_{λ/μ} ⟨P_λ, P_λ⟩_{q,t}` if `λ/μ` is a vertical `r`-strip, and `0`
otherwise. -/
theorem macForm_mul_eFun (hP : IsMacdonaldP macQ macT P) (μ lam : YoungDiagram) (r : ℕ)
    (hr : 1 ≤ r) :
    macForm macQ macT (P μ * eFun r) (P lam) =
      if lam ∈ vStrips μ r then vPieriCoeff μ lam * macForm macQ macT (P lam) (P lam) else 0 := by
  have horth : ∀ κ, κ ≠ lam → macForm macQ macT (P κ) (P lam) = 0 :=
    fun κ hκ => hP.orthogonal κ lam hκ
  rw [macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds P hP μ r hr, MacCongruence.macForm_sum_smul_left']
  split_ifs with h
  · exact Finset.sum_eq_single_of_mem lam h fun κ _ hκ => by rw [horth κ hκ, mul_zero]
  · exact Finset.sum_eq_zero fun κ hκ => by rw [horth κ (fun h' => h (h' ▸ hκ)), mul_zero]

/-- `c_k = ψ'_{(1^{k+2})/(1^{k+1})}`, the coefficient of the correction term of the double Pieri
rule. -/
def cKM (k : ℕ) : QQt := vPieriCoeff (rect 1 (k + 1)) (rect 1 (k + 2))

theorem rect_one_le (k : ℕ) : rect 1 (k + 1) ≤ rect 1 (k + 2) := by
  intro c hc
  rw [mem_rect_one_iff] at hc ⊢
  omega

theorem rect_one_rowLen_le (k i : ℕ) :
    (rect 1 (k + 2)).rowLen i ≤ (rect 1 (k + 1)).rowLen i + 1 := by
  rw [rowLen_rect, rowLen_rect]
  split_ifs <;> omega

/-- **`c_k = (1 - q)(1 - t^{k+2}) / ((1 - t)(1 - q t^{k+1}))`** (proof of `prop:doublepieri`): the
cells of `C − R` are the cells `(i, 0)`, `i ≤ k`, of the first column, and the factors telescope. -/
theorem cKM_eq (k : ℕ) :
    cKM k = (1 - macQ) * (1 - macT ^ (k + 2)) / ((1 - macT) * (1 - macQ * macT ^ (k + 1))) := by
  have hX : colNotRow (rect 1 (k + 1)) (rect 1 (k + 2)) =
      (Finset.range (k + 1)).image fun i => (i, 0) := by
    ext ⟨i, j⟩
    simp only [colNotRow, Finset.mem_filter, YoungDiagram.mem_cells, mem_rect_one_iff,
      Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hi, rfl⟩, _, hrow⟩
      refine ⟨i, ?_, rfl, rfl⟩
      by_contra hik
      exact hrow ⟨(i, 0), ⟨hi, rfl⟩, fun h => by simp at h; omega, rfl⟩
    · rintro ⟨i', hi', rfl, rfl⟩
      refine ⟨⟨by omega, rfl⟩, ⟨(k + 1, 0), ⟨by omega, rfl⟩, fun h => by simp at h, rfl⟩, ?_⟩
      rintro ⟨c, ⟨hc1, hc2⟩, hc, hceq⟩
      apply hc
      exact ⟨by omega, hc2⟩
  let g : ℕ → QQt := fun j => MacDual.bN 0 (j + 1) / MacDual.bN 0 j
  have hterm : ∀ i ∈ Finset.range (k + 1),
      macBox (rect 1 (k + 2)) (i, 0) / macBox (rect 1 (k + 1)) (i, 0) = g (k + 1 - 1 - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hi)
    have hm1 : (i, 0) ∈ rect 1 (i + j + 2) := by
      rw [mem_rect_one_iff]; exact ⟨by omega, rfl⟩
    have hm2 : (i, 0) ∈ rect 1 (i + j + 1) := by
      rw [mem_rect_one_iff]; exact ⟨by omega, rfl⟩
    rw [MacDual.macBox_eq hm1, MacDual.macBox_eq hm2]
    simp only [YoungDiagram.arm, YoungDiagram.leg, colLen_zero_rect_one, rowLen_rect,
      if_pos (show i < i + j + 2 by omega), if_pos (show i < i + j + 1 by omega)]
    rw [show i + j + 2 - i - 1 = j + 1 by omega, show i + j + 1 - i - 1 = j by omega,
      show i + j + 1 - 1 - i = j by omega, show 1 - 0 - 1 = 0 by rfl]
  have hg : ∀ m : ℕ, ∏ j ∈ Finset.range (m + 1), g j = MacDual.bN 0 (m + 1) / MacDual.bN 0 0 := by
    intro m
    induction m with
    | zero => simp [g]
    | succ m ih =>
      rw [Finset.prod_range_succ, ih]
      simp only [g]
      rw [div_mul_div_comm, mul_comm (MacDual.bN 0 (m + 1)),
        mul_div_mul_right _ _ (MacDual.bN_ne_zero 0 (m + 1))]
  rw [cKM, macdonald1995_vi_eq_6_23_psi_prime_cell_form (rect_one_le k) (rect_one_rowLen_le k), psiBox, hX,
    Finset.prod_image (fun a _ b _ h => by simpa using h), Finset.prod_congr rfl hterm,
    Finset.prod_range_reflect g (k + 1), hg]
  have h1 : (1 - macQ * macT ^ (k + 1) : QQt) ≠ 0 := by
    have := one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 1) (j := k + 1) (Or.inl one_ne_zero)
    rwa [pow_one] at this
  have h2 : (1 - macT : QQt) ≠ 0 := by
    have := one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 0) (j := 1) (Or.inr one_ne_zero)
    rwa [pow_zero, one_mul, pow_one] at this
  have h3 : (1 - macQ : QQt) ≠ 0 := by
    have := one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 1) (j := 0) (Or.inl one_ne_zero)
    rwa [pow_zero, mul_one, pow_one] at this
  unfold MacDual.bN
  simp only [pow_zero, one_mul, zero_add, pow_one, mul_one]
  field_simp

/-- `ψ'_{(2,1^k)/(1^{k+1})} = 1`: the strip is the cell `(0, 1)`, and the only cell of `(2, 1^k)`
in column `1` is `(0, 1)` itself, whose row meets the strip. -/
theorem vPieriCoeff_rect_one_hook21 (k : ℕ) : vPieriCoeff (rect 1 (k + 1)) (hook21 k) = 1 := by
  have hle : rect 1 (k + 1) ≤ hook21 k := by
    intro c hc
    rw [mem_rect_one_iff] at hc
    rw [Hook21.hook21_mem_iff]
    omega
  have hv : ∀ i, (hook21 k).rowLen i ≤ (rect 1 (k + 1)).rowLen i + 1 := by
    intro i
    by_contra hlt
    push Not at hlt
    have hm := mem_iff_lt_rowLen.2 hlt
    rw [Hook21.hook21_mem_iff, rowLen_rect] at hm
    split_ifs at hm <;> simp only at hm <;> omega
  rw [macdonald1995_vi_eq_6_23_psi_prime_cell_form hle hv, psiBox]
  convert Finset.prod_empty
  refine Finset.filter_eq_empty_iff.2 fun s hs => ?_
  rintro ⟨⟨c, hc, hcμ, hc2⟩, hrow⟩
  rw [mem_cells, Hook21.hook21_mem_iff] at hc hs
  rw [mem_cells, mem_rect_one_iff] at hcμ
  apply hrow
  refine ⟨s, (mem_cells s).2 ((Hook21.hook21_mem_iff k s).2 hs), ?_, rfl⟩
  rw [mem_cells, mem_rect_one_iff]
  omega

/-- **`P_{(2,1^k)} = e_1 e_{k+1} - c_k e_{k+2}`** (proof of `prop:doublepieri`): the vertical Pieri
rule at `σ = (1^{k+1})`, `r = 1`, with `P_{(1^r)} = e_r`. -/
theorem macP_hook21 (hP : IsMacdonaldP macQ macT P) (k : ℕ) :
    P (hook21 k) = eFun 1 * eFun (k + 1) - cKM k • eFun (k + 2) := by
  classical
  have hv := macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds P hP (rect 1 (k + 1)) 1 le_rfl
  rw [orthoP_rect_one hP, Hook21.vStrips_rect_one_one, Finset.sum_pair (Hook21.hook21_ne_rect_one k),
    vPieriCoeff_rect_one_hook21, one_smul, orthoP_rect_one hP] at hv
  rw [mul_comm, hv, cKM, add_sub_cancel_right]

/-- `c'_λ = Π_{c ∈ λ} (1 - q^{a(c)+1} t^{l(c)})`, the product of the upper hooks (Macdonald
VI (8.1′)). -/
def macCU (lam : YoungDiagram) : QQt := ∏ c ∈ lam.cells, macUpper macQ macT lam c

open Classical in
/-- `g^P_T` of `prop:doublepieri` for `T = (μ, (2,1^k); λ)`: the coefficient of `P_λ` in
`P_μ P_{(2,1^k)}`. -/
def gPM (k : ℕ) (μ lam : YoungDiagram) : QQt :=
  (∑ ρ ∈ vStrips μ (k + 1),
      if lam ∈ vStrips ρ 1 then vPieriCoeff μ ρ * vPieriCoeff ρ lam else 0) -
    if lam ∈ vStrips μ (k + 2) then cKM k * vPieriCoeff μ lam else 0

/-- **The double Pieri rule** (`prop:doublepieri`, Macdonald case): for every `μ` and `λ`,
`⟨J_μ J_{(2,1^k)}, J_λ⟩_{q,t} = c_μ c_{(2,1^k)} c'_λ g^P_T`. -/
theorem macPair_hook21 (hP : IsMacdonaldP macQ macT P) (μ lam : YoungDiagram) (k : ℕ) :
    macPair macQ macT P μ (hook21 k) lam =
      macC macQ macT μ * macC macQ macT (hook21 k) * macCU lam * gPM k μ lam := by
  have hN := MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds P hP lam
  have hc := MacCongruence.macC_ne_zero lam
  have hX : P μ * (eFun 1 * eFun (k + 1) - cKM k • eFun (k + 2)) =
      ∑ ρ ∈ vStrips μ (k + 1), vPieriCoeff μ ρ • (P ρ * eFun 1) -
        cKM k • (P μ * eFun (k + 2)) := by
    rw [mul_sub, mul_smul_comm, mul_comm (eFun 1), ← mul_assoc,
      macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds P hP μ (k + 1) (by omega), Finset.sum_mul]
    simp_rw [smul_mul_assoc]
  rw [macPair, macJ, macJ, macJ, smul_mul_smul_comm, macForm_smul_left, macForm_smul_right,
    macP_hook21 hP k, hX, macForm, diagForm_sub_left, ← macForm, ← macForm,
    MacCongruence.macForm_sum_smul_left', macForm_smul_left,
    macForm_mul_eFun hP μ lam (k + 2) (by omega), gPM]
  simp only [macForm_mul_eFun hP _ lam 1 le_rfl]
  rw [hN, mul_assoc (macC macQ macT μ * macC macQ macT (hook21 k)) (macCU lam)]
  congr 1
  rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun ρ _ => ?_
    split_ifs
    · unfold macCU
      field_simp
    · simp
  · split_ifs
    · unfold macCU
      field_simp
    · simp

end Hook21Mac

end UnionCorr

end
