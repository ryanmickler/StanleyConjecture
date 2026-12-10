import StanleyConj.JackLimitMain
import StanleyConj.UnionGerm

/-!
# The double Pieri rule for `ν = (2, 1^k)` (Jack case)

For `T = (μ, (2,1^k); λ)` this file writes `g_T = ⟨J_μ J_{(2,1^k)}, J_λ⟩_α` as a product of hook
products and a sum of products of two Jack vertical Pieri coefficients `ψ'_{λ/μ}(α)`
(`jackVPieriCoeff` of `JackPieri.lean`). It is the Jack case of wall_factorization_2.tex,
Proposition 2.5 (`prop:doublepieri`), which is stated for Macdonald functions. The proof replaces
Macdonald's Pieri rule by the Jack vertical Pieri rule
`knop_sahi1996_thm_6_3_jack_vertical_pieri_holds` (`JackLimitMain.lean`). The formula is used in
`Hook21Zero.lean`, `Hook21TwoCol.lean`, `Hook21Domino.lean` and `Hook21MacPieri.lean`.

**Sources.**
* wall_factorization_2.tex, Proposition 2.5 (ours, unpublished, stated for Macdonald functions).
* F. Knop, S. Sahi, IMRN 1996, no. 10, Theorem 6.3 (the Jack vertical Pieri rule).
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI §10, p. 380
  (`P_{(1^r)} = e_r` for Jack functions).

* `Hook21.cK k = ψ'_{(1^{k+2})/(1^{k+1})}(α)`, equal to `(k + 2) α / (k + 1 + α)` (`cK_eq`).
* `Hook21.jackP_hook21`: `P_{(2,1^k)} = e_1 e_{k+1} - c_k e_{k+2}`.
* `Hook21.gP k μ λ = Σ_ρ ψ'_{ρ/μ}(α) ψ'_{λ/ρ}(α) - c_k [λ/μ a vertical (k+2)-strip] ψ'_{λ/μ}(α)`,
  the sum over the `ρ` with `ρ/μ` a vertical `(k+1)`-strip and `λ/ρ` one box: `g^P_T` of the
  proposition, the coefficient of `P_λ` in `P_μ P_{(2,1^k)}`.
* `Hook21.jackPair_hook21`: `g_T = ⟨J_μ J_{(2,1^k)}, J_λ⟩_α = c_μ c_{(2,1^k)} c'_λ g^P_T` for every
  `μ`, `λ`, with `c_λ(α)` the product of the lower hooks of `λ` (`jackC`) and `c'_λ(α)` the
  product of the upper hooks of `λ` (`jackCU`).
-/

open YoungDiagram SymFun

noncomputable section

namespace UnionCorr

namespace Hook21

/-- `c_k = ψ'_{(1^{k+2})/(1^{k+1})}(α)`, the coefficient of the correction term of the double Pieri
rule. -/
def cK (k : ℕ) : RatFunc ℚ := jackVPieriCoeff jackAlpha (rect 1 (k + 1)) (rect 1 (k + 2))

/-- `c_k = (k + 2) α / (k + 1 + α)`. -/
theorem cK_eq (k : ℕ) :
    cK k = ((k : RatFunc ℚ) + 2) * jackAlpha / ((k : RatFunc ℚ) + 1 + jackAlpha) := by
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
  let g : ℕ → RatFunc ℚ := fun j =>
    ((j : RatFunc ℚ) + 2) / ((j : RatFunc ℚ) + 1 + jackAlpha) /
      (((j : RatFunc ℚ) + 1) / ((j : RatFunc ℚ) + jackAlpha))
  have hterm : ∀ i ∈ Finset.range (k + 1),
      jackBox jackAlpha (rect 1 (k + 2)) (i, 0) / jackBox jackAlpha (rect 1 (k + 1)) (i, 0) =
        g (k + 1 - 1 - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hi)
    have hm1 : (i, 0) ∈ (rect 1 (i + j + 2)).cells := by
      rw [YoungDiagram.mem_cells, mem_rect_one_iff]; exact ⟨by omega, rfl⟩
    have hm2 : (i, 0) ∈ (rect 1 (i + j + 1)).cells := by
      rw [YoungDiagram.mem_cells, mem_rect_one_iff]; exact ⟨by omega, rfl⟩
    rw [jackBox, if_pos hm1, jackBox, if_pos hm2]
    simp only [jackLower, jackUpper, YoungDiagram.arm, YoungDiagram.leg, colLen_zero_rect_one,
      rowLen_rect, if_pos (show i < i + j + 2 by omega), if_pos (show i < i + j + 1 by omega)]
    rw [show i + j + 2 - i - 1 = j + 1 by omega, show i + j + 1 - i - 1 = j by omega,
      show i + j + 1 - 1 - i = j by omega]
    simp only [g]
    push_cast
    ring
  have hg : ∀ n : ℕ, ∏ j ∈ Finset.range (n + 1), g j =
      ((n : RatFunc ℚ) + 2) * jackAlpha / ((n : RatFunc ℚ) + 1 + jackAlpha) := by
    intro n
    induction n with
    | zero =>
      have h1 := natCast_add_natCast_mul_alpha_ne_zero 1 1 (Or.inl one_ne_zero)
      have h0 := natCast_add_natCast_mul_alpha_ne_zero 0 1 (Or.inr one_ne_zero)
      push_cast at h1 h0
      simp only [Finset.prod_range_one, g, Nat.cast_zero, zero_add]
      field_simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      have h1 : (n : RatFunc ℚ) + 1 + jackAlpha ≠ 0 := by
        have := natCast_add_natCast_mul_alpha_ne_zero (n + 1) 1 (Or.inl (Nat.succ_ne_zero _))
        push_cast at this
        rwa [one_mul] at this
      have h2 : (n : RatFunc ℚ) + 1 + 1 + jackAlpha ≠ 0 := by
        have := natCast_add_natCast_mul_alpha_ne_zero (n + 1 + 1) 1 (Or.inl (Nat.succ_ne_zero _))
        push_cast at this
        rwa [one_mul] at this
      have h3 : (n : RatFunc ℚ) + 1 + 1 ≠ 0 := by
        have := natCast_add_natCast_mul_alpha_ne_zero (n + 1 + 1) 0 (Or.inl (Nat.succ_ne_zero _))
        push_cast at this
        rwa [zero_mul, add_zero] at this
      simp only [g]
      push_cast
      field_simp
      ring
  rw [cK, jackVPieriCoeff, hX, Finset.prod_image (fun a _ b _ h => by simpa using h),
    Finset.prod_congr rfl hterm, Finset.prod_range_reflect g (k + 1), hg]

open Classical in
/-- `g^P_T` of wall_factorization_2.tex, Proposition 2.5, for `T = (μ, (2,1^k); λ)`: the sum of
`ψ'_{ρ/μ}(α) ψ'_{λ/ρ}(α)` over the `ρ` with `ρ/μ` a vertical `(k+1)`-strip and `λ/ρ` one box, minus
`c_k ψ'_{λ/μ}(α)` when `λ/μ` is a vertical `(k+2)`-strip. -/
def gP (k : ℕ) (μ lam : YoungDiagram) : RatFunc ℚ :=
  (∑ ρ ∈ vStrips μ (k + 1),
      if lam ∈ vStrips ρ 1 then jackVPieriCoeff jackAlpha μ ρ * jackVPieriCoeff jackAlpha ρ lam
      else 0) -
    if lam ∈ vStrips μ (k + 2) then cK k * jackVPieriCoeff jackAlpha μ lam else 0

/-- The cells of `(2, 1^k)`: a cell `(i, j)` (row `i`, column `j`) lies in `(2, 1^k)` if and only
if `i ≤ k`, `j ≤ 1`, and `i = 0` or `j = 0`. -/
theorem hook21_mem_iff (k : ℕ) (c : ℕ × ℕ) :
    c ∈ hook21 k ↔ c.1 < k + 1 ∧ c.2 < 2 ∧ (c.1 = 0 ∨ c.2 = 0) := by
  rw [← YoungDiagram.mem_cells]
  simp [hook21, and_assoc]

/-- `|(2, 1^k)| = k + 2`. -/
theorem hook21_size_eq (k : ℕ) : (hook21 k).size = k + 2 := by
  unfold YoungDiagram.size hook21
  simp only
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_range_succ']
  simp [Finset.sum_range_succ]

/-- The diagram `(2, 1^k)` is not the column `(1^{k+2})`. -/
theorem hook21_ne_rect_one (k : ℕ) : hook21 k ≠ rect 1 (k + 2) := by
  intro h
  have h01 : ((0, 1) : ℕ × ℕ) ∈ hook21 k :=
    (hook21_mem_iff k (0, 1)).2 ⟨by omega, by omega, Or.inl rfl⟩
  rw [h, mem_rect_one_iff] at h01
  exact one_ne_zero h01.2

open Classical in
/-- The `λ` with `λ/(1^{k+1})` a vertical `1`-strip are `(2, 1^k)` and `(1^{k+2})`. -/
theorem vStrips_rect_one_one (k : ℕ) :
    vStrips (rect 1 (k + 1)) 1 = {hook21 k, rect 1 (k + 2)} := by
  have hsz : (rect 1 (k + 1)).size = k + 1 := by rw [PairForm.size_rect, one_mul]
  ext lam
  simp only [vStrips, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, partitionsOf,
    Set.Finite.mem_toFinset, Set.mem_setOf_eq, hsz]
  constructor
  · rintro ⟨hs, hle, -⟩
    have hsub : (rect 1 (k + 1)).cells ⊆ lam.cells := cells_subset_iff.2 hle
    have hcard : (lam.cells \ (rect 1 (k + 1)).cells).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub]
      change lam.size - (rect 1 (k + 1)).size = 1
      rw [hs, hsz]
      omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hcard
    have hcm := Finset.mem_sdiff.1 (hc ▸ Finset.mem_singleton_self c)
    rw [mem_cells, mem_cells] at hcm
    have hcells : ∀ d, d ∈ lam ↔ d ∈ rect 1 (k + 1) ∨ d = c := by
      intro d
      constructor
      · intro hd
        by_cases h : d ∈ rect 1 (k + 1)
        · exact Or.inl h
        · refine Or.inr (Finset.mem_singleton.1 ?_)
          rw [← hc, Finset.mem_sdiff, mem_cells, mem_cells]
          exact ⟨hd, h⟩
      · rintro (h | rfl)
        · exact (mem_cells d).1 (hsub ((mem_cells d).2 h))
        · exact hcm.1
    obtain ⟨⟨a, b⟩, hcm1⟩ : ∃ c' : ℕ × ℕ, c' = c := ⟨c, rfl⟩
    rcases Nat.eq_zero_or_pos b with hb | hb
    · right
      have hcr := hcm.2
      rw [← hcm1, mem_rect_one_iff] at hcr
      have ha : k + 1 ≤ a := by simp only at hcr; omega
      have hk : (k + 1, 0) ∈ lam := lam.up_left_mem ha (Nat.zero_le b) (hcm1 ▸ hcm.1)
      have hkc : (k + 1, 0) = c := by
        rcases (hcells _).1 hk with h | h
        · rw [mem_rect_one_iff] at h
          simp at h
        · exact h
      ext ⟨i, j⟩
      show (i, j) ∈ lam ↔ (i, j) ∈ rect 1 (k + 2)
      rw [hcells, mem_rect_one_iff, mem_rect_one_iff, ← hkc]
      simp only [Prod.mk.injEq]
      omega
    · left
      have hk : (0, 1) ∈ lam := lam.up_left_mem (Nat.zero_le a) hb (hcm1 ▸ hcm.1)
      have hkc : (0, 1) = c := by
        rcases (hcells _).1 hk with h | h
        · rw [mem_rect_one_iff] at h
          simp at h
        · exact h
      ext ⟨i, j⟩
      show (i, j) ∈ lam ↔ (i, j) ∈ hook21 k
      rw [hcells, mem_rect_one_iff, hook21_mem_iff, ← hkc]
      simp only [Prod.mk.injEq]
      omega
  · rintro (rfl | rfl)
    · refine ⟨hook21_size_eq k, cells_subset_iff.1 fun d hd => ?_, fun i => ?_⟩
      · rw [mem_cells, mem_rect_one_iff] at hd
        rw [mem_cells, hook21_mem_iff]
        omega
      · by_contra hlt
        push_neg at hlt
        have hm := mem_iff_lt_rowLen.2 hlt
        rw [hook21_mem_iff, rowLen_rect] at hm
        split_ifs at hm <;> simp only at hm <;> omega
    · refine ⟨by rw [PairForm.size_rect]; omega, cells_subset_iff.1 fun d hd => ?_, fun i => ?_⟩
      · rw [mem_cells, mem_rect_one_iff] at hd
        rw [mem_cells, mem_rect_one_iff]
        omega
      · rw [rowLen_rect, rowLen_rect]
        split_ifs <;> omega

/-- `ψ'_{(2,1^k)/(1^{k+1})}(α) = 1`: the strip is the cell `(0, 1)`, and the only cell of
`(2, 1^k)` in column `1` is `(0, 1)` itself, whose row meets the strip. -/
theorem vPieriCoeff_rect_one_hook21 (k : ℕ) :
    jackVPieriCoeff jackAlpha (rect 1 (k + 1)) (hook21 k) = 1 := by
  rw [jackVPieriCoeff]
  convert Finset.prod_empty
  refine Finset.filter_eq_empty_iff.2 fun s hs => ?_
  rintro ⟨⟨c, hc, hcμ, hc2⟩, hrow⟩
  rw [mem_cells, hook21_mem_iff] at hc hs
  rw [mem_cells, mem_rect_one_iff] at hcμ
  apply hrow
  refine ⟨s, (mem_cells s).2 ((hook21_mem_iff k s).2 hs), ?_, rfl⟩
  rw [mem_cells, mem_rect_one_iff]
  omega

/-- **`P_{(2,1^k)} = e_1 e_{k+1} - c_k e_{k+2}`** for a Jack family `P`: the Jack case of the first
identity of wall_factorization_2.tex, Proposition 2.5. Proof: Knop–Sahi, Theorem 6.3, at
`σ = (1^{k+1})`, `r = 1`, with `P_{(1^r)} = e_r` (Macdonald VI §10, p. 380). -/
theorem jackP_hook21 {P : YoungDiagram → SymFun (RatFunc ℚ)} (hP : IsJackP jackAlpha P) (k : ℕ) :
    P (hook21 k) = eFun 1 * eFun (k + 1) - cK k • eFun (k + 2) := by
  classical
  have hv := knop_sahi1996_thm_6_3_jack_vertical_pieri_holds P hP (rect 1 (k + 1)) 1 le_rfl
  rw [macdonald1995_vi_sec_10_jack_p_one_column_eq_e hP, vStrips_rect_one_one, Finset.sum_pair (hook21_ne_rect_one k),
    vPieriCoeff_rect_one_hook21, one_smul, macdonald1995_vi_sec_10_jack_p_one_column_eq_e hP] at hv
  rw [mul_comm, hv, cK, add_sub_cancel_right]

/-- **The double Pieri rule** (wall_factorization_2.tex, Proposition 2.5, Jack case): for every
`μ` and `λ`, `⟨J_μ J_{(2,1^k)}, J_λ⟩_α = c_μ c_{(2,1^k)} c'_λ g^P_T`, with `g^P_T` given by `gP`.
Proof: `jackP_hook21` and Knop–Sahi, Theorem 6.3, applied twice. -/
theorem jackPair_hook21 {P : YoungDiagram → SymFun (RatFunc ℚ)} (hP : IsJackP jackAlpha P)
    (μ lam : YoungDiagram) (k : ℕ) :
    jackPair jackAlpha P μ (hook21 k) lam =
      jackC jackAlpha μ * jackC jackAlpha (hook21 k) * jackCU jackAlpha lam * gP k μ lam := by
  have hN := jackForm_P_self hP lam
  have hc := jackC_alpha_ne_zero lam
  have hX : P μ * (eFun 1 * eFun (k + 1) - cK k • eFun (k + 2)) =
      ∑ ρ ∈ vStrips μ (k + 1), jackVPieriCoeff jackAlpha μ ρ • (P ρ * eFun 1) -
        cK k • (P μ * eFun (k + 2)) := by
    rw [mul_sub, mul_smul_comm, mul_comm (eFun 1), ← mul_assoc,
      knop_sahi1996_thm_6_3_jack_vertical_pieri_holds P hP μ (k + 1) (by omega), Finset.sum_mul]
    simp_rw [smul_mul_assoc]
  rw [jackPair, jackJ, jackJ, jackJ, smul_mul_smul_comm, GrojProofs.jackForm_smul_left,
    GrojProofs.jackForm_smul_right, jackP_hook21 hP k, hX, jackForm, diagForm_sub_left,
    ← jackForm, ← jackForm, GrojProofs.jackForm_sum_smul_left, GrojProofs.jackForm_smul_left,
    jackForm_mul_eFun knop_sahi1996_thm_6_3_jack_vertical_pieri_holds hP μ lam (k + 2) (by omega), gP]
  simp only [jackForm_mul_eFun knop_sahi1996_thm_6_3_jack_vertical_pieri_holds hP _ lam 1 le_rfl]
  rw [hN, mul_assoc (jackC jackAlpha μ * jackC jackAlpha (hook21 k)) (jackCU jackAlpha lam)]
  congr 1
  rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun ρ _ => ?_
    split_ifs
    · field_simp
    · simp
  · split_ifs
    · field_simp
    · simp

end Hook21

end UnionCorr

end
