import StanleyConj.JackLimitMain
import StanleyConj.JackStanleyCited
import StanleyConj.MacPieriHolds
import StanleyConj.MacOneRow

/-!
# Stanley's Pieri rule for `J_{(r)}`, from Macdonald's horizontal Pieri formula

This file proves Stanley's Pieri rule for `⟨J_μ J_{(r)}, J_λ⟩_α`, Stanley (1989), Theorem 6.1 with
Proposition 5.3, in the diagram form of Mickler, arXiv:2401.01582v3, Theorem 1.8. The statement is
`SymFun.stanley1989_thm_6_1_jack_pieri_one_row` (`JackStanleyCited.lean`) and the proof is
`SymFun.stanley1989_thm_6_1_jack_pieri_one_row_of_limit`. The route is that of the vertical rule
(`JackLimitApply.lean`): the residue at the Jack limit `q = 1 + α ε`, `t = 1 + ε`, `ε → 0`.

**Sources.**
* R. P. Stanley, Adv. Math. 77 (1989), 76–115: Theorem 6.1, p. 98, Proposition 5.3, p. 92.
* R. Mickler, arXiv:2401.01582v3, Theorem 1.8.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): VI (4.9), p. 323,
  VI (6.24)(i), pp. 340–341, VI (6.20), p. 340, VI (10.10), p. 379.

Notation: `b(a, l) = (1 − q^a t^{l+1})/(1 − q^{a+1} t^l)` (`macB`), the Macdonald `b` at a cell of
arm `a` and leg `l`, `c_λ(α)` the product of the lower hooks of `λ` (`jackC`), and
`c'_λ(α) = Π_{s ∈ λ} h^*_λ(s)` the product of the upper hooks (`jackCU`).

* Macdonald VI (6.24)(i) (`macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds`) and VI (4.9) (`macdonald1995_vi_eq_4_9_one_row_holds`) give, for
  `r ≥ 1`, `P_μ P_{(r)} = Σ_{λ} (Π_{a<r} b(a, 0))⁻¹ φ_{λ/μ} P_λ`, the sum over the `λ ⊇ μ` with
  `λ/μ` a horizontal `r`-strip (`JackLimit.macP_mul_macP_rect`).
* `JackLimit.hPieriCoeff_limit`: `φ_{λ/μ}(q, t)` has residue `φ_{λ/μ}(α)`
  (`JackLimit.jackHPieriCoeff`), the product of `b_λ(s) / b_μ(s)` over the cells `s ∈ λ` in a
  column that meets `λ/μ`, with `b_σ(s) = h_*^σ(s) / h^*_σ(s)` (`SymFun.jackBox`).
* `JackLimit.rowCoeff_limit`: `(Π_{a<r} b(a, 0))⁻¹` has residue
  `Π_{a<r} (a + 1) α / (1 + a α) = c'_{(r)}(α) / c_{(r)}(α)` (`JackLimit.jackRowCoeff`,
  `JackLimit.jackC_rect_mul_jackRowCoeff`).
* `JackLimit.jackHorizontalPieri_of_limit`: `P_μ P_{(r)} = Σ_λ (c'_{(r)} / c_{(r)}) φ_{λ/μ}(α) P_λ`
  for the Jack family, every `r` (for `r = 0` both sides are `P_μ`).
* `JackLimit.jackC_mul_jackCU_mul_hPieri`: for `μ ⊆ λ`,
  `c_μ(α) c'_λ(α) φ_{λ/μ}(α) = Π_{b ∈ μ} X(b) Π_{b ∈ λ} Y(b)` with `X(b) = h^*_μ(b)`,
  `Y(b) = h_*^λ(b)` if the column of `b` meets `λ/μ`, and `X(b) = h_*^μ(b)`, `Y(b) = h^*_λ(b)`
  otherwise. This is Stanley's diagram.
-/

open YoungDiagram MvPolynomial

noncomputable section

namespace JackLimit

/-! ### Residues of the coefficients -/

/-- `b_σ(s)` of Macdonald VI (6.20) (`SymFun.macBox`) has residue `b_σ(s)` of VI (10.10)
(`SymFun.jackBox`). -/
theorem macBox_limit (σ : YoungDiagram) (s : ℕ × ℕ) :
    IsInt (ι (SymFun.macBox σ s)) ∧
      res (ι (SymFun.macBox σ s)) = SymFun.jackBox (RatFunc.X : K) σ s := by
  unfold SymFun.macBox SymFun.jackBox
  split_ifs with hs
  · obtain ⟨h1, h2⟩ := macB_limit (σ.arm s) (σ.leg s)
    refine ⟨h1, ?_⟩
    rw [h2]
    unfold SymFun.jackLower SymFun.jackUpper
    rfl
  · rw [map_one]
    exact isInt_one_res

/-- `b_σ(s)` of Macdonald VI (10.10) (`SymFun.jackBox`) is nonzero in `ℚ(α)`, for every diagram `σ`
and cell `s`. -/
theorem jackBox_ne_zero (σ : YoungDiagram) (s : ℕ × ℕ) :
    SymFun.jackBox (RatFunc.X : K) σ s ≠ 0 := by
  unfold SymFun.jackBox
  split_ifs
  · exact div_ne_zero (SymFun.jackLower_alpha_ne_zero σ s) (SymFun.jackUpper_alpha_ne_zero σ s)
  · exact one_ne_zero

/-- `φ_{λ/μ}(α)`: the coefficient `φ_{λ/μ}` of Macdonald VI (6.24)(i) (pp. 340–341) at the Jack
limit, the product of `b_λ(s) / b_μ(s)` over the cells `s` of `λ` in a column that meets `λ/μ`,
with `b = SymFun.jackBox`. -/
def jackHPieriCoeff (μ lam : YoungDiagram) : K :=
  ∏ s ∈ lam.cells.filter (fun s => ∃ c ∈ lam.cells, c ∉ μ.cells ∧ c.2 = s.2),
    SymFun.jackBox (RatFunc.X : K) lam s / SymFun.jackBox (RatFunc.X : K) μ s

/-- `φ_{λ/μ}(q, t)` (`SymFun.hPieriCoeff`) has residue `φ_{λ/μ}(α)` (`jackHPieriCoeff`). -/
theorem hPieriCoeff_limit (μ lam : YoungDiagram) :
    IsInt (ι (SymFun.hPieriCoeff μ lam)) ∧
      res (ι (SymFun.hPieriCoeff μ lam)) = jackHPieriCoeff μ lam := by
  unfold SymFun.hPieriCoeff jackHPieriCoeff
  rw [map_prod]
  refine isInt_prod_res _ _ _ fun s _ => ?_
  obtain ⟨h1, h2⟩ := macBox_limit lam s
  obtain ⟨h3, h4⟩ := macBox_limit μ s
  rw [map_div₀]
  have h := isInt_div h1 h3 (by rw [h4]; exact jackBox_ne_zero μ s)
  exact ⟨h.1, by rw [h.2, h2, h4]⟩

/-- `c'_{(r)}(α) / c_{(r)}(α) = Π_{a<r} (a + 1) α / (1 + a α)`, the residue of
`(Π_{a<r} b(a, 0))⁻¹`. -/
def jackRowCoeff (r : ℕ) : K :=
  ∏ a ∈ Finset.range r, ((a : K) + 1) * RatFunc.X / (1 + (a : K) * RatFunc.X)

/-- `(Π_{a<r} b(a, 0))⁻¹` has residue `jackRowCoeff r`. -/
theorem rowCoeff_limit (r : ℕ) :
    IsInt (ι (∏ a ∈ Finset.range r, macB (a : ℤ) 0)⁻¹) ∧
      res (ι (∏ a ∈ Finset.range r, macB (a : ℤ) 0)⁻¹) = jackRowCoeff r := by
  have h := isInt_prod_res (Finset.range r) (fun a => ι (macB (a : ℤ) 0))
    (fun a => (1 + (a : K) * RatFunc.X) / (((a : K) + 1) * RatFunc.X)) fun a _ => by
      obtain ⟨h1, h2⟩ := macB_limit a 0
      refine ⟨h1, ?_⟩
      rw [h2]
      push_cast
      ring
  have h0 : ∏ a ∈ Finset.range r, (1 + (a : K) * RatFunc.X) / (((a : K) + 1) * RatFunc.X) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun a _ => by
      refine div_ne_zero ?_ ?_
      · have := natLinForm_ne_zero (c := a) (d := 1) (Or.inr one_ne_zero)
        push_cast at this
        rw [add_comm]
        exact this
      · have := natLinForm_ne_zero (c := a + 1) (d := 0) (Or.inl (Nat.succ_ne_zero a))
        push_cast at this
        simpa using this
  rw [map_inv₀, map_prod]
  have hi := h.1.inv (by rw [h.2]; exact h0)
  refine ⟨hi.1, ?_⟩
  rw [hi.2, h.2, jackRowCoeff, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [inv_div]

/-! ### The one-row partition `(r)` -/

/-- The cells of `(r)` are the `(0, j)` with `j < r`. -/
theorem mem_rect_row_iff (r : ℕ) (c : ℕ × ℕ) : c ∈ (rect r 1).cells ↔ c.1 = 0 ∧ c.2 < r := by
  obtain ⟨i, j⟩ := c
  show (i, j) ∈ rect r 1 ↔ i = 0 ∧ j < r
  rw [mem_iff_lt_rowLen, rowLen_rect]
  split_ifs with h <;> omega

/-- A product over the cells of `(r)` is the product over the `(0, j)` with `j < r`. -/
theorem prod_rect_row (r : ℕ) (f : ℕ × ℕ → K) :
    ∏ b ∈ (rect r 1).cells, f b = ∏ j ∈ Finset.range r, f (0, j) := by
  refine Finset.prod_nbij' (fun b => b.2) (fun j => (0, j)) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    exact Finset.mem_range.2 ((mem_rect_row_iff r b).1 hb).2
  · intro j hj
    exact (mem_rect_row_iff r _).2 ⟨rfl, Finset.mem_range.1 hj⟩
  · intro b hb
    obtain ⟨i, j⟩ := b
    have := ((mem_rect_row_iff r _).1 hb).1
    simp only at this ⊢
    rw [this]
  · intro j _
    rfl
  · intro b hb
    obtain ⟨i, j⟩ := b
    have := ((mem_rect_row_iff r _).1 hb).1
    simp only at this ⊢
    rw [this]

/-- The arm of the cell `(0, j)` of `(r)` is `r - 1 - j`. -/
theorem arm_rect_row (r j : ℕ) : (rect r 1).arm (0, j) = r - 1 - j := by
  rw [arm, rowLen_rect, if_pos Nat.zero_lt_one]
  simp only
  omega

/-- The leg of the cell `(0, j)` of `(r)`, `j < r`, is `0`. -/
theorem leg_rect_row {r j : ℕ} (hj : j < r) : (rect r 1).leg (0, j) = 0 := by
  rw [leg]
  simp only
  rw [← rowLen_transpose, PairForm.transpose_rect, rowLen_rect, if_pos hj]

/-- `c_{(r)}(α) = Π_{a<r} (1 + a α)`. -/
theorem jackC_rect_row (r : ℕ) :
    SymFun.jackC jackAlpha (rect r 1) = ∏ a ∈ Finset.range r, (1 + (a : K) * RatFunc.X) := by
  rw [SymFun.jackC, prod_rect_row, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [SymFun.jackLower, arm_rect_row, leg_rect_row (by omega : r - 1 - j < r),
    show r - 1 - (r - 1 - j) = j by omega]
  push_cast
  ring

/-- `c'_{(r)}(α) = Π_{a<r} (a + 1) α`. -/
theorem jackCU_rect_row (r : ℕ) :
    SymFun.jackCU jackAlpha (rect r 1) = ∏ a ∈ Finset.range r, ((a : K) + 1) * RatFunc.X := by
  rw [SymFun.jackCU, prod_rect_row, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [SymFun.jackUpper, arm_rect_row, leg_rect_row (by omega : r - 1 - j < r),
    show r - 1 - (r - 1 - j) = j by omega]
  push_cast
  ring

/-- `c_{(r)}(α) · jackRowCoeff r = c'_{(r)}(α)`: `jackRowCoeff r` is `c'_{(r)}(α) / c_{(r)}(α)`. -/
theorem jackC_rect_mul_jackRowCoeff (r : ℕ) :
    SymFun.jackC jackAlpha (rect r 1) * jackRowCoeff r = SymFun.jackCU jackAlpha (rect r 1) := by
  rw [jackC_rect_row, jackCU_rect_row, jackRowCoeff, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  have h : (1 + (a : K) * RatFunc.X) ≠ 0 := by
    have := natLinForm_ne_zero (c := a) (d := 1) (Or.inr one_ne_zero)
    push_cast at this
    rw [add_comm]
    exact this
  field_simp

/-! ### Horizontal strips with `r = 0` -/

/-- Every `μ` lies in `hStrips μ 0`: the empty skew shape `μ/μ` is a horizontal `0`-strip. -/
theorem mem_hStrips_zero_self (μ : YoungDiagram) : μ ∈ SymFun.hStrips μ 0 := by
  simp only [SymFun.hStrips, Finset.mem_filter]
  exact ⟨PairForm.mem_partitionsOf.2 (add_zero _), le_rfl,
    fun i => μ.rowLen_anti i (i + 1) (Nat.le_succ i)⟩

/-- The only horizontal `0`-strip `λ/μ` is `μ/μ`. -/
theorem eq_of_mem_hStrips_zero {μ lam : YoungDiagram} (h : lam ∈ SymFun.hStrips μ 0) :
    lam = μ := by
  simp only [SymFun.hStrips, Finset.mem_filter] at h
  obtain ⟨hs, hle, -⟩ := h
  have hsize := PairForm.mem_partitionsOf.1 hs
  have hsub : μ.cells ⊆ lam.cells := cells_subset_iff.2 hle
  have hc : μ.cells = lam.cells :=
    Finset.eq_of_subset_of_card_le hsub (by
      have : lam.size = μ.size := by rw [hsize, add_zero]
      exact this.le)
  exact YoungDiagram.ext hc.symm

/-- `φ_{μ/μ}(α) = 1`: no column meets `μ/μ`. -/
theorem jackHPieriCoeff_self (μ : YoungDiagram) : jackHPieriCoeff μ μ = 1 := by
  unfold jackHPieriCoeff
  refine Finset.prod_eq_one fun s hs => ?_
  obtain ⟨c, hc, hcn, -⟩ := (Finset.mem_filter.1 hs).2
  exact absurd hc hcn

/-- `(0) = (1^0)`, the empty partition. -/
theorem rect_zero_one : rect 0 1 = rect 1 0 := by
  ext ⟨i, j⟩
  show (i, j) ∈ rect 0 1 ↔ (i, j) ∈ rect 1 0
  rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, rowLen_rect, rowLen_rect]
  split_ifs <;> omega

/-! ### The horizontal Pieri formula for Jack functions -/

/-- For `r ≥ 1`, `P_μ P_{(r)} = Σ_λ (Π_{a<r} b(a, 0))⁻¹ φ_{λ/μ} P_λ` over the horizontal `r`-strips
`λ/μ`. This is Macdonald VI (6.24)(i) for `P_μ g_r`, with `P_{(r)}` in place of `g_r` by VI (4.9). -/
theorem macP_mul_macP_rect {Q : YoungDiagram → SymFun QQt}
    (hQ : SymFun.IsMacdonaldP macQ macT Q) (μ : YoungDiagram) {r : ℕ} (hr : 1 ≤ r) :
    Q μ * Q (rect r 1) = ∑ lam ∈ SymFun.hStrips μ r,
      ((∏ a ∈ Finset.range r, macB (a : ℤ) 0)⁻¹ * SymFun.hPieriCoeff μ lam) • Q lam := by
  rw [macdonald1995_vi_eq_4_9_one_row_holds Q hQ r, mul_smul_comm, macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds Q hQ μ r hr,
    Finset.smul_sum]
  simp only [smul_smul]

/-- **The horizontal Pieri formula for `P_{(r)}`, Jack case**: for the Jack family and every `r`,
`P_μ P_{(r)} = Σ_λ (c'_{(r)}(α) / c_{(r)}(α)) φ_{λ/μ}(α) P_λ`, the sum over the `λ ⊇ μ` with
`λ/μ` a horizontal `r`-strip. This is Macdonald VI (6.24)(i) at the Jack limit. Proof: the residue
of `macP_mul_macP_rect`. -/
theorem jackHorizontalPieri_of_limit {P : YoungDiagram → SymFun K}
    (hP : SymFun.IsJackP jackAlpha P) (μ : YoungDiagram) (r : ℕ) :
    P μ * P (rect r 1) =
      ∑ lam ∈ SymFun.hStrips μ r, (jackRowCoeff r * jackHPieriCoeff μ lam) • P lam := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h1 : P (rect 0 1) = 1 := by
      rw [rect_zero_one, SymFun.macdonald1995_vi_sec_10_jack_p_one_column_eq_e hP 0, SymFun.eFun_zero]
    rw [h1, mul_one, Finset.sum_eq_single_of_mem μ (mem_hStrips_zero_self μ)]
    · rw [jackRowCoeff, Finset.prod_range_zero, one_mul, jackHPieriCoeff_self, one_smul]
    · intro lam hlam hne
      exact absurd (eq_of_mem_hStrips_zero hlam) hne
  · obtain ⟨Q, hQ⟩ := SymFun.macdonald1995_vi_eq_4_7_existence
    have hPQ : P = fun lam => resSym (Q lam) := jackP_unique hP (isJackP_limit hQ)
    subst hPQ
    have h := congrArg resSym (macP_mul_macP_rect hQ μ hr)
    rw [resSym_mul (int_macP hQ μ) (int_macP hQ _), resSym_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun lam _ => ?_
    obtain ⟨h1, h2⟩ := rowCoeff_limit r
    obtain ⟨h3, h4⟩ := hPieriCoeff_limit μ lam
    have hm : IsInt (ι ((∏ a ∈ Finset.range r, macB (a : ℤ) 0)⁻¹ * SymFun.hPieriCoeff μ lam)) := by
      rw [map_mul]
      exact h1.mul h3
    rw [resSym_smul hm (int_macP hQ lam), map_mul, res_mul h1 h3, h2, h4]

/-! ### The pairing `⟨J_μ J_{(r)}, J_λ⟩_α` -/

open Classical in
/-- `⟨J_μ J_{(r)}, J_λ⟩_α = c_μ(α) c'_{(r)}(α) c'_λ(α) φ_{λ/μ}(α)` if `λ/μ` is a horizontal
`r`-strip, and `0` otherwise. -/
theorem jackPair_rect_row {P : YoungDiagram → SymFun K} (hP : SymFun.IsJackP jackAlpha P)
    (μ lam : YoungDiagram) (r : ℕ) :
    SymFun.jackPair jackAlpha P μ (rect r 1) lam =
      if lam ∈ SymFun.hStrips μ r then
        SymFun.jackC jackAlpha μ * SymFun.jackCU jackAlpha (rect r 1) *
          SymFun.jackCU jackAlpha lam * jackHPieriCoeff μ lam
      else 0 := by
  have e1 : SymFun.jackPair jackAlpha P μ (rect r 1) lam =
      SymFun.jackC jackAlpha μ * SymFun.jackC jackAlpha (rect r 1) * SymFun.jackC jackAlpha lam *
        SymFun.diagForm (SymFun.jackWeight jackAlpha) (P μ * P (rect r 1)) (P lam) := by
    simp only [SymFun.jackPair, SymFun.jackJ, SymFun.jackForm]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, SymFun.diagForm_smul_right,
      SymFun.diagForm_comm, SymFun.diagForm_smul_right, SymFun.diagForm_comm]
    ring
  have horth : ∀ κ, κ ≠ lam →
      SymFun.diagForm (SymFun.jackWeight jackAlpha) (P κ) (P lam) = 0 :=
    fun κ hκ => hP.orthogonal κ lam hκ
  rw [e1, jackHorizontalPieri_of_limit hP μ r, SymFun.diagForm_sum_smul_left]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem lam h fun κ _ hκ => by rw [horth κ hκ, mul_zero]]
    have hN := SymFun.jackForm_P_self hP lam
    rw [SymFun.jackForm] at hN
    rw [hN, ← jackC_rect_mul_jackRowCoeff]
    have hc := SymFun.jackC_alpha_ne_zero lam
    field_simp
  · rw [Finset.sum_eq_zero fun κ hκ => by rw [horth κ (fun h' => h (h' ▸ hκ)), mul_zero],
      mul_zero]

open Classical in
/-- **The horizontal Pieri coefficient as a Stanley diagram**: for `μ ⊆ λ`,
`c_μ(α) c'_λ(α) φ_{λ/μ}(α)` is the product over the boxes of `μ` of `h^*_μ(b)` if the column of `b`
meets `λ/μ` and `h_*^μ(b)` otherwise, times the product over the boxes of `λ` of `h_*^λ(b)` if the
column of `b` meets `λ/μ` and `h^*_λ(b)` otherwise. These are the factors of Stanley (1989),
(38) and (39). -/
theorem jackC_mul_jackCU_mul_hPieri {μ lam : YoungDiagram} (hle : μ ≤ lam) :
    SymFun.jackC jackAlpha μ * SymFun.jackCU jackAlpha lam * jackHPieriCoeff μ lam =
      (∏ b ∈ μ.cells, if SymFun.ColMeets μ lam b.2 then SymFun.jackUpper jackAlpha μ b
          else SymFun.jackLower jackAlpha μ b) *
        ∏ b ∈ lam.cells, if SymFun.ColMeets μ lam b.2 then SymFun.jackLower jackAlpha lam b
          else SymFun.jackUpper jackAlpha lam b := by
  have hsub : μ.cells ⊆ lam.cells := cells_subset_iff.2 hle
  -- `g s = b_μ(s)⁻¹` on the columns that meet `λ/μ`, and `1` elsewhere
  let g : ℕ × ℕ → K := fun s =>
    if SymFun.ColMeets μ lam s.2 then (SymFun.jackBox jackAlpha μ s)⁻¹ else 1
  let f : ℕ × ℕ → K := fun s =>
    if SymFun.ColMeets μ lam s.2 then SymFun.jackBox jackAlpha lam s else 1
  have hH : jackHPieriCoeff μ lam = (∏ s ∈ lam.cells, f s) * ∏ s ∈ lam.cells, g s := by
    rw [jackHPieriCoeff, Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    simp only [f, g]
    by_cases h : SymFun.ColMeets μ lam s.2
    · have h' : ∃ c ∈ lam.cells, c ∉ μ.cells ∧ c.2 = s.2 := h
      rw [if_pos h', if_pos h, if_pos h, div_eq_mul_inv]
    · have h' : ¬ ∃ c ∈ lam.cells, c ∉ μ.cells ∧ c.2 = s.2 := h
      rw [if_neg h', if_neg h, if_neg h, mul_one]
  have hG : ∏ s ∈ lam.cells, g s = ∏ s ∈ μ.cells, g s := by
    refine (Finset.prod_subset hsub fun s _ hs => ?_).symm
    simp only [g, SymFun.jackBox, if_neg hs, inv_one, ite_self]
  have hM : (∏ b ∈ μ.cells, if SymFun.ColMeets μ lam b.2 then SymFun.jackUpper jackAlpha μ b
      else SymFun.jackLower jackAlpha μ b) = SymFun.jackC jackAlpha μ * ∏ s ∈ μ.cells, g s := by
    rw [SymFun.jackC, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs => ?_
    simp only [g]
    by_cases h : SymFun.ColMeets μ lam s.2
    · rw [if_pos h, if_pos h, SymFun.jackBox, if_pos hs, inv_div]
      have h1 := SymFun.jackLower_alpha_ne_zero μ s
      field_simp
    · rw [if_neg h, if_neg h, mul_one]
  have hL : (∏ b ∈ lam.cells, if SymFun.ColMeets μ lam b.2 then SymFun.jackLower jackAlpha lam b
      else SymFun.jackUpper jackAlpha lam b) =
      SymFun.jackCU jackAlpha lam * ∏ s ∈ lam.cells, f s := by
    rw [SymFun.jackCU, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs => ?_
    simp only [f]
    by_cases h : SymFun.ColMeets μ lam s.2
    · rw [if_pos h, if_pos h, SymFun.jackBox, if_pos hs]
      have h1 := SymFun.jackUpper_alpha_ne_zero lam s
      field_simp
    · rw [if_neg h, if_neg h, mul_one]
  rw [hM, hL, hH, hG]
  ring

end JackLimit

namespace SymFun

/-- Proof of `stanley1989_thm_6_1_jack_pieri_one_row` (`JackStanleyCited.lean`) as the residue at
the Jack limit of Macdonald's horizontal Pieri formula VI (6.24)(i)
(`macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds`) with VI (4.9)
(`macdonald1995_vi_eq_4_9_one_row_holds`) and the norm formula `jackForm_P_self`. -/
theorem stanley1989_thm_6_1_jack_pieri_one_row_of_limit : stanley1989_thm_6_1_jack_pieri_one_row := by
  intro P hP μ lam r
  rw [JackLimit.jackPair_rect_row hP μ lam r]
  split_ifs with h
  · have hle : μ ≤ lam := by
      simp only [hStrips, Finset.mem_filter] at h
      exact h.2.1
    have e : jackCU jackAlpha (rect r 1) =
        ∏ b ∈ (rect r 1).cells, jackUpper jackAlpha (rect r 1) b := rfl
    rw [← e]
    linear_combination (jackCU jackAlpha (rect r 1)) * JackLimit.jackC_mul_jackCU_mul_hPieri hle
  · rfl

/-- Proof of `stanley1989_thm_6_1_jack_pieri_one_row` (`JackStanleyCited.lean`), the same as
`stanley1989_thm_6_1_jack_pieri_one_row_of_limit`.

Source: Stanley, Adv. Math. 77 (1989), Theorem 6.1 (p. 98) and Proposition 5.3 (p. 92).
Proposition 5.3: "⟨J_μ J_n, J_λ⟩ ≠ 0 if and only if μ ⊆ λ and λ/μ is a horizontal n-strip".
Theorem 6.1: for `μ ⊆ λ` with `λ/μ` a horizontal `n`-strip,
`⟨J_μ J_n, J_λ⟩ = (Π_{s∈μ} A_{λμ}(s)) (Π_{s∈(n)} h^*_{(n)}(s)) (Π_{s∈λ} B_{λμ}(s))` (Stanley (38)),
with `A_{λμ}(s) = h^μ_*(s)` if `λ/μ` contains no square in the column of `s` and `h^*_μ(s)`
otherwise, and `B_{λμ}(s) = h^*_λ(s)` and `h^λ_*(s)` likewise (Stanley (39)). The Lean statement is
the same value in the diagram form of Mickler, arXiv:2401.01582v3, Theorem 1.8 (translation in the
docstring of `stanley1989_thm_6_1_jack_pieri_one_row`). -/
theorem stanley1989_thm_6_1_jack_pieri_one_row_holds : stanley1989_thm_6_1_jack_pieri_one_row := stanley1989_thm_6_1_jack_pieri_one_row_of_limit

end SymFun

end
