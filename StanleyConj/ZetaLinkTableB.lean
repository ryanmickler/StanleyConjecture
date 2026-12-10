import StanleyConj.ZetaLinkTableA

/-!
# The weights of the boxes of `μ` in the table of Theorem 5.1

Auxiliary file for `ExtWeightsTable` (`ZetaLinkTable.lean`): the weights of a box in its state
(`stMu`, `stLam`), and their sum over the boxes of `μ` (`sum_st_mu_eq`), which is Steps 3 and 4 of
the proof of Theorem 5.1 (`stanley/hidden_structure_2/zeta_symmetry_report.md`, ours, report of
8 December 2026) for the boxes of types (A)–(D) before the core boxes are removed.

Notation as in `ZetaLinkTableA.lean`: `μ_r = μ.rowLen r`, `λ'_c = λ.colLen c` (from `0`),
`u = e^{ε₁}`, `v = e^{ε₂}`, `M a b = u^a v^b`, `R = λ'_0`, `X_N = XN μ λ` and `V_c = Vc μ λ`.
`uW ρ b` and `lW ρ b` are the weights `U_b` and `-L_b` of the upper and lower hooks of `b` in `ρ`.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace Zeta

namespace Table

open Classical Link

open UnionCorr.Table

noncomputable section

/-! ## The weights of a box -/

/-- For a box `(r, c)` of `ρ`, the character of the upper-hook weight is
`e^{U_{(r,c)}} = u^{ρ_r - c} v^{r + 1 - ρ'_c}`. -/
theorem uW_eq (ρ : YoungDiagram) {r c : ℕ} (h : (r, c) ∈ ρ) :
    ex (uW ρ (r, c)) = M ((ρ.rowLen r : ℤ) - c) ((r : ℤ) + 1 - ρ.colLen c) := by
  have h1 := YoungDiagram.mem_iff_lt_rowLen.1 h
  have h2 := YoungDiagram.mem_iff_lt_colLen.1 h
  rw [uW, M]
  congr 2
  · unfold YoungDiagram.arm
    simp only
    omega
  · unfold YoungDiagram.leg
    simp only
    omega

/-- For a box `(r, c)` of `ρ`, the character of the lower-hook weight is
`e^{-L_{(r,c)}} = u^{c + 1 - ρ_r} v^{ρ'_c - r}`. -/
theorem lW_eq (ρ : YoungDiagram) {r c : ℕ} (h : (r, c) ∈ ρ) :
    ex (lW ρ (r, c)) = M ((c : ℤ) + 1 - ρ.rowLen r) ((ρ.colLen c : ℤ) - r) := by
  have h1 := YoungDiagram.mem_iff_lt_rowLen.1 h
  have h2 := YoungDiagram.mem_iff_lt_colLen.1 h
  rw [lW, M]
  congr 2
  · unfold YoungDiagram.arm
    simp only
    omega
  · unfold YoungDiagram.leg
    simp only
    omega

variable (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)

/-- The weight of a box `c` of `μ` in its state: `e^{U_c}` in state `U`, `e^{-L_c}` in state
`L` (defined for every box, core boxes included). -/
def stMu (c : ℕ × ℕ) : Char := if stateUMu μ lam c then ex (uW μ c) else ex (lW μ c)

/-- The weight of a box `c` of `λ` in its state, with the hook of the opposite state:
`e^{-L_c}` in state `U`, `e^{U_c}` in state `L` (defined for every box, core boxes included). -/
def stLam (c : ℕ × ℕ) : Char := if stateULam μ lam hn c then ex (lW lam c) else ex (uW lam c)

variable {μ lam}

/-- A box of `μ` in a strip row is in state `L` as a box of `λ`. -/
theorem not_stateULam_of_mem {r c : ℕ} (h : (r, c) ∈ μ) (hr : stripRow μ lam r) :
    ¬ stateULam μ lam hn (r, c) := by
  rintro (hU | ⟨h0, h1, h2, -⟩)
  · exact hU.2 hr
  · rw [firstRow_toNat] at h2
    rw [YoungDiagram.mem_iff_lt_colLen] at h
    simp only at h1 h2
    rw [h1] at h
    omega

/-- A box `(r, c)` in a column `c` that is not a column of the strip (`c ∉ KTT.stripCols μ lam`) is
not in state `U` as a box of `λ` (`¬ stateULam`), that is, it is in state `L`. -/
theorem not_stateULam_of_not_mem {r c : ℕ} (hc : c ∉ KTT.stripCols μ lam) :
    ¬ stateULam μ lam hn (r, c) := by
  rintro (hU | ⟨h0, h1, -, -⟩)
  · exact hc hU.1
  · simp only at h1
    rw [h1] at hc
    exact hc (compCol_mem μ lam hn _)

/-- The boxes of a strip row: `-L_b` in `μ` and `U_b` in `λ`. In a vertical strip, for a box
`b = (r, c)` of `μ` in a strip row,
`st_μ(b) + st_λ(b) - (e^{U_b} + e^{-L_b})
= v^{r+1} (u^{μ_r - c + 1} v^{-λ'_c} - u^{μ_r - c} v^{-μ'_c})`, with the hooks `U_b`, `L_b` in
`μ`. -/
theorem st_stripRow (hs : KTT.IsVerticalStrip μ lam) {r c : ℕ} (hr : stripRow μ lam r)
    (hc : c < μ.rowLen r) :
    stMu μ lam (r, c) + stLam μ lam hn (r, c) - (ex (uW μ (r, c)) + ex (lW μ (r, c))) =
      M 0 ((r : ℤ) + 1) * (M ((μ.rowLen r : ℤ) - c + 1) (-(lam.colLen c : ℤ)) -
        M ((μ.rowLen r : ℤ) - c) (-(μ.colLen c : ℤ))) := by
  have hmu : (r, c) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.2 hc
  have hlam : (r, c) ∈ lam := hs.1 hmu
  have hrow : lam.rowLen r = μ.rowLen r + 1 := by
    have := hs.2 r
    unfold stripRow at hr
    omega
  rw [stMu, if_neg (fun h : stateUMu μ lam (r, c) => h.2 hr), stLam,
    if_neg (not_stateULam_of_mem hn hmu hr), uW_eq lam hlam, uW_eq μ hmu, hrow, mul_sub, M_mul,
    M_mul]
  have e1 : M (((μ.rowLen r + 1 : ℕ) : ℤ) - c) ((r : ℤ) + 1 - lam.colLen c) =
      M (0 + ((μ.rowLen r : ℤ) - c + 1)) ((r : ℤ) + 1 + -(lam.colLen c : ℤ)) :=
    M_congr (by push_cast; ring) (by ring)
  have e2 : M ((μ.rowLen r : ℤ) - c) ((r : ℤ) + 1 - μ.colLen c) =
      M (0 + ((μ.rowLen r : ℤ) - c)) ((r : ℤ) + 1 + -(μ.colLen c : ℤ)) :=
    M_congr (by ring) (by ring)
  rw [e1, e2]
  abel

/-- The boxes of a row that is not a strip row: both weights outside the strip columns, and
`U_b` in `μ`, `-L_b` in `λ` in a strip column. In a vertical strip, for a box `b = (r, c)` of `μ`
in a row that is not a strip row, `st_μ(b) + st_λ(b) - (e^{U_b} + e^{-L_b})` (hooks in `μ`) is
`(v^{λ'_c} - v^{μ'_c}) u^{c + 1 - μ_r} v^{-r}` when `c` is a strip column, and `0` otherwise. -/
theorem st_not_stripRow (hs : KTT.IsVerticalStrip μ lam) {r c : ℕ} (hr : ¬ stripRow μ lam r)
    (hc : c < μ.rowLen r) :
    stMu μ lam (r, c) + stLam μ lam hn (r, c) - (ex (uW μ (r, c)) + ex (lW μ (r, c))) =
      if c ∈ KTT.stripCols μ lam then
        (M 0 (lam.colLen c) - M 0 (μ.colLen c)) * M ((c : ℤ) + 1 - μ.rowLen r) (-(r : ℤ))
      else 0 := by
  have hmu : (r, c) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.2 hc
  have hlam : (r, c) ∈ lam := hs.1 hmu
  have hrow : lam.rowLen r = μ.rowLen r := by
    have := rowLen_le hs.1 r
    unfold stripRow at hr
    omega
  by_cases hS : c ∈ KTT.stripCols μ lam
  · have hU : stateUMu μ lam (r, c) := ⟨hS, hr⟩
    rw [if_pos hS, stMu, if_pos hU, stLam,
      if_pos (show stateULam μ lam hn (r, c) from Or.inl hU), lW_eq lam hlam, lW_eq μ hmu, hrow,
      sub_mul, M_mul, M_mul]
    have e1 : M ((c : ℤ) + 1 - μ.rowLen r) ((lam.colLen c : ℤ) - r) =
        M (0 + ((c : ℤ) + 1 - μ.rowLen r)) ((lam.colLen c : ℤ) + -(r : ℤ)) :=
      M_congr (by ring) (by ring)
    have e2 : M ((c : ℤ) + 1 - μ.rowLen r) ((μ.colLen c : ℤ) - r) =
        M (0 + ((c : ℤ) + 1 - μ.rowLen r)) ((μ.colLen c : ℤ) + -(r : ℤ)) :=
      M_congr (by ring) (by ring)
    rw [e1, e2]
    abel
  · have hcol : lam.colLen c = μ.colLen c := by
      have h1 := KTT.colLen_le_of_le hs.1 c
      have h2 := (mem_stripCols_iff μ lam c).not.1 hS
      omega
    rw [if_neg hS, stMu, if_neg (fun h : stateUMu μ lam (r, c) => hS h.1), stLam,
      if_neg (not_stateULam_of_not_mem hn hS), uW_eq lam hlam, uW_eq μ hmu, hrow, hcol]
    abel

/-! ## The sum over the boxes of `μ` -/

/-- The sum of the two weights over the boxes of `μ`, by rows. -/
theorem sum_st_mu (hs : KTT.IsVerticalStrip μ lam) :
    ∑ b ∈ μ.cells, (stMu μ lam b + stLam μ lam hn b) = tanChar μ +
      ∑ r ∈ NS μ lam, ∑ c ∈ Finset.range (μ.rowLen r),
        (if c ∈ KTT.stripCols μ lam then
          (M 0 (lam.colLen c) - M 0 (μ.colLen c)) * M ((c : ℤ) + 1 - μ.rowLen r) (-(r : ℤ))
        else 0) +
      ∑ b ∈ lam.cells \ μ.cells, M 0 ((b.1 : ℤ) + 1) * G μ lam b.2 := by
  have h1 : ∑ b ∈ μ.cells, (stMu μ lam b + stLam μ lam hn b) = tanChar μ +
      ∑ b ∈ μ.cells, (stMu μ lam b + stLam μ lam hn b - (ex (uW μ b) + ex (lW μ b))) := by
    rw [tanChar, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    abel
  rw [h1, add_assoc]
  congr 1
  rw [sum_cells_rows μ (KTT.colLen_le_of_le hs.1 0),
    ← Finset.sum_filter_add_sum_filter_not (Finset.range (lam.colLen 0))
      (fun r => stripRow μ lam r), add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : ¬ stripRow μ lam r := (Finset.mem_filter.1 hr).2
    refine Finset.sum_congr rfl fun c hc => ?_
    exact st_not_stripRow hn hs hr' (Finset.mem_range.1 hc)
  · rw [← sum_stripRows hs (fun r m => M 0 ((r : ℤ) + 1) * G μ lam m)]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : stripRow μ lam r := (Finset.mem_filter.1 hr).2
    rw [G, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    exact st_stripRow hn hs hr' (Finset.mem_range.1 hc)

/-- The terms of a column of the strip. In a vertical strip, for a column `c` with
`μ'_c ≤ λ'_c`, with `N` the rows of `λ` that are not strip rows (`NS`) and `Y_c` the sum of
`v^{r+1}` over `μ'_c ≤ r < λ'_c`:
`(v^{λ'_c} - v^{μ'_c}) Σ_{r ∈ N, c < μ_r} u^{c+1-μ_r} v^{-r} + Y_c G(c)` equals
`u^c (v^{λ'_c} - v^{μ'_c}) X_N + Σ_{μ'_c ≤ r < λ'_c} u^{c+1} v^{r+1-R}
- Σ_{μ'_c ≤ r < λ'_c} u v^{r+1-λ'_c}`. -/
theorem col_term (hs : KTT.IsVerticalStrip μ lam) {c : ℕ} (hc : μ.colLen c ≤ lam.colLen c) :
    (M 0 (lam.colLen c) - M 0 (μ.colLen c)) *
        ∑ r ∈ (NS μ lam).filter (fun r => c < μ.rowLen r),
          M ((c : ℤ) + 1 - μ.rowLen r) (-(r : ℤ)) +
      (∑ r ∈ Finset.Ico (μ.colLen c) (lam.colLen c), M 0 ((r : ℤ) + 1)) * G μ lam c =
    (M c (lam.colLen c) - M c (μ.colLen c)) * XN μ lam +
      ∑ r ∈ Finset.Ico (μ.colLen c) (lam.colLen c), M 1 (1 - (lam.colLen 0 : ℤ)) * M c r -
      ∑ r ∈ Finset.Ico (μ.colLen c) (lam.colLen c), M 1 ((r : ℤ) + 1 - lam.colLen c) := by
  set Y := ∑ r ∈ Finset.Ico (μ.colLen c) (lam.colLen c), M 0 ((r : ℤ) + 1) with hY
  have hYv : Y * (1 - M 0 (-1)) = M 0 (lam.colLen c) - M 0 (μ.colLen c) := by
    rw [← sum_Ico_tele (fun r : ℕ => M 0 (r : ℤ)) hc, hY, mul_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [one_sub_vinv_mul]
    exact congrArg₂ (· - ·) (M_congr rfl (by push_cast; ring)) (M_congr rfl (by ring))
  have hY1 : Y * M ((c : ℤ) + 1) (-(lam.colLen 0 : ℤ)) =
      ∑ r ∈ Finset.Ico (μ.colLen c) (lam.colLen c), M 1 (1 - (lam.colLen 0 : ℤ)) * M c r := by
    rw [hY, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [M_mul, M_mul]
    exact M_congr (by ring) (by ring)
  have hY2 : Y * M 1 (-(lam.colLen c : ℤ)) =
      ∑ r ∈ Finset.Ico (μ.colLen c) (lam.colLen c), M 1 ((r : ℤ) + 1 - lam.colLen c) := by
    rw [hY, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [M_mul]
    exact M_congr (by ring) (by ring)
  have hsplit : ∑ r ∈ (NS μ lam).filter (fun r => c < μ.rowLen r),
        M ((c : ℤ) + 1 - μ.rowLen r) (-(r : ℤ)) +
      ∑ r ∈ (NS μ lam).filter (fun r => μ.rowLen r ≤ c),
        M ((c : ℤ) + 1 - μ.rowLen r) (-(r : ℤ)) = M c 0 * XN μ lam := by
    have hf : (NS μ lam).filter (fun r => μ.rowLen r ≤ c) =
        (NS μ lam).filter (fun r => ¬ c < μ.rowLen r) := by
      refine Finset.filter_congr fun r _ => ?_
      exact not_lt.symm
    rw [hf, Finset.sum_filter_add_sum_filter_not, XN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [M_mul]
    exact M_congr (by ring) (by ring)
  have hc1 : M (c : ℤ) (lam.colLen c) = M 0 (lam.colLen c) * M c 0 := by
    rw [M_mul]
    exact M_congr (by ring) (by ring)
  have hc2 : M (c : ℤ) (μ.colLen c) = M 0 (μ.colLen c) * M c 0 := by
    rw [M_mul]
    exact M_congr (by ring) (by ring)
  rw [G_eq hs c, ← hY1, ← hY2, hc1, hc2, ← hYv]
  linear_combination (Y * (1 - M 0 (-1))) * hsplit + (M c 0 * XN μ lam) * hYv

/-- **Steps 3 and 4 for the boxes of `μ`**: the sum of the weights of the boxes of `μ`, in `μ` and
in `λ`, before the core boxes are removed. In a vertical strip,
`Σ_{b ∈ μ} (st_μ(b) + st_λ(b)) = ch(T_μ) + V_c X_N + u v^{1-R} Q_W
- Σ_{c strip column} Σ_{μ'_c ≤ r < λ'_c} u v^{r+1-λ'_c}`, with `Q_W` the character of `λ/μ`. -/
theorem sum_st_mu_eq (hs : KTT.IsVerticalStrip μ lam) :
    ∑ b ∈ μ.cells, (stMu μ lam b + stLam μ lam hn b) = tanChar μ + Vc μ lam * XN μ lam +
      M 1 (1 - (lam.colLen 0 : ℤ)) * qChar (lam.cells \ μ.cells) -
      ∑ c ∈ KTT.stripCols μ lam, ∑ r ∈ Finset.Ico (μ.colLen c) (lam.colLen c),
        M 1 ((r : ℤ) + 1 - lam.colLen c) := by
  have hTN : ∑ r ∈ NS μ lam, ∑ c ∈ Finset.range (μ.rowLen r),
        (if c ∈ KTT.stripCols μ lam then
          (M 0 (lam.colLen c) - M 0 (μ.colLen c)) * M ((c : ℤ) + 1 - μ.rowLen r) (-(r : ℤ))
        else 0) =
      ∑ c ∈ KTT.stripCols μ lam, (M 0 (lam.colLen c) - M 0 (μ.colLen c)) *
        ∑ r ∈ (NS μ lam).filter (fun r => c < μ.rowLen r),
          M ((c : ℤ) + 1 - μ.rowLen r) (-(r : ℤ)) := by
    have hin : ∀ r ∈ NS μ lam, ∑ c ∈ Finset.range (μ.rowLen r),
        (if c ∈ KTT.stripCols μ lam then
          (M 0 (lam.colLen c) - M 0 (μ.colLen c)) * M ((c : ℤ) + 1 - μ.rowLen r) (-(r : ℤ))
        else 0) =
        ∑ c ∈ KTT.stripCols μ lam, (if c < μ.rowLen r then
          (M 0 (lam.colLen c) - M 0 (μ.colLen c)) * M ((c : ℤ) + 1 - μ.rowLen r) (-(r : ℤ))
        else 0) := by
      intro r _
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_range, and_comm]
    rw [Finset.sum_congr rfl hin, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
  have hTW : ∑ b ∈ lam.cells \ μ.cells, M 0 ((b.1 : ℤ) + 1) * G μ lam b.2 =
      ∑ c ∈ KTT.stripCols μ lam,
        (∑ r ∈ Finset.Ico (μ.colLen c) (lam.colLen c), M 0 ((r : ℤ) + 1)) * G μ lam c := by
    rw [sum_skew_cols μ lam (fun b => M 0 ((b.1 : ℤ) + 1) * G μ lam b.2)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
  rw [sum_st_mu hn hs, hTN, hTW, add_assoc, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl (fun c _ => col_term hs (KTT.colLen_le_of_le hs.1 c)),
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, qChar_eq,
    sum_skew_cols μ lam (fun b => M b.2 b.1), Finset.mul_sum]
  simp only [Finset.mul_sum, Vc]
  abel

end

end Table

end Zeta

end UnionCorr
