import StanleyConj.ZetaLinkStrip

/-!
# Formula (E) in the second form, and the column identity

Auxiliary file for `ExtWeightsTable` (`ZetaLinkTable.lean`): sums over the boxes of a strip by
columns, the second form (E2) of formula (E) (`formulaE_eq`), and the identity `G_eq` for a row of
the strip. The monomials `M a b` of `Char` and their identities, and `sum_cells_rows`, are in
`GenCharacters.lean` (namespace `UnionCorr.Table`).

Here `μ_r = μ.rowLen r` and `λ'_c = λ.colLen c`, with rows and columns numbered from `0`;
`u = e^{ε₁}`, `v = e^{ε₂}`, `M a b = u^a v^b`.

**Sources.** `stanley/hidden_structure_2/zeta_symmetry_report.md` (ours, report of 8 December 2026,
called the zeta report), Theorem 5.1.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace Zeta

namespace Table

open Classical Link

open KTT (wt2_add wt2_neg)

open UnionCorr.Table

noncomputable section

/-! ## Sums over boxes -/

section Sums

variable {A : Type*} [AddCommMonoid A]

/-- A sum over the boxes of `λ/μ`, by columns. -/
theorem sum_skew_cols (μ lam : YoungDiagram) (g : ℕ × ℕ → A) :
    ∑ b ∈ lam.cells \ μ.cells, g b =
      ∑ c ∈ KTT.stripCols μ lam, ∑ r ∈ Finset.Ico (μ.colLen c) (lam.colLen c), g (r, c) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := lam.cells \ μ.cells) (t := KTT.stripCols μ lam)
    (g := Prod.snd) (fun b hb => Finset.mem_image_of_mem _ hb)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : (lam.cells \ μ.cells).filter (fun a => a.2 = c) =
      (Finset.Ico (μ.colLen c) (lam.colLen c)).image fun r => (r, c) := by
    ext ⟨r, c'⟩
    simp only [Finset.mem_filter, KTT.mem_skew_iff, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨r, h1, rfl, rfl⟩
    · rintro ⟨r', h1, rfl, rfl⟩
      exact ⟨h1, rfl⟩
  rw [h, Finset.sum_image fun a _ b _ hab => (Prod.mk.inj hab).1]

variable {μ lam : YoungDiagram}

/-- In a vertical strip, a box `(r, c)` of `λ/μ` has `μ_r = c` and `λ_r = c + 1`. -/
theorem rowLen_of_skew (hs : KTT.IsVerticalStrip μ lam) {r c : ℕ} (h1 : μ.colLen c ≤ r)
    (h2 : r < lam.colLen c) : μ.rowLen r = c ∧ lam.rowLen r = c + 1 := by
  have a1 : (r, c) ∈ lam := YoungDiagram.mem_iff_lt_colLen.2 h2
  have a2 : (r, c) ∉ μ := by
    rw [YoungDiagram.mem_iff_lt_colLen]
    omega
  rw [YoungDiagram.mem_iff_lt_rowLen] at a1 a2
  have := hs.2 r
  omega

/-- The strip rows are the rows of the boxes of the strip. -/
theorem sum_stripRows (hs : KTT.IsVerticalStrip μ lam) (g : ℕ → ℕ → A) :
    ∑ r ∈ (Finset.range (lam.colLen 0)).filter (fun r => stripRow μ lam r), g r (μ.rowLen r) =
      ∑ b ∈ lam.cells \ μ.cells, g b.1 b.2 := by
  symm
  refine Finset.sum_nbij' (fun b => b.1) (fun r => (r, μ.rowLen r)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r, c⟩ hb
    rw [KTT.mem_skew_iff] at hb
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_of_lt_of_le hb.2 (lam.colLen_anti 0 c (Nat.zero_le c)), stripRow_of_mem hb.1 hb.2⟩
  · intro r hr
    rw [Finset.mem_filter] at hr
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
    exact ⟨hr.2, lt_irrefl _⟩
  · rintro ⟨r, c⟩ hb
    rw [KTT.mem_skew_iff] at hb
    simp only [Prod.mk.injEq, true_and]
    exact (rowLen_of_skew hs hb.1 hb.2).1
  · intro r _
    rfl
  · rintro ⟨r, c⟩ hb
    rw [KTT.mem_skew_iff] at hb
    simp only
    rw [(rowLen_of_skew hs hb.1 hb.2).1]

end Sums

/-! ## Formula (E), second form -/

variable (μ lam : YoungDiagram)

/-- The rows of `λ` that are not strip rows. -/
def NS : Finset ℕ := (Finset.range (lam.colLen 0)).filter fun r => ¬ stripRow μ lam r

/-- `Σ u^{1 - μ_r} v^{-r}` over the rows of `λ` that are not strip rows. -/
def XN : Char := ∑ r ∈ NS μ lam, M (1 - (μ.rowLen r : ℤ)) (-(r : ℤ))

/-- `Σ_c u^c (v^{λ'_c} - v^{μ'_c})` over the columns of the strip. -/
def Vc : Char := ∑ c ∈ KTT.stripCols μ lam, (M c (lam.colLen c) - M c (μ.colLen c))

variable {μ lam}

theorem one_sub_v_mul_qW :
    (1 - M 0 1) * qChar (lam.cells \ μ.cells) = -Vc μ lam := by
  rw [qChar_eq, sum_skew_cols μ lam (fun b => M b.2 b.1), Finset.mul_sum, Vc,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' := (mem_stripCols_iff μ lam c).1 hc
  rw [Finset.mul_sum]
  simp only [one_sub_v_mul]
  have h := sum_Ico_tele (fun r : ℕ => M c r) hc'.le
  have h2 : ∑ r ∈ Finset.Ico (μ.colLen c) (lam.colLen c), (M (c : ℤ) (r : ℤ) - M c ((r : ℤ) + 1)) =
      -∑ r ∈ Finset.Ico (μ.colLen c) (lam.colLen c), (M (c : ℤ) ((r + 1 : ℕ) : ℤ) - M c r) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [neg_sub]
    congr 1
  rw [h2, h]

theorem one_sub_u_mul_conj_qMu (hle : μ ≤ lam) :
    (1 - M 1 0) * conj (qChar μ.cells) =
      ∑ r ∈ Finset.range (lam.colLen 0), M (1 - (μ.rowLen r : ℤ)) (-(r : ℤ)) -
        ∑ r ∈ Finset.range (lam.colLen 0), M 1 (-(r : ℤ)) := by
  rw [qChar_eq, sum_cells_rows μ (KTT.colLen_le_of_le hle 0) (fun b => M b.2 b.1), conj_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [conj_sum, Finset.mul_sum]
  simp only [conj_M, one_sub_u_mul]
  have h := Finset.sum_range_sub (fun c : ℕ => M (1 - (c : ℤ)) (-(r : ℤ))) (μ.rowLen r)
  simp only [Nat.cast_zero, sub_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  · exact M_congr (by push_cast; ring) rfl
  · exact M_congr (by ring) rfl

theorem one_sub_v_mul_rows (R : ℕ) :
    (1 - M 0 1) * ∑ r ∈ Finset.range R, M 1 (-(r : ℤ)) = M 1 (1 - (R : ℤ)) - M 1 1 := by
  rw [Finset.mul_sum]
  simp only [one_sub_v_mul]
  have h := Finset.sum_range_sub (fun r : ℕ => M 1 (1 - (r : ℤ))) R
  simp only [Nat.cast_zero, sub_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  · exact M_congr rfl (by push_cast; ring)
  · exact M_congr rfl (by ring)

theorem rows_split (hs : KTT.IsVerticalStrip μ lam) :
    ∑ r ∈ Finset.range (lam.colLen 0), M (1 - (μ.rowLen r : ℤ)) (-(r : ℤ)) =
      XN μ lam + M 1 0 * conj (qChar (lam.cells \ μ.cells)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (lam.colLen 0))
    (fun r => stripRow μ lam r), add_comm]
  congr 1
  rw [sum_stripRows hs (fun r m => M (1 - (m : ℤ)) (-(r : ℤ))), qChar_eq, conj_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [conj_M, M_mul]
  exact M_congr (by ring) (by ring)

/-- **Formula (E2)** (zeta report, proof of Theorem 5.1, Step 2), with `R` the number of rows of
`λ`, for a vertical strip: formula (E) (`formulaE`) equals
`u + Σ v^j + ch(T_μ) + Σ_c u^c (v^{λ'_c} - v^{μ'_c}) Σ_{r not a strip row} u^{1-μ_r} v^{-r}
+ u v^{1-R} Q_W - u Q_F conj(Q_L)`. -/
theorem formulaE_eq {n : ℕ} (hn : (KTT.stripCols μ lam).card = n) (hs : KTT.IsVerticalStrip μ lam)
    (k : ℕ) :
    formulaE μ lam hn k = M 1 0 + ∑ j ∈ Finset.Icc 1 k, M 0 1 ^ j + tanChar μ +
      Vc μ lam * XN μ lam + M 1 (1 - (lam.colLen 0 : ℤ)) * qChar (lam.cells \ μ.cells) -
      M 1 0 * qChar (firstBoxes μ lam hn) * conj (qChar (lastBoxes μ lam hn)) := by
  have h1u := one_sub_u_mul_conj_qMu hs.1
  have h1v := one_sub_v_mul_qW (μ := μ) (lam := lam)
  have h1v' := one_sub_v_mul_rows (lam.colLen 0)
  have hrows := rows_split hs
  have huv : M 1 0 * M 0 1 = M 1 1 := by
    rw [M_mul]
    rfl
  show M 1 0 + ∑ j ∈ Finset.Icc 1 k, M 0 1 ^ j + tanChar μ +
      M 1 0 * M 0 1 * qChar (lam.cells \ μ.cells) -
      (1 - M 1 0) * (1 - M 0 1) * qChar (lam.cells \ μ.cells) * conj (qChar μ.cells) +
      M 1 0 * (1 - M 0 1) * qChar (lam.cells \ μ.cells) * conj (qChar (lam.cells \ μ.cells)) -
      M 1 0 * qChar (firstBoxes μ lam hn) * conj (qChar (lastBoxes μ lam hn)) = _
  rw [hrows] at h1u
  linear_combination
    (-(1 - M 0 1) * qChar (lam.cells \ μ.cells)) * h1u - XN μ lam * h1v +
      qChar (lam.cells \ μ.cells) * h1v' + qChar (lam.cells \ μ.cells) * huv

/-! ## The column identity -/

variable (μ lam)

/-- `G(C) = Σ_{c < C} u^{C-c} (u v^{-λ'_c} - v^{-μ'_c})`. -/
def G (C : ℕ) : Char :=
  ∑ c ∈ Finset.range C, (M ((C : ℤ) - c + 1) (-(lam.colLen c : ℤ)) - M ((C : ℤ) - c) (-(μ.colLen c : ℤ)))

variable {μ lam}

theorem G_succ (C : ℕ) : G μ lam (C + 1) =
    M 1 0 * G μ lam C + (M 2 (-(lam.colLen C : ℤ)) - M 1 (-(μ.colLen C : ℤ))) := by
  rw [G, Finset.sum_range_succ, G, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_sub, M_mul, M_mul]
    congr 1
    · exact M_congr (by push_cast; ring) (by ring)
    · exact M_congr (by push_cast; ring) (by ring)
  · congr 1
    · exact M_congr (by push_cast; ring) rfl
    · exact M_congr (by push_cast; ring) rfl

/-- In a vertical strip, the rows `r` of `λ` that are not strip rows and have `μ_r ≤ C + 1` are
those with `μ_r ≤ C` together with the rows `λ'_{C+1} ≤ r < μ'_C`. -/
theorem NS_filter_succ (hs : KTT.IsVerticalStrip μ lam) (C : ℕ) :
    (NS μ lam).filter (fun r => μ.rowLen r ≤ C + 1) =
      (NS μ lam).filter (fun r => μ.rowLen r ≤ C) ∪
        Finset.Ico (lam.colLen (C + 1)) (μ.colLen C) := by
  ext r
  simp only [NS, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
  simp only [stripRow]
  have h1 := rowLen_le hs.1 r
  have h2 : r < lam.colLen 0 ↔ 0 < lam.rowLen r := by
    rw [← YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.mem_iff_lt_rowLen]
  have h3 : lam.colLen (C + 1) ≤ r ↔ lam.rowLen r ≤ C + 1 := by
    rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, not_lt]
  have h4 : r < μ.colLen C ↔ C < μ.rowLen r := by
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
  rw [h2, h3, h4]
  omega

theorem colLen_succ_le (hs : KTT.IsVerticalStrip μ lam) (C : ℕ) :
    lam.colLen (C + 1) ≤ μ.colLen C := by
  by_contra h
  push_neg at h
  have a1 : (μ.colLen C, C + 1) ∈ lam := YoungDiagram.mem_iff_lt_colLen.2 h
  have a2 : (μ.colLen C, C) ∉ μ := by
    rw [YoungDiagram.mem_iff_lt_colLen]
    exact lt_irrefl _
  rw [YoungDiagram.mem_iff_lt_rowLen] at a1 a2
  have := hs.2 (μ.colLen C)
  omega

/-- **The column identity**: for every `C`,
`G(C) = u^{C+1} v^{-R} - u v^{-λ'_C} + (1 - v⁻¹) Σ u^{C+1-μ_r} v^{-r}`, the sum over the rows `r`
that are not strip rows and have `μ_r ≤ C`. -/
theorem G_eq (hs : KTT.IsVerticalStrip μ lam) (C : ℕ) :
    G μ lam C = M ((C : ℤ) + 1) (-(lam.colLen 0 : ℤ)) - M 1 (-(lam.colLen C : ℤ)) +
      (1 - M 0 (-1)) * ∑ r ∈ (NS μ lam).filter (fun r => μ.rowLen r ≤ C),
        M ((C : ℤ) + 1 - μ.rowLen r) (-(r : ℤ)) := by
  induction C with
  | zero =>
    have hemp : (NS μ lam).filter (fun r => μ.rowLen r ≤ 0) = ∅ := by
      ext r
      simp only [NS, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      simp only [stripRow]
      have h2 : r < lam.colLen 0 ↔ 0 < lam.rowLen r := by
        rw [← YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.mem_iff_lt_rowLen]
      rw [h2]
      omega
    rw [hemp, Finset.sum_empty, mul_zero, add_zero, G, Finset.range_zero, Finset.sum_empty]
    rw [eq_comm, sub_eq_zero]
    exact M_congr (by simp) rfl
  | succ C ih =>
    rw [G_succ, ih, NS_filter_succ hs, Finset.sum_union]
    · have htele : (1 - M 0 (-1)) * ∑ r ∈ Finset.Ico (lam.colLen (C + 1)) (μ.colLen C),
          M (((C + 1 : ℕ) : ℤ) + 1 - μ.rowLen r) (-(r : ℤ)) =
          M 1 (-(lam.colLen (C + 1) : ℤ)) - M 1 (-(μ.colLen C : ℤ)) := by
        have h := sum_Ico_tele (fun r : ℕ => M 1 (-(r : ℤ))) (colLen_succ_le hs C)
        rw [← neg_sub (M 1 (-(μ.colLen C : ℤ))), ← h, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr' : μ.rowLen r = C + 1 := by
          have hmem : r ∈ (NS μ lam).filter (fun r => μ.rowLen r ≤ C + 1) := by
            rw [NS_filter_succ hs]
            exact Finset.mem_union_right _ hr
          rw [Finset.mem_Ico] at hr
          have h4 : r < μ.colLen C ↔ C < μ.rowLen r := by
            rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
          have := (Finset.mem_filter.1 hmem).2
          have := h4.1 hr.2
          omega
        rw [one_sub_vinv_mul, neg_sub, hr']
        congr 1
        · exact M_congr (by push_cast; ring) rfl
        · exact M_congr (by push_cast; ring) (by push_cast; ring)
      have hshift : ∑ r ∈ (NS μ lam).filter (fun r => μ.rowLen r ≤ C),
          M (((C + 1 : ℕ) : ℤ) + 1 - μ.rowLen r) (-(r : ℤ)) =
          M 1 0 * ∑ r ∈ (NS μ lam).filter (fun r => μ.rowLen r ≤ C),
            M ((C : ℤ) + 1 - μ.rowLen r) (-(r : ℤ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [M_mul]
        exact M_congr (by push_cast; ring) (by ring)
      have h2 : M 1 0 * M 1 (-(lam.colLen C : ℤ)) = M 2 (-(lam.colLen C : ℤ)) := by
        rw [M_mul]
        exact M_congr (by ring) (by ring)
      have h3 : M 1 0 * M ((C : ℤ) + 1) (-(lam.colLen 0 : ℤ)) =
          M (((C + 1 : ℕ) : ℤ) + 1) (-(lam.colLen 0 : ℤ)) := by
        rw [M_mul]
        exact M_congr (by push_cast; ring) (by ring)
      rw [hshift, mul_add (1 - M 0 (-1)) _ _, htele, ← h3, ← h2]
      ring
    · rw [Finset.disjoint_left]
      intro r hr hr'
      rw [Finset.mem_filter] at hr
      rw [Finset.mem_Ico] at hr'
      have h4 : r < μ.colLen C ↔ C < μ.rowLen r := by
        rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
      have := h4.1 hr'.2
      omega

end

end Table

end Zeta

end UnionCorr
