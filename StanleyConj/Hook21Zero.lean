import StanleyConj.Hook21Pieri
import StanleyConj.KTTDefs

/-!
# The triples with `g^P_T = 0` for `ν = (2, 1^k)`

For `T = (μ, (2,1^k); λ)`, the coefficient `g^P_T` of the double Pieri rule (`Hook21.gP`,
`Hook21Pieri.lean`) vanishes in the two cases below, so `g_T = 0` there. Both are used in
`Hook21Target.lean`. The proofs are elementary and use only the definition of `gP` and the cell
form of the Jack vertical Pieri coefficient `ψ'_{λ/μ}` (`jackVPieriCoeff`, `JackPieri.lean`).
* `Hook21.gP_eq_zero`: `λ/μ` is neither a vertical `(k+2)`-strip nor a skew shape of `k + 2` boxes
  with one row of two boxes and every other row of at most one box. Then there is no `ρ` with
  `ρ/μ` a vertical `(k+1)`-strip and `λ/ρ` one box, and the correction term is `0`.
* `Hook21.gP_oneCol`: `λ/μ` is a vertical `(k+2)`-strip in one column `j`, in the rows
  `a, …, a + k + 1`. The only `ρ` is `λ` without `(a + k + 1, j)`, and
  `ψ'_{ρ/μ} ψ'_{λ/ρ} = c_k ψ'_{λ/μ}`: the factors at the boxes of `μ` above the strip cancel, and
  the factors at the boxes of `ρ/μ` give
  `Π_{m=0}^{k} b(0, m+1) / b(0, m) = b(0, k+1) / b(0, 0) = c_k`, with
  `b(a, l) = (l + 1 + a α) / (l + (a + 1) α)` the value of `b_σ(s)` (`jackBox`) at a box of
  arm `a` and leg `l`.
-/

open YoungDiagram SymFun

noncomputable section

namespace UnionCorr

namespace Hook21

/-! ### Helper lemmas -/

/-- Membership in `vStrips μ r`. -/
private theorem mem_vStrips_iff {μ lam : YoungDiagram} {r : ℕ} :
    lam ∈ vStrips μ r ↔ lam.size = μ.size + r ∧ μ ≤ lam ∧ ∀ i, lam.rowLen i ≤ μ.rowLen i + 1 := by
  simp only [vStrips, Finset.mem_filter, PairForm.mem_partitionsOf]

/-- `μ ⊆ λ` gives `μ_i ≤ λ_i`. -/
private theorem rowLen_mono {μ lam : YoungDiagram} (h : μ ≤ lam) (i : ℕ) :
    μ.rowLen i ≤ lam.rowLen i := by
  by_contra hlt
  push_neg at hlt
  exact lt_irrefl _ (mem_iff_lt_rowLen.1 (h (mem_iff_lt_rowLen.2 hlt)))

/-- A row length determined by the cells of the row. -/
private theorem rowLen_eq_of {σ : YoungDiagram} {i m : ℕ} (h : ∀ c, (i, c) ∈ σ ↔ c < m) :
    σ.rowLen i = m := by
  apply le_antisymm
  · by_contra hlt
    push_neg at hlt
    exact lt_irrefl m ((h m).1 (mem_iff_lt_rowLen.2 hlt))
  · by_contra hlt
    push_neg at hlt
    exact lt_irrefl _ (mem_iff_lt_rowLen.1 ((h _).2 hlt))

/-- A column length determined by the cells of the column. -/
private theorem colLen_eq_of {σ : YoungDiagram} {j m : ℕ} (h : ∀ i, (i, j) ∈ σ ↔ i < m) :
    σ.colLen j = m := by
  apply le_antisymm
  · by_contra hlt
    push_neg at hlt
    exact lt_irrefl m ((h m).1 (mem_iff_lt_colLen.2 hlt))
  · by_contra hlt
    push_neg at hlt
    exact lt_irrefl _ (mem_iff_lt_colLen.1 ((h _).2 hlt))

/-- Removing a corner `c` of `λ` (neither `(c.1 + 1, c.2)` nor `(c.1, c.2 + 1)` is in `λ`) gives a
Young diagram. -/
private theorem exists_erase_corner (lam : YoungDiagram) (c : ℕ × ℕ) (h1 : (c.1 + 1, c.2) ∉ lam)
    (h2 : (c.1, c.2 + 1) ∉ lam) : ∃ ρ : YoungDiagram, ∀ x, x ∈ ρ ↔ x ≠ c ∧ x ∈ lam := by
  refine ⟨⟨lam.cells.erase c, ?_⟩, fun x => Finset.mem_erase⟩
  intro y x hxy hy
  simp only [Finset.mem_coe, Finset.mem_erase] at hy ⊢
  refine ⟨fun hxc => ?_, lam.isLowerSet hxy hy.2⟩
  rw [← hxc] at h1 h2
  obtain ⟨hx1, hx2⟩ := Prod.le_def.1 hxy
  have hy' : (y.1, y.2) ∈ lam := hy.2
  rcases Nat.lt_or_ge x.1 y.1 with h | h
  · exact h1 (lam.up_left_mem (by omega) hx2 hy')
  · have hy1 : y.1 = x.1 := le_antisymm h hx1
    rcases Nat.lt_or_ge x.2 y.2 with h' | h'
    · exact h2 (lam.up_left_mem hy1.ge (by omega) hy')
    · exact hy.1 (Prod.ext hy1 (le_antisymm h' hx2) |>.trans hxc)

/-- `a + b α ≠ 0` in `ℚ(α)` for natural numbers `a`, `b`, not both `0`. -/
private theorem natCast_add_mul_X_ne_zero' (a b : ℕ) (h : a ≠ 0 ∨ b ≠ 0) :
    ((a : RatFunc ℚ) + (b : RatFunc ℚ) * RatFunc.X) ≠ 0 := by
  have e : ((a : RatFunc ℚ) + (b : RatFunc ℚ) * RatFunc.X) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ)
        ((a : Polynomial ℚ) + (b : Polynomial ℚ) * Polynomial.X) := by
    simp [RatFunc.algebraMap_X]
  rw [e]
  intro h0
  have h1 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).1 h0
  have c0 := congrArg (Polynomial.coeff · 0) h1
  have c1 := congrArg (Polynomial.coeff · 1) h1
  simp at c0 c1
  omega

/-- `b_σ(s) ≠ 0` in `ℚ(α)`. -/
private theorem jackBox_ne_zero (σ : YoungDiagram) (s : ℕ × ℕ) : jackBox jackAlpha σ s ≠ 0 := by
  unfold jackBox
  split_ifs
  · refine div_ne_zero ?_ ?_
    · have h := natCast_add_mul_X_ne_zero' (σ.leg s + 1) (σ.arm s) (Or.inl (Nat.succ_ne_zero _))
      unfold jackLower
      push_cast at h
      exact h
    · have h := natCast_add_mul_X_ne_zero' (σ.leg s) (σ.arm s + 1) (Or.inr (Nat.succ_ne_zero _))
      unfold jackUpper
      push_cast at h
      exact h
  · exact one_ne_zero

/-- `b_σ(s)` depends only on the arm and the leg of `s ∈ σ`. -/
private theorem jackBox_congr {σ τ : YoungDiagram} {s s' : ℕ × ℕ} (hs : s ∈ σ) (hs' : s' ∈ τ)
    (ha : σ.arm s = τ.arm s') (hl : σ.leg s = τ.leg s') :
    jackBox jackAlpha σ s = jackBox jackAlpha τ s' := by
  unfold jackBox jackLower jackUpper
  rw [if_pos ((mem_cells _).2 hs), if_pos ((mem_cells _).2 hs'), ha, hl]

/-- `C_{τ/σ} - R_{τ/σ}` for a skew shape `τ/σ` in one column `j`, in the rows `p ≤ i < q`, with
`q = τ'_j`: the cells `(i, j)` with `i < p`. -/
private theorem colNotRow_oneCol {σ τ : YoungDiagram} {j p q : ℕ} (hpq : p < q)
    (hq : τ.colLen j = q) (hskew : ∀ i c, (i, c) ∈ τ ∧ (i, c) ∉ σ ↔ c = j ∧ p ≤ i ∧ i < q) :
    colNotRow σ τ = (Finset.range p).image fun i => (i, j) := by
  ext ⟨i, c⟩
  simp only [colNotRow, Finset.mem_filter, mem_cells, Finset.mem_image, Finset.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hic, ⟨⟨x1, x2⟩, hx, hxs, hx2⟩, hno⟩
    obtain ⟨hx2j, -, -⟩ := (hskew x1 x2).1 ⟨hx, hxs⟩
    have hcj : c = j := hx2.symm.trans hx2j
    refine ⟨i, ?_, rfl, hcj.symm⟩
    by_contra hip
    push_neg at hip
    have hiq : i < q := hq ▸ mem_iff_lt_colLen.1 (hcj ▸ hic)
    obtain ⟨h1, h2⟩ := (hskew i j).2 ⟨rfl, hip, hiq⟩
    exact hno ⟨(i, j), h1, h2, rfl⟩
  · rintro ⟨i', hi', rfl, rfl⟩
    obtain ⟨h1, h2⟩ := (hskew p j).2 ⟨rfl, le_rfl, hpq⟩
    refine ⟨mem_iff_lt_colLen.2 (by omega), ⟨(p, j), h1, h2, rfl⟩, ?_⟩
    rintro ⟨⟨x1, x2⟩, hx, hxs, hx1⟩
    obtain ⟨-, h3, -⟩ := (hskew x1 x2).1 ⟨hx, hxs⟩
    simp only at hx1
    omega

/-- The cells of `(1^h)`. -/
private theorem mem_rect_one (h i c : ℕ) : (i, c) ∈ rect 1 h ↔ c = 0 ∧ i < h := by
  rw [mem_iff_lt_rowLen, rowLen_rect]
  split_ifs with hi <;> omega

/-! ### The two vanishing results -/

/-- If `λ/μ` is neither a vertical `(k+2)`-strip nor a skew shape of `k + 2` boxes with one row of
two boxes and the other rows of at most one box, then `g^P_T = 0`. -/
theorem gP_eq_zero (μ lam : YoungDiagram) (k : ℕ) (hv : lam ∉ vStrips μ (k + 2))
    (hd : ¬ (KTT.OneDoubleRow μ lam ∧ lam.size = μ.size + (k + 2))) : gP k μ lam = 0 := by
  unfold gP
  rw [if_neg hv, sub_zero]
  refine Finset.sum_eq_zero fun ρ hρ => if_neg fun hl => ?_
  obtain ⟨hρs, hμρ, hρr⟩ := mem_vStrips_iff.1 hρ
  obtain ⟨hls, hρl, hlr⟩ := mem_vStrips_iff.1 hl
  have hμl : μ ≤ lam := hμρ.trans hρl
  have hsize : lam.size = μ.size + (k + 2) := by omega
  by_cases h : ∀ i, lam.rowLen i ≤ μ.rowLen i + 1
  · exact hv (mem_vStrips_iff.2 ⟨hsize, hμl, h⟩)
  · push_neg at h
    obtain ⟨r, hr⟩ := h
    refine hd ⟨⟨hμl, r, ?_, fun r' hr' => ?_⟩, hsize⟩
    · have := hlr r
      have := hρr r
      omega
    · -- two rows `r ≠ r'` that grow from `ρ` to `λ` give two boxes of `λ/ρ`
      by_contra hc
      push_neg at hc
      have h1 : ρ.rowLen r < lam.rowLen r := by have := hρr r; omega
      have h2 : ρ.rowLen r' < lam.rowLen r' := by have := hρr r'; omega
      have hcard : (lam.cells \ ρ.cells).card = 1 := by
        rw [Finset.card_sdiff_of_subset (cells_subset_iff.2 hρl)]
        unfold size at hls
        omega
      obtain ⟨d, hd⟩ := Finset.card_eq_one.1 hcard
      have m1 : (r, ρ.rowLen r) ∈ lam.cells \ ρ.cells :=
        Finset.mem_sdiff.2 ⟨mem_iff_lt_rowLen.2 h1, fun h => lt_irrefl _ (mem_iff_lt_rowLen.1 h)⟩
      have m2 : (r', ρ.rowLen r') ∈ lam.cells \ ρ.cells :=
        Finset.mem_sdiff.2 ⟨mem_iff_lt_rowLen.2 h2, fun h => lt_irrefl _ (mem_iff_lt_rowLen.1 h)⟩
      rw [hd, Finset.mem_singleton] at m1 m2
      exact hr' (congrArg Prod.fst (m2.trans m1.symm))

/-- **The vertical strips in one column**: if `λ/μ` is a vertical `(k+2)`-strip whose boxes lie in
one column, then `g^P_T = 0`. -/
theorem gP_oneCol (μ lam : YoungDiagram) (k : ℕ) (hv : lam ∈ vStrips μ (k + 2))
    (hc : (KTT.stripCols μ lam).card = 1) : gP k μ lam = 0 := by
  obtain ⟨hsz, hμl, hrow⟩ := mem_vStrips_iff.1 hv
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hc
  have hcol : ∀ i c, (i, c) ∈ lam → (i, c) ∉ μ → c = j := by
    intro i c h1 h2
    have : c ∈ KTT.stripCols μ lam :=
      Finset.mem_image.2 ⟨(i, c), Finset.mem_sdiff.2 ⟨h1, h2⟩, rfl⟩
    rw [hj] at this
    exact Finset.mem_singleton.1 this
  -- the cells of `λ/μ`: `(i, j)` with `μ'_j ≤ i < λ'_j`, and `λ'_j = μ'_j + k + 2`
  have hskewL : ∀ i c, (i, c) ∈ lam ∧ (i, c) ∉ μ ↔ c = j ∧ μ.colLen j ≤ i ∧ i < lam.colLen j := by
    intro i c
    constructor
    · rintro ⟨h1, h2⟩
      obtain rfl := hcol i c h1 h2
      refine ⟨rfl, ?_, mem_iff_lt_colLen.1 h1⟩
      by_contra h
      push_neg at h
      exact h2 (mem_iff_lt_colLen.2 h)
    · rintro ⟨rfl, h1, h2⟩
      exact ⟨mem_iff_lt_colLen.2 h2, fun h => by have := mem_iff_lt_colLen.1 h; omega⟩
  have hLa : lam.colLen j = μ.colLen j + (k + 1) + 1 := by
    have e :
        lam.cells \ μ.cells = (Finset.Ico (μ.colLen j) (lam.colLen j)).image fun i => (i, j) := by
      ext ⟨i, c⟩
      simp only [Finset.mem_sdiff, mem_cells, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
      rw [hskewL]
      constructor
      · rintro ⟨rfl, h1, h2⟩
        exact ⟨i, ⟨h1, h2⟩, rfl, rfl⟩
      · rintro ⟨i', ⟨h1, h2⟩, rfl, rfl⟩
        exact ⟨rfl, h1, h2⟩
    have hcard := Finset.card_sdiff_of_subset (cells_subset_iff.2 hμl)
    rw [e, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), Nat.card_Ico] at hcard
    unfold size at hsz
    omega
  -- `ρ₀ = λ` without the box `(n, j)`, `n = μ'_j + k + 1`
  have hc1 : (μ.colLen j + (k + 1) + 1, j) ∉ lam := fun h => by
    have := mem_iff_lt_colLen.1 h
    omega
  have hc2 : (μ.colLen j + (k + 1), j + 1) ∉ lam := fun h => by
    have hnm : (μ.colLen j + (k + 1), j + 1) ∉ μ := fun h' => by
      have := mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.le_succ j) h')
      omega
    have := hcol _ _ h hnm
    omega
  obtain ⟨ρ₀, hmem0⟩ := exists_erase_corner lam (μ.colLen j + (k + 1), j) hc1 hc2
  have hnl : (μ.colLen j + (k + 1), j) ∈ lam := mem_iff_lt_colLen.2 (by omega)
  have hρ₀le : ρ₀ ≤ lam := fun x hx => ((hmem0 x).1 hx).2
  have hμρ₀ : μ ≤ ρ₀ := fun x hx => (hmem0 x).2 ⟨fun he => by
    have hx' : (μ.colLen j + (k + 1), j) ∈ μ := he ▸ hx
    have := mem_iff_lt_colLen.1 hx'
    omega, hμl hx⟩
  have hcells0 : ρ₀.cells = lam.cells.erase (μ.colLen j + (k + 1), j) := by
    ext x
    rw [mem_cells, hmem0, Finset.mem_erase, mem_cells]
  have hsz0 : ρ₀.size = lam.size - 1 := by
    unfold size
    rw [hcells0, Finset.card_erase_of_mem ((mem_cells _).2 hnl)]
  have hρ₀mem : ρ₀ ∈ vStrips μ (k + 1) :=
    mem_vStrips_iff.2 ⟨by omega, hμρ₀, fun i => (rowLen_mono hρ₀le i).trans (hrow i)⟩
  have hlρ₀ : lam ∈ vStrips ρ₀ 1 :=
    mem_vStrips_iff.2 ⟨by omega, hρ₀le, fun i => (hrow i).trans (by
      have := rowLen_mono hμρ₀ i
      omega)⟩
  -- `ρ₀` is the only `ρ`: the box of `λ/ρ` is a box `(i, j)` of `λ/μ`, and `(n, j) ∉ ρ`
  have huniq : ∀ ρ ∈ vStrips μ (k + 1), lam ∈ vStrips ρ 1 → ρ = ρ₀ := by
    intro ρ hρ hl
    obtain ⟨hρs, hμρ, -⟩ := mem_vStrips_iff.1 hρ
    obtain ⟨hls, hρl, -⟩ := mem_vStrips_iff.1 hl
    have hcard : (lam.cells \ ρ.cells).card = 1 := by
      rw [Finset.card_sdiff_of_subset (cells_subset_iff.2 hρl)]
      unfold size at hls
      omega
    obtain ⟨⟨d1, d2⟩, hd⟩ := Finset.card_eq_one.1 hcard
    obtain ⟨hd1, hd2⟩ := Finset.mem_sdiff.1 (hd ▸ Finset.mem_singleton_self (d1, d2))
    obtain ⟨hd2j, hda, hdL⟩ := (hskewL d1 d2).1 ⟨hd1, fun h => hd2 (hμρ h)⟩
    have hnρ : (μ.colLen j + (k + 1), j) ∉ ρ := fun h =>
      hd2 (ρ.up_left_mem (by omega) (le_of_eq hd2j) h)
    apply YoungDiagram.ext
    refine Finset.eq_of_subset_of_card_le
      (fun x hx => (hmem0 x).2 ⟨fun he => hnρ (he ▸ hx), hρl hx⟩) ?_
    show ρ₀.size ≤ ρ.size
    omega
  -- the sets `C - R` of the three skew shapes and of `(1^{k+2})/(1^{k+1})`
  have hρ₀col : ρ₀.colLen j = μ.colLen j + (k + 1) := colLen_eq_of fun i => by
    rw [hmem0, mem_iff_lt_colLen]
    constructor
    · rintro ⟨hne, h⟩
      by_contra h'
      exact hne (by rw [Prod.mk.injEq]; omega)
    · intro h
      exact ⟨fun he => by rw [Prod.mk.injEq] at he; omega, by omega⟩
  have hskew0 : ∀ i c, (i, c) ∈ ρ₀ ∧ (i, c) ∉ μ ↔
      c = j ∧ μ.colLen j ≤ i ∧ i < μ.colLen j + (k + 1) := by
    intro i c
    rw [hmem0]
    constructor
    · rintro ⟨⟨hne, hl⟩, hm⟩
      obtain ⟨hcj, h1, h2⟩ := (hskewL i c).1 ⟨hl, hm⟩
      refine ⟨hcj, h1, ?_⟩
      by_contra h'
      exact hne (by rw [Prod.mk.injEq]; omega)
    · rintro ⟨hcj, h1, h2⟩
      obtain ⟨hl, hm⟩ := (hskewL i c).2 ⟨hcj, h1, by omega⟩
      exact ⟨⟨fun he => by rw [Prod.mk.injEq] at he; omega, hl⟩, hm⟩
  have hskew1 : ∀ i c, (i, c) ∈ lam ∧ (i, c) ∉ ρ₀ ↔
      c = j ∧ μ.colLen j + (k + 1) ≤ i ∧ i < μ.colLen j + (k + 1) + 1 := by
    intro i c
    rw [hmem0]
    constructor
    · rintro ⟨hl, hn⟩
      have he : (i, c) = (μ.colLen j + (k + 1), j) := by
        by_contra hne
        exact hn ⟨hne, hl⟩
      rw [Prod.mk.injEq] at he
      omega
    · rintro ⟨hcj, h1, h2⟩
      have hi : i = μ.colLen j + (k + 1) := by omega
      rw [hi, hcj]
      exact ⟨hnl, fun h => h.1 rfl⟩
  have hskewR : ∀ i c, (i, c) ∈ rect 1 (k + 2) ∧ (i, c) ∉ rect 1 (k + 1) ↔
      c = 0 ∧ k + 1 ≤ i ∧ i < k + 2 := by
    intro i c
    rw [mem_rect_one, mem_rect_one]
    omega
  have hcolR : ∀ h, (rect 1 h).colLen 0 = h := fun h => colLen_eq_of fun i => by
    rw [mem_rect_one]
    simp
  have eA : colNotRow μ lam = (Finset.range (μ.colLen j)).image fun i => (i, j) :=
    colNotRow_oneCol (q := μ.colLen j + (k + 1) + 1) (by omega) hLa
      (fun i c => by rw [hskewL, hLa])
  have eA0 : colNotRow μ ρ₀ = (Finset.range (μ.colLen j)).image fun i => (i, j) :=
    colNotRow_oneCol (by omega) hρ₀col hskew0
  have eB : colNotRow ρ₀ lam = (Finset.range (μ.colLen j + (k + 1))).image fun i => (i, j) :=
    colNotRow_oneCol (by omega) hLa hskew1
  have eR : colNotRow (rect 1 (k + 1)) (rect 1 (k + 2)) = (Finset.range (k + 1)).image
      fun i => (i, 0) :=
    colNotRow_oneCol (by omega) (hcolR (k + 2)) hskewR
  -- the rows `i < μ'_j`: the factors of `ρ₀` cancel
  have hA : ∀ i ∈ Finset.range (μ.colLen j),
      jackBox jackAlpha ρ₀ (i, j) / jackBox jackAlpha μ (i, j) *
          (jackBox jackAlpha lam (i, j) / jackBox jackAlpha ρ₀ (i, j)) =
        jackBox jackAlpha lam (i, j) / jackBox jackAlpha μ (i, j) := by
    intro i _
    rw [div_mul_div_comm, mul_comm (jackBox jackAlpha ρ₀ (i, j)),
      mul_div_mul_right _ _ (jackBox_ne_zero ρ₀ (i, j))]
  -- the rows `μ'_j + x`, `x ≤ k`: arm `0`, legs `k + 1 - x` and `k - x`, as in `c_k`
  have hB : ∀ x ∈ Finset.range (k + 1),
      jackBox jackAlpha lam (μ.colLen j + x, j) / jackBox jackAlpha ρ₀ (μ.colLen j + x, j) =
        jackBox jackAlpha (rect 1 (k + 2)) (x, 0) / jackBox jackAlpha (rect 1 (k + 1)) (x, 0) := by
    intro x hx
    rw [Finset.mem_range] at hx
    have hxl : (μ.colLen j + x, j) ∈ lam := mem_iff_lt_colLen.2 (by omega)
    have hx0 : (μ.colLen j + x, j) ∈ ρ₀ :=
      (hmem0 _).2 ⟨fun he => by rw [Prod.mk.injEq] at he; omega, hxl⟩
    have hrl : lam.rowLen (μ.colLen j + x) = j + 1 := by
      have h1 := mem_iff_lt_rowLen.1 hxl
      have h2 : ¬ j < μ.rowLen (μ.colLen j + x) := fun h => by
        have := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 h)
        omega
      have := hrow (μ.colLen j + x)
      omega
    have hr0 : ρ₀.rowLen (μ.colLen j + x) = j + 1 := by
      rw [← hrl]
      refine rowLen_eq_of fun c => ?_
      rw [hmem0, mem_iff_lt_rowLen]
      exact ⟨And.right, fun h => ⟨fun he => by rw [Prod.mk.injEq] at he; omega, h⟩⟩
    congr 1
    · refine jackBox_congr hxl ((mem_rect_one _ _ _).2 ⟨rfl, by omega⟩) ?_ ?_
      · simp only [YoungDiagram.arm, hrl, rowLen_rect, if_pos (show x < k + 2 by omega)]
        omega
      · simp only [YoungDiagram.leg, hLa, hcolR]
        omega
    · refine jackBox_congr hx0 ((mem_rect_one _ _ _).2 ⟨rfl, by omega⟩) ?_ ?_
      · simp only [YoungDiagram.arm, hr0, rowLen_rect, if_pos hx]
        omega
      · simp only [YoungDiagram.leg, hρ₀col, hcolR]
        omega
  have key : jackVPieriCoeff jackAlpha μ ρ₀ * jackVPieriCoeff jackAlpha ρ₀ lam =
      cK k * jackVPieriCoeff jackAlpha μ lam := by
    unfold cK jackVPieriCoeff
    rw [eA, eA0, eB, eR, Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).1),
      Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).1),
      Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).1),
      Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).1),
      Finset.prod_range_add, ← mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_congr rfl hA,
      Finset.prod_congr rfl hB, mul_comm]
  unfold gP
  rw [if_pos hv, Finset.sum_eq_single_of_mem ρ₀ hρ₀mem
    (fun ρ hρ hne => if_neg fun hl => hne (huniq ρ hρ hl)), if_pos hlρ₀, key, sub_self]

end Hook21

end UnionCorr

end
