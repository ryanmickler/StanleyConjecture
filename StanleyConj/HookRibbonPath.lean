import StanleyConj.HookRibbonStrip

/-!
# The product of the two Pieri coefficients along one intermediate diagram

Let `ν ⊆ ρ ⊆ λ` with `ρ/ν` a vertical strip and `λ/ρ` a horizontal strip. Write `b_σ(i, c)` for
the ratio of the lower to the upper Macdonald hook of the cell `(i, c)` of `σ`, and `1` for a cell
outside `σ` (Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed. (1995), VI (6.20),
p. 339). The product of the two Pieri coefficients
`ψ'_{ρ/ν} φ_{λ/ρ}` (VI (6.24)(iv) and (i), pp. 340–341) is a product of such ratios over the three
diagrams. We prove (`vPieriCoeff_mul_hPieriCoeff`)

`ψ'_{ρ/ν} φ_{λ/ρ} = K · ∏_{b ∈ I} (∏_e b_λ(e, ν_b) / ∏_e b_ν(b, λ_e - 1))
  · ∏_{b ∈ I, j ∈ J} b_ρ(b, ν_j) / b_ρ(j, ν_b)`.

Here `I` is the set of top rows `b` whose cell `(b, ν_b)` is not in `ρ` (`skip`), `J` is the set
of the other top rows (`kept`), `e` runs over the bottom rows, and `K` (`pathBase`) does not
depend on `ρ`.

**Proof.** The factors are collected column by column. Two shifts of cells cancel the ratios of
`ρ` outside the listed positions.
* In a column `c` linked to the column on its left, `b_ρ(i, c) = b_ν(i, c - 1)` for every row `i`
  that meets `ρ/ν`.
* In a column `c` that meets `λ/ρ`, `b_ρ(i, c) = b_λ(i + 1, c)` for every active row `i` that is not
  a top row.

The products then telescope over each component. This replaces the common denominator and the
residue argument of §3 of Codex's `bdd_hook_ribbons.md` (12 December 2026, `52e4bc7`). The
argument here was found by Claude on 23 December 2026. It is ours and unpublished.
-/

open YoungDiagram Finset UnionCorr.Hook21Mac

noncomputable section

namespace SymFun.HookRibbon

/-- The ratio `b_σ(i, c)` of the lower to the upper hook, and `1` outside `σ`. -/
def bx (σ : YoungDiagram) (i c : ℕ) : QQt := macBox σ (i, c)

/-- The ratios are nonzero. -/
theorem bx_ne (σ : YoungDiagram) (i c : ℕ) : bx σ i c ≠ 0 := MacDual.macBox_ne_zero _ _

/-- The value of `b_σ(i, c)` at a cell of `σ`, in terms of the row and the column length. -/
theorem bx_of_lt {σ : YoungDiagram} {i c : ℕ} (h : c < σ.rowLen i) :
    bx σ i c = MacDual.bN (σ.rowLen i - c - 1) (σ.colLen c - i - 1) := by
  rw [bx, MacDual.macBox_eq (mem_iff_lt_rowLen.mpr h)]
  rfl

/-- The value of `b_σ(i, c)` outside `σ` is one. -/
theorem bx_of_le {σ : YoungDiagram} {i c : ℕ} (h : σ.rowLen i ≤ c) : bx σ i c = 1 :=
  MacDual.macBox_of_not_mem fun hm => (mem_iff_lt_rowLen.mp hm).not_ge h

/-- Two diagrams have the same ratio at cells with equal arms and equal legs. The hypotheses
compare the lengths of the two rows and of the two columns after a translation. -/
theorem bx_congr {σ τ : YoungDiagram} {i c j d : ℕ}
    (hr : σ.rowLen i + d = τ.rowLen j + c) (hc : σ.colLen c + j = τ.colLen d + i) :
    bx σ i c = bx τ j d := by
  by_cases h : c < σ.rowLen i
  · rw [bx_of_lt h, bx_of_lt (show d < τ.rowLen j by omega)]
    congr 1 <;> omega
  · rw [bx_of_le (not_lt.mp h), bx_of_le (by omega)]

variable {ν ρ lam : YoungDiagram}

variable (ν ρ lam) in
/-- The top rows whose first cell is not in the intermediate diagram. -/
def skip : Finset ℕ := (tops ν lam).filter fun i => ρ.rowLen i = ν.rowLen i

variable (ν ρ lam) in
/-- The top rows whose first cell is in the intermediate diagram. -/
def kept : Finset ℕ := (tops ν lam).filter fun i => ¬ ρ.rowLen i = ν.rowLen i

/-- The top rows are split by the intermediate diagram. -/
theorem tops_eq (ν ρ lam : YoungDiagram) : tops ν lam = skip ν ρ lam ∪ kept ν ρ lam :=
  (filter_union_filter_not_eq _ _).symm

/-- Skipped top rows are top rows. -/
theorem skip_subset (ν ρ lam : YoungDiagram) : skip ν ρ lam ⊆ tops ν lam := filter_subset _ _

/-- The two sets of top rows are disjoint. -/
theorem disjoint_skip_kept (ν ρ lam : YoungDiagram) :
    Disjoint (skip ν ρ lam) (kept ν ρ lam) := disjoint_filter_filter_not _ _ _

namespace Mid

/-- The rows of `ρ` are at least as long as those of `ν`. -/
theorem row_left (h : Mid ν ρ lam) (i : ℕ) : ν.rowLen i ≤ ρ.rowLen i := rowLen_mono_diagram h.le_left i

/-- The rows of `λ` are at least as long as those of `ρ`. -/
theorem row_right (h : Mid ν ρ lam) (i : ℕ) : ρ.rowLen i ≤ lam.rowLen i :=
  rowLen_mono_diagram h.le_right i

/-- The columns of `ρ` are at least as high as those of `ν`. -/
theorem col_left (h : Mid ν ρ lam) (c : ℕ) : ν.colLen c ≤ ρ.colLen c :=
  MacDual.colLen_le_of_le h.le_left c

/-- The columns of `λ` are at least as high as those of `ρ`. -/
theorem col_right (h : Mid ν ρ lam) (c : ℕ) : ρ.colLen c ≤ lam.colLen c :=
  MacDual.colLen_le_of_le h.le_right c

/-- A horizontal strip adds at most one cell to a column. -/
theorem col_horiz (h : Mid ν ρ lam) (c : ℕ) : lam.colLen c ≤ ρ.colLen c + 1 :=
  MacDual.colLen_le_succ_of_hstrip h.horiz c

/-- The transposed vertical strip condition. -/
theorem col_vert (h : Mid ν ρ lam) (c : ℕ) : ρ.colLen (c + 1) ≤ ν.colLen c := by
  by_contra! hc
  have h1 := (lt_col_iff_lt_row ρ (ν.colLen c) (c + 1)).mp hc
  have h2 := mt (lt_col_iff_lt_row ν (ν.colLen c) c).mpr (lt_irrefl _)
  have := h.vert (ν.colLen c)
  omega

/-- The endpoints of a double Pieri path satisfy the ribbon condition. -/
theorem rib (h : Mid ν ρ lam) : Rib ν lam :=
  ⟨h.le_left.trans h.le_right, fun i => (h.horiz i).trans (h.vert i)⟩

/-- At an inner row the vertical strip adds a cell, and the row above has the same length in `λ` as
this row in `ρ`. -/
theorem of_inner (h : Mid ν ρ lam) {i : ℕ} (hi : i ∈ inner ν lam) :
    ρ.rowLen i = ν.rowLen i + 1 ∧ lam.rowLen (i + 1) = ν.rowLen i + 1 := by
  have h1 := (mem_inner.mp hi).2
  have h2 := h.horiz i
  have h3 := h.vert i
  omega

/-- At an inactive row the three diagrams agree. -/
theorem of_not_act (h : Mid ν ρ lam) {i : ℕ} (hi : i ∉ actRows ν lam) :
    ρ.rowLen i = ν.rowLen i ∧ lam.rowLen i = ν.rowLen i := by
  rw [mem_actRows] at hi
  have h1 := h.row_left i
  have h2 := h.row_right i
  omega

/-- At a kept top row the vertical strip adds the first cell. -/
theorem of_kept (h : Mid ν ρ lam) {i : ℕ} (hi : i ∈ kept ν ρ lam) :
    ρ.rowLen i = ν.rowLen i + 1 := by
  have h1 := (mem_filter.mp hi).2
  have h2 := h.row_left i
  have h3 := h.vert i
  omega

/-- At a skipped top row the vertical strip adds nothing. -/
theorem of_skip {i : ℕ} (hi : i ∈ skip ν ρ lam) : ρ.rowLen i = ν.rowLen i :=
  (mem_filter.mp hi).2

/-- At a linked column the horizontal strip adds one cell, and the column on the left has the same
height in `ν` as this column in `ρ`. -/
theorem of_link (h : Mid ν ρ lam) {c : ℕ} (hc : c ∈ linkCols ν lam) :
    lam.colLen c = ρ.colLen c + 1 ∧ ν.colLen (c - 1) = ρ.colLen c := by
  obtain ⟨h0, h1⟩ := mem_linkCols.mp hc
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h2 := h.col_vert d
  have h3 := h.col_horiz (d + 1)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h1 ⊢
  omega

/-- The column of the first cell of a skipped top row `b` has height `b` in `ρ`. -/
theorem col_of_skip (h : Mid ν ρ lam) {b : ℕ} (hb : b ∈ skip ν ρ lam) :
    ρ.colLen (ν.rowLen b) = b := by
  have h1 := colLen_first (mem_filter.mp hb).1
  have h2 := h.col_horiz (ν.rowLen b)
  have h3 := mt (lt_col_iff_lt_row ρ b (ν.rowLen b)).mp (by rw [of_skip hb]; exact lt_irrefl _)
  omega

/-- The column of the first cell of a kept top row `b` has height `b + 1` in `ρ`. -/
theorem col_of_kept (h : Mid ν ρ lam) {b : ℕ} (hb : b ∈ kept ν ρ lam) :
    ρ.colLen (ν.rowLen b) = b + 1 := by
  have h1 := colLen_first (mem_filter.mp hb).1
  have h2 := h.col_right (ν.rowLen b)
  have h3 := (lt_col_iff_lt_row ρ b (ν.rowLen b)).mpr (by rw [h.of_kept hb]; omega)
  omega

/-- At an inactive column the three diagrams agree. -/
theorem col_of_not_act (h : Mid ν ρ lam) {c : ℕ} (hc : c ∉ actCols ν lam) :
    ρ.colLen c = ν.colLen c ∧ lam.colLen c = ν.colLen c := by
  rw [mem_actCols] at hc
  have h1 := h.col_left c
  have h2 := h.col_right c
  omega

end Mid

/-! ### The two Pieri coefficients as products over a rectangle -/

/-- The factor of the vertical coefficient at the position `(i, c)`. -/
def vFac (ν ρ : YoungDiagram) (i c : ℕ) : QQt :=
  if ν.colLen c < ρ.colLen c ∧ ρ.rowLen i = ν.rowLen i then bx ρ i c / bx ν i c else 1

/-- The factor of the horizontal coefficient at the position `(i, c)`. -/
def hFac (ρ lam : YoungDiagram) (i c : ℕ) : QQt :=
  if ρ.colLen c < lam.colLen c then bx lam i c / bx ρ i c else 1

/-- A product over the cells of a diagram inside `λ`, as a product over the rectangle of `λ`, when
the factors outside the diagram are one. -/
theorem prod_cells_eq {σ : YoungDiagram} (hσ : σ ≤ lam) (f : ℕ → ℕ → QQt)
    (hf : ∀ i c, σ.rowLen i ≤ c → f i c = 1) :
    ∏ s ∈ σ.cells, f s.1 s.2 =
      ∏ c ∈ range (lam.rowLen 0), ∏ i ∈ range lam.length, f i c := by
  rw [← prod_product_right' (range lam.length) (range (lam.rowLen 0)) f]
  refine prod_subset (f := fun s : ℕ × ℕ => f s.1 s.2) ?_ ?_
  · rintro ⟨i, c⟩ h
    have h' := hσ h
    rw [mem_product, mem_range, mem_range]
    refine ⟨?_, (mem_iff_lt_rowLen.mp h').trans_le (lam.rowLen_anti _ _ (Nat.zero_le i))⟩
    exact (mem_iff_lt_colLen.mp h').trans_le (lam.colLen_anti _ _ (Nat.zero_le c))
  · rintro ⟨i, c⟩ - h
    exact hf i c (not_lt.mp fun hc => h ((mem_cells _).mpr (mem_iff_lt_rowLen.mpr hc)))

/-- The vertical Pieri coefficient as a product over the rectangle of `λ`. -/
theorem Mid.vPieriCoeff_eq (h : Mid ν ρ lam) :
    vPieriCoeff ν ρ = ∏ c ∈ range (lam.rowLen 0), ∏ i ∈ range lam.length, vFac ν ρ i c := by
  rw [macdonald1995_vi_eq_6_23_psi_prime_cell_form h.le_left h.vert, psiBox,
    ← prod_cells_eq h.le_right (vFac ν ρ)]
  · rw [show colNotRow ν ρ = ρ.cells.filter fun s =>
        ν.colLen s.2 < ρ.colLen s.2 ∧ ρ.rowLen s.1 = ν.rowLen s.1 from ?_, prod_filter]
    · rfl
    · ext ⟨i, c⟩
      rw [Jack613Aux.mem_colNotRow, mem_filter, mem_cells, mem_iff_lt_rowLen]
      have := h.row_left i
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      dsimp only
      omega
  · intro i c hc
    unfold vFac
    split_ifs with hs
    · rw [bx_of_le hc, bx_of_le (by omega), div_one]
    · rfl

/-- The horizontal Pieri coefficient as a product over the rectangle of `λ`. -/
theorem Mid.hPieriCoeff_eq (h : Mid ν ρ lam) :
    hPieriCoeff ρ lam = ∏ c ∈ range (lam.rowLen 0), ∏ i ∈ range lam.length, hFac ρ lam i c := by
  rw [hPieriCoeff, ← prod_cells_eq le_rfl (hFac ρ lam), prod_filter]
  · refine prod_congr rfl ?_
    rintro ⟨i, c⟩ -
    unfold hFac
    simp only [Jack613Aux.colMeets_iff]
    rfl
  · intro i c hc
    have := h.row_right i
    unfold hFac
    split_ifs
    · rw [bx_of_le hc, bx_of_le (by omega), div_one]
    · rfl

/-! ### The columns -/

/-- The part of a linked column `c` that does not depend on the intermediate diagram. -/
def linkFac (ν lam : YoungDiagram) (i c : ℕ) : QQt :=
  bx lam i c / if i ∈ actRows ν lam then bx ν i (c - 1) else bx ν i c

/-- The part of a first column `c` that does not depend on the intermediate diagram. -/
def firstFac (ν lam : YoungDiagram) (i c : ℕ) : QQt :=
  if i ∈ actRows ν lam then 1 else bx lam i c / bx ν i c

/-- The part of `ψ'_{ρ/ν} φ_{λ/ρ}` that does not depend on `ρ`. -/
def pathBase (ν lam : YoungDiagram) : QQt :=
  (∏ c ∈ linkCols ν lam, ∏ i ∈ range lam.length, linkFac ν lam i c) *
    ∏ c ∈ firstCols ν lam, ∏ i ∈ range lam.length, firstFac ν lam i c

/-- A product over the rows of `λ` of factors that are one outside a set of active rows. -/
private theorem prod_rows_ite {S : Finset ℕ} (hS : S ⊆ actRows ν lam) (f : ℕ → QQt) :
    ∏ i ∈ range lam.length, (if i ∈ S then f i else 1) = ∏ i ∈ S, f i := by
  rw [prod_ite_mem, inter_eq_right.mpr (hS.trans (filter_subset _ _))]

private theorem skip_sub : skip ν ρ lam ⊆ actRows ν lam :=
  (filter_subset _ _).trans (filter_subset _ _)

private theorem kept_sub : kept ν ρ lam ⊆ actRows ν lam :=
  (filter_subset _ _).trans (filter_subset _ _)

/-- **A linked column.** Only the skipped top rows give a factor that depends on `ρ`. -/
theorem Mid.link_column (h : Mid ν ρ lam) {c : ℕ} (hc : c ∈ linkCols ν lam) :
    ∏ i ∈ range lam.length, vFac ν ρ i c * hFac ρ lam i c =
      (∏ i ∈ range lam.length, linkFac ν lam i c) *
        ∏ i ∈ skip ν ρ lam, bx ν i (c - 1) / bx ν i c := by
  rw [← prod_rows_ite skip_sub, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  obtain ⟨h1, h2⟩ := h.of_link hc
  have h0 := (mem_linkCols.mp hc).1
  have hn := bx_ne ν i c
  have hn' := bx_ne ν i (c - 1)
  have hr := bx_ne ρ i c
  have hH : hFac ρ lam i c = bx lam i c / bx ρ i c := ite_eq_left (by omega)
  -- outside the rows of the vertical strip the ratio of `ρ` is replaced by that of `ν`
  have hout (hi : ρ.rowLen i = ν.rowLen i) :
      vFac ν ρ i c * hFac ρ lam i c = bx lam i c / bx ν i c := by
    rw [hH, vFac]
    split_ifs with hs
    · field_simp
    · have := h.col_left c
      rw [one_mul, bx_congr (σ := ρ) (τ := ν) (i := i) (j := i) (c := c) (d := c)
        (by omega) (by omega)]
  unfold linkFac
  by_cases ha : i ∈ actRows ν lam
  · rw [ite_eq_left ha]
    by_cases hs : i ∈ skip ν ρ lam
    · rw [ite_eq_left hs, hout (of_skip hs)]
      field_simp
    · rw [ite_eq_right hs, mul_one]
      have hR : ρ.rowLen i = ν.rowLen i + 1 := by
        rw [actRows_eq, tops_eq ν ρ lam, mem_union, mem_union] at ha
        rcases ha with (ha | ha) | ha
        · exact absurd ha hs
        · exact h.of_kept ha
        · exact (h.of_inner ha).1
      rw [vFac, ite_eq_right (by omega), one_mul, hH,
        bx_congr (σ := ρ) (τ := ν) (i := i) (j := i) (c := c) (d := c - 1) (by omega) (by omega)]
  · rw [ite_eq_right ha, ite_eq_right fun hs => ha (skip_sub hs), mul_one,
      hout (h.of_not_act ha).1]

/-- **The first column of a component whose first cell is in `ρ`.** -/
theorem Mid.kept_column (h : Mid ν ρ lam) {b : ℕ} (hb : b ∈ kept ν ρ lam) :
    ∏ i ∈ range lam.length, vFac ν ρ i (ν.rowLen b) * hFac ρ lam i (ν.rowLen b) =
      (∏ i ∈ range lam.length, firstFac ν lam i (ν.rowLen b)) *
        ∏ i ∈ skip ν ρ lam, bx ρ i (ν.rowLen b) / bx ν i (ν.rowLen b) := by
  rw [← prod_rows_ite skip_sub, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h1 := h.col_of_kept hb
  have h2 := colLen_first (mem_filter.mp hb).1
  have h3 := mt (lt_col_iff_lt_row ν b (ν.rowLen b)).mp (lt_irrefl _)
  have hH : hFac ρ lam i (ν.rowLen b) = 1 := ite_eq_right (by omega)
  rw [hH, mul_one, vFac, firstFac]
  by_cases ha : i ∈ actRows ν lam
  · rw [ite_eq_left ha, one_mul]
    by_cases hs : i ∈ skip ν ρ lam
    · rw [ite_eq_left hs, ite_eq_left ⟨by omega, of_skip hs⟩]
    · rw [ite_eq_right hs]
      have hR : ρ.rowLen i = ν.rowLen i + 1 := by
        rw [actRows_eq, tops_eq ν ρ lam, mem_union, mem_union] at ha
        rcases ha with (ha | ha) | ha
        · exact absurd ha hs
        · exact h.of_kept ha
        · exact (h.of_inner ha).1
      exact ite_eq_right (by omega)
  · obtain ⟨h4, h5⟩ := h.of_not_act ha
    rw [ite_eq_right ha, ite_eq_right fun hs => ha (skip_sub hs), mul_one,
      ite_eq_left ⟨by omega, h4⟩,
      bx_congr (σ := ρ) (τ := lam) (i := i) (j := i) (c := ν.rowLen b) (d := ν.rowLen b)
        (by omega) (by omega)]

/-- **The first column of a component whose first cell is not in `ρ`.** The ratios of `λ` at the
rows above inner rows cancel, and the bottom rows remain. -/
theorem Mid.skip_column (h : Mid ν ρ lam) {b : ℕ} (hb : b ∈ skip ν ρ lam) :
    ∏ i ∈ range lam.length, vFac ν ρ i (ν.rowLen b) * hFac ρ lam i (ν.rowLen b) =
      (∏ i ∈ range lam.length, firstFac ν lam i (ν.rowLen b)) *
        ((∏ e ∈ bots ν lam, bx lam e (ν.rowLen b)) *
          (∏ i ∈ skip ν ρ lam, (bx ν i (ν.rowLen b))⁻¹) *
          ∏ j ∈ kept ν ρ lam, (bx ρ j (ν.rowLen b))⁻¹) := by
  set c := ν.rowLen b with hcdef
  have h1 := h.col_of_skip hb
  have h2 := colLen_first (mem_filter.mp hb).1
  rw [← hcdef] at h1 h2
  have hact : ∏ i ∈ actRows ν lam, bx lam i c =
      (∏ e ∈ bots ν lam, bx lam e c) * ∏ i ∈ inner ν lam, bx lam (i + 1) c := by
    rw [actRows_eq_bots, prod_union disjoint_bots_inner_succ,
      prod_image (add_left_injective 1).injOn]
  have hin : ∏ i ∈ inner ν lam, bx lam (i + 1) c ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => bx_ne _ _ _
  have hbots : ∏ e ∈ bots ν lam, bx lam e c =
      (∏ i ∈ actRows ν lam, bx lam i c) * ∏ i ∈ inner ν lam, (bx lam (i + 1) c)⁻¹ := by
    rw [hact, prod_inv_distrib, mul_assoc, mul_inv_cancel₀ hin, mul_one]
  rw [hbots, ← prod_rows_ite (Subset.refl (actRows ν lam)),
    ← prod_rows_ite (S := inner ν lam) (filter_subset _ _), ← prod_rows_ite skip_sub,
    ← prod_rows_ite kept_sub, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hn := bx_ne ν i c
  have hr := bx_ne ρ i c
  have hH : hFac ρ lam i c = bx lam i c / bx ρ i c := ite_eq_left (by omega)
  have hout (hi : ρ.rowLen i = ν.rowLen i) :
      vFac ν ρ i c * hFac ρ lam i c = bx lam i c / bx ν i c := by
    rw [hH, vFac]
    split_ifs with hs
    · field_simp
    · have := h.col_left c
      rw [one_mul, bx_congr (σ := ρ) (τ := ν) (i := i) (j := i) (c := c) (d := c)
        (by omega) (by omega)]
  unfold firstFac
  by_cases ha : i ∈ actRows ν lam
  · rw [ite_eq_left ha, ite_eq_left ha, one_mul]
    by_cases hs : i ∈ skip ν ρ lam
    · have hk : i ∉ kept ν ρ lam := disjoint_left.mp (disjoint_skip_kept ν ρ lam) hs
      have hi : i ∉ inner ν lam := disjoint_left.mp disjoint_tops_inner (mem_filter.mp hs).1
      rw [ite_eq_left hs, ite_eq_right hk, ite_eq_right hi, hout (of_skip hs), mul_one, mul_one,
        div_eq_mul_inv]
    · rw [ite_eq_right hs, mul_one]
      have ha' := ha
      rw [actRows_eq, tops_eq ν ρ lam, mem_union, mem_union] at ha'
      rcases ha' with (ha' | ha') | ha'
      · exact absurd ha' hs
      · have hi : i ∉ inner ν lam := disjoint_left.mp disjoint_tops_inner (mem_filter.mp ha').1
        have hR := h.of_kept ha'
        rw [ite_eq_left ha', ite_eq_right hi, mul_one, vFac, ite_eq_right (by omega), one_mul, hH,
          div_eq_mul_inv]
      · have hk : i ∉ kept ν ρ lam := fun hk =>
          disjoint_left.mp disjoint_tops_inner (mem_filter.mp hk).1 ha'
        obtain ⟨hR, hR'⟩ := h.of_inner ha'
        rw [ite_eq_left ha', ite_eq_right hk, mul_one, vFac, ite_eq_right (by omega), one_mul, hH,
          div_eq_mul_inv,
          bx_congr (σ := ρ) (τ := lam) (i := i) (j := i + 1) (c := c) (d := c)
            (by omega) (by omega)]
  · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right fun hs => ha (skip_sub hs),
      ite_eq_right fun hs => ha (kept_sub hs),
      ite_eq_right (show i ∉ inner ν lam from fun hs => ha ((filter_subset _ _) hs)),
      hout (h.of_not_act ha).1]
    simp only [mul_one]

/-! ### The path formula -/

/-- **The product of the two Pieri coefficients along `ρ`.** The factor `pathBase ν λ` does not
depend on `ρ`. The other factors are the ratios at the positions given by two components, one of
them with its first cell outside `ρ`. -/
theorem Mid.vPieriCoeff_mul_hPieriCoeff (h : Mid ν ρ lam) :
    vPieriCoeff ν ρ * hPieriCoeff ρ lam =
      pathBase ν lam *
        ((∏ b ∈ skip ν ρ lam, ∏ e ∈ bots ν lam,
            bx lam e (ν.rowLen b) * (bx ν b (lam.rowLen e - 1))⁻¹) *
          ∏ b ∈ skip ν ρ lam, ∏ j ∈ kept ν ρ lam,
            (bx ρ j (ν.rowLen b))⁻¹ * bx ρ b (ν.rowLen j)) := by
  rw [h.vPieriCoeff_eq, h.hPieriCoeff_eq, ← prod_mul_distrib]
  simp_rw [← prod_mul_distrib]
  have hcols : ∏ c ∈ range (lam.rowLen 0), ∏ i ∈ range lam.length,
        vFac ν ρ i c * hFac ρ lam i c =
      ∏ c ∈ actCols ν lam, ∏ i ∈ range lam.length, vFac ν ρ i c * hFac ρ lam i c := by
    refine (prod_subset (filter_subset _ _) fun c _ hc => prod_eq_one fun i _ => ?_).symm
    obtain ⟨h1, h2⟩ := h.col_of_not_act hc
    rw [vFac, hFac, ite_eq_right (by omega), ite_eq_right (by omega), one_mul]
  have hinj : Set.InjOn ν.rowLen (skip ν ρ lam ∪ kept ν ρ lam : Finset ℕ) := by
    rw [← tops_eq]
    exact first_inj
  have hfirst (f : ℕ → QQt) : ∏ c ∈ firstCols ν lam, f c =
      (∏ b ∈ skip ν ρ lam, f (ν.rowLen b)) * ∏ b ∈ kept ν ρ lam, f (ν.rowLen b) := by
    rw [firstCols, tops_eq ν ρ lam, prod_image hinj, prod_union (disjoint_skip_kept ν ρ lam)]
  -- for a skipped row the ratios of `ν` in active columns leave those of the last columns
  have hrow (b : ℕ) :
      (∏ c ∈ linkCols ν lam, bx ν b (c - 1) / bx ν b c) * ∏ c ∈ firstCols ν lam, (bx ν b c)⁻¹ =
        ∏ e ∈ bots ν lam, (bx ν b (lam.rowLen e - 1))⁻¹ := by
    have hA := congrArg (fun S => ∏ c ∈ S, bx ν b c)
      ((actCols_eq (ν := ν) (lam := lam)).symm.trans actCols_eq_last)
    rw [prod_union disjoint_link_first, prod_union disjoint_last_link, prod_image link_inj,
      lastCols, prod_image last_inj] at hA
    rw [prod_div_distrib, prod_inv_distrib, prod_inv_distrib]
    have h1 : ∏ c ∈ linkCols ν lam, bx ν b c ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => bx_ne _ _ _
    have h2 : ∏ c ∈ firstCols ν lam, bx ν b c ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => bx_ne _ _ _
    have h3 : ∏ e ∈ bots ν lam, bx ν b (lam.rowLen e - 1) ≠ 0 :=
      prod_ne_zero_iff.mpr fun _ _ => bx_ne _ _ _
    field_simp
    linear_combination -hA
  rw [hcols, actCols_eq, prod_union disjoint_link_first, prod_congr rfl fun c hc => h.link_column hc,
    hfirst, prod_congr rfl fun b hb => h.skip_column hb,
    prod_congr rfl fun b hb => h.kept_column hb, pathBase, hfirst]
  simp only [prod_mul_distrib]
  have hrows := prod_congr (rfl : skip ν ρ lam = skip ν ρ lam) fun b _ => hrow b
  simp only [hfirst, prod_mul_distrib] at hrows
  rw [← hrows]
  rw [prod_comm (s := linkCols ν lam) (t := skip ν ρ lam),
    prod_comm (s := kept ν ρ lam) (t := skip ν ρ lam) (f := fun j b =>
      bx ρ b (ν.rowLen j) / bx ν b (ν.rowLen j)),
    prod_comm (s := skip ν ρ lam) (t := skip ν ρ lam) (f := fun b i => (bx ν i (ν.rowLen b))⁻¹)]
  simp only [div_eq_mul_inv, prod_mul_distrib]
  ring

end SymFun.HookRibbon
