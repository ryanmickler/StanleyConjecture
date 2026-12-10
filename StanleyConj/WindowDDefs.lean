import StanleyConj.WindowDBasic
import StanleyConj.Partition

/-!
# The quotients `P_μ`, `E(T)`, `F(T)` of §65.6 for pairs of Young diagrams

Definitions for the identity (D): for a pair `μ ≤ λ` of Young diagrams with skew diagram
`S = λ/μ`, the product `E(T) · F(T)` depends only on the translation class of `S`. Here `F(T)`
is the window factor of the smallest window `R` containing `S`, and `E(T)` is a product over the
boxes of `S` of values of the rational function `P_μ` made from the generators and relations of the
monomial ideal `I_μ`. The partition `ν` of the triple plays no role. (D) is proved in
`WindowDMain.lean`, with `WindowDBasic.lean`, `WindowDEval.lean`, `WindowDLemmaP.lean`,
`WindowDSteps.lean` and `WindowDSplit.lean`.

**Sources.**
* `stanley/hidden_structure_2/positivity_notes.md` (ours, §65 of 8 December 2026), §65.1, §65.2,
  §65.3 (the statement (D)) and §65.6 (its proof).
* R. Mickler, arXiv:2401.01582v3, Definition 2.4: the window factor `F^λ_{μ,R}`. `F(T)` is its
  value for the smallest window `R`, with the hooks written as linear forms in `ε₁`, `ε₂`; at
  `ε₁ = α`, `ε₂ = -1` they are the Jack hooks.

A box `(i, j)` lies in row `i` and column `j`, numbered from `0`; `μ.rowLen i` is the row
length `μ_i` and `μ.colLen j` the column length `μ'_j`.

* `skew μ λ` is the skew diagram `S = λ/μ`; `rowsOf S`, `colsOf S` are the rows and columns
  that meet `S`, and `window μ λ` is `R = (rows meeting S) × (columns meeting S)`.
* `gens μ`, `rels μ` are the degrees of the minimal generators of the monomial ideal `I_μ`
  and of the relations between consecutive generators; `P μ` is
  `P_μ(z) = ∏_g (d(g) - z) / ∏_r (d(r) - z)`, recorded by the points `d(g)` and `d(r)`.
* `E μ λ = ∏_{s ∈ S} lc_{d(s)}(P_μ)`.
* `F μ λ = ∏_{b ∈ μ, b ∉ R} h_μ(b)/h_λ(b)`, with the lower hook for the boxes whose row meets
  `R` and the upper hook for those whose column meets `R`. The lower hook `L` enters as `-L`,
  which gives the same quotient `L_μ(b)/L_λ(b)` and keeps the identities exact as multisets.
* `addCell`, `newRow`, `newCol` are the operations of the steps E1, E2 and E2ᵗ.
-/

namespace UnionCorr.Windowing

open Finset YoungDiagram

/-! ### Rows, columns and sums over the boxes of a diagram -/

/-- If the boxes of row `i` of `ρ` are exactly the `(i, j)` with `j < n`, then `ρ_i = n`. -/
lemma rowLen_eq_of_iff {ρ : YoungDiagram} {i n : ℕ} (h : ∀ j, (i, j) ∈ ρ ↔ j < n) :
    ρ.rowLen i = n := by
  apply le_antisymm
  · by_contra hc; push_neg at hc
    have := (h n).1 (mem_iff_lt_rowLen.2 hc); omega
  · by_contra hc; push_neg at hc
    have := mem_iff_lt_rowLen.1 ((h _).2 hc); omega

/-- If the boxes of column `j` of `ρ` are exactly the `(i, j)` with `i < n`, then `ρ'_j = n`. -/
lemma colLen_eq_of_iff {ρ : YoungDiagram} {j n : ℕ} (h : ∀ i, (i, j) ∈ ρ ↔ i < n) :
    ρ.colLen j = n := by
  apply le_antisymm
  · by_contra hc; push_neg at hc
    have := (h n).1 (mem_iff_lt_colLen.2 hc); omega
  · by_contra hc; push_neg at hc
    have := mem_iff_lt_colLen.1 ((h _).2 hc); omega

/-- For `μ ≤ λ`, every row length satisfies `μ_i ≤ λ_i`. -/
lemma rowLen_mono {μ lam : YoungDiagram} (h : μ ≤ lam) (i : ℕ) : μ.rowLen i ≤ lam.rowLen i := by
  by_contra hc; push_neg at hc
  have h1 : (i, lam.rowLen i) ∈ μ := mem_iff_lt_rowLen.2 hc
  have := mem_iff_lt_rowLen.1 (h h1); omega

/-- For `μ ≤ λ`, every column length satisfies `μ'_j ≤ λ'_j`. -/
lemma colLen_mono {μ lam : YoungDiagram} (h : μ ≤ lam) (j : ℕ) : μ.colLen j ≤ lam.colLen j := by
  by_contra hc; push_neg at hc
  have h1 : (lam.colLen j, j) ∈ μ := mem_iff_lt_colLen.2 hc
  have := mem_iff_lt_colLen.1 (h h1); omega

/-- A row `i ≥ μ'_0 = ℓ(μ)` of `μ` is empty: `μ_i = 0`. -/
lemma rowLen_eq_zero {μ : YoungDiagram} {i : ℕ} (h : μ.colLen 0 ≤ i) : μ.rowLen i = 0 := by
  by_contra hc
  have : (i, 0) ∈ μ := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hc)
  have := mem_iff_lt_colLen.1 this; omega

/-- The sum over the boxes of `μ`, row by row. -/
lemma sum_cells {M : Type*} [AddCommMonoid M] (μ : YoungDiagram) (f : ℕ × ℕ → M) {N : ℕ}
    (hN : μ.colLen 0 ≤ N) :
    ∑ b ∈ μ.cells, f b = ∑ i ∈ range N, ∑ j ∈ range (μ.rowLen i), f (i, j) := by
  apply sum_finset_product
  rintro ⟨i, j⟩
  simp only [mem_cells, mem_range]
  constructor
  · intro h
    refine ⟨?_, mem_iff_lt_rowLen.1 h⟩
    have : (i, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le _) h
    have := mem_iff_lt_colLen.1 this; omega
  · rintro ⟨-, h⟩; exact mem_iff_lt_rowLen.2 h

/-! ### The skew diagram and the window -/

/-- The skew diagram `S = λ/μ`: the boxes of `λ` that are not boxes of `μ`. -/
def skew (μ lam : YoungDiagram) : Finset (ℕ × ℕ) := lam.cells \ μ.cells

/-- The rows that meet a set of boxes. -/
def rowsOf (S : Finset (ℕ × ℕ)) : Finset ℕ := S.image Prod.fst

/-- The columns that meet a set of boxes. -/
def colsOf (S : Finset (ℕ × ℕ)) : Finset ℕ := S.image Prod.snd

/-- The window `R = (rows meeting S) × (columns meeting S)` of the pair `(μ, λ)`. -/
def window (μ lam : YoungDiagram) : Finset (ℕ × ℕ) :=
  rowsOf (skew μ lam) ×ˢ colsOf (skew μ lam)

/-- A box lies in `λ/μ` exactly when it lies in `λ` and not in `μ`. -/
lemma mem_skew {μ lam : YoungDiagram} {x : ℕ × ℕ} : x ∈ skew μ lam ↔ x ∈ lam ∧ x ∉ μ := by
  simp [skew]

/-- The box `(i, j)` lies in `λ/μ` exactly when `μ_i ≤ j < λ_i`. -/
lemma mem_skew_row {μ lam : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ skew μ lam ↔ μ.rowLen i ≤ j ∧ j < lam.rowLen i := by
  rw [mem_skew, mem_iff_lt_rowLen, mem_iff_lt_rowLen]; omega

lemma mem_skew_col {μ lam : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ skew μ lam ↔ μ.colLen j ≤ i ∧ i < lam.colLen j := by
  rw [mem_skew, mem_iff_lt_colLen, mem_iff_lt_colLen]; omega

/-- Row `i` meets `S` exactly when some box `(i, j)` lies in `S`. -/
lemma mem_rowsOf {S : Finset (ℕ × ℕ)} {i : ℕ} : i ∈ rowsOf S ↔ ∃ j, (i, j) ∈ S := by
  simp [rowsOf]

/-- Column `j` meets `S` exactly when some box `(i, j)` lies in `S`. -/
lemma mem_colsOf {S : Finset (ℕ × ℕ)} {j : ℕ} : j ∈ colsOf S ↔ ∃ i, (i, j) ∈ S := by
  simp [colsOf]

/-- Row `i` meets `λ/μ` exactly when `μ_i < λ_i`. -/
lemma mem_rowsOf_skew {μ lam : YoungDiagram} {i : ℕ} :
    i ∈ rowsOf (skew μ lam) ↔ μ.rowLen i < lam.rowLen i := by
  rw [mem_rowsOf]
  constructor
  · rintro ⟨j, hj⟩; rw [mem_skew_row] at hj; omega
  · intro h; exact ⟨μ.rowLen i, mem_skew_row.2 ⟨le_rfl, h⟩⟩

/-- Column `j` meets `λ/μ` exactly when `μ'_j < λ'_j`. -/
lemma mem_colsOf_skew {μ lam : YoungDiagram} {j : ℕ} :
    j ∈ colsOf (skew μ lam) ↔ μ.colLen j < lam.colLen j := by
  rw [mem_colsOf]
  constructor
  · rintro ⟨i, hi⟩; rw [mem_skew_col] at hi; omega
  · intro h; exact ⟨μ.colLen j, mem_skew_col.2 ⟨le_rfl, h⟩⟩

/-- For `μ ≤ λ`, a row `i` that does not meet `λ/μ` has `μ_i = λ_i`. -/
lemma rowLen_eq_of_not_mem_rowsOf {μ lam : YoungDiagram} (hle : μ ≤ lam) {i : ℕ}
    (h : i ∉ rowsOf (skew μ lam)) : μ.rowLen i = lam.rowLen i := by
  rw [mem_rowsOf_skew] at h; have := rowLen_mono hle i; omega

/-- For `μ ≤ λ`, a column `j` that does not meet `λ/μ` has `μ'_j = λ'_j`. -/
lemma colLen_eq_of_not_mem_colsOf {μ lam : YoungDiagram} (hle : μ ≤ lam) {j : ℕ}
    (h : j ∉ colsOf (skew μ lam)) : μ.colLen j = lam.colLen j := by
  rw [mem_colsOf_skew] at h; have := colLen_mono hle j; omega

/-- The sum over the boxes of `S` in the rows `< r`, row by row. -/
lemma sum_skew_rows {M : Type*} [AddCommMonoid M] (μ lam : YoungDiagram) (f : ℕ × ℕ → M)
    (r : ℕ) :
    ∑ s ∈ (skew μ lam).filter (fun s => s.1 < r), f s =
      ∑ i ∈ range r, ∑ j ∈ Ico (μ.rowLen i) (lam.rowLen i), f (i, j) := by
  apply sum_finset_product
  rintro ⟨i, j⟩
  simp only [mem_filter, mem_skew_row, mem_range, mem_Ico]
  tauto

/-- The sum over the boxes of `S` in the columns `< w`, column by column. -/
lemma sum_skew_cols {M : Type*} [AddCommMonoid M] (μ lam : YoungDiagram) (f : ℕ × ℕ → M)
    (w : ℕ) :
    ∑ s ∈ (skew μ lam).filter (fun s => s.2 < w), f s =
      ∑ j ∈ range w, ∑ i ∈ Ico (μ.colLen j) (lam.colLen j), f (i, j) := by
  apply sum_finset_product_right
  rintro ⟨i, j⟩
  simp only [mem_filter, mem_skew_col, mem_range, mem_Ico]
  tauto

/-! ### The ideal `I_μ`: generators and relations, and `P_μ` -/

/-- The rows `r ≤ ℓ(μ)` with `r = 0` or `μ_r < μ_{r-1}`. The minimal generators of the
monomial ideal `I_μ` are the monomials `x^{μ_r} y^r` for these rows (for `r = ℓ(μ) ≥ 1`
this is `y^{ℓ(μ)}`). -/
def genRows (μ : YoungDiagram) : Finset ℕ :=
  (range (μ.colLen 0 + 1)).filter (fun r => r = 0 ∨ μ.rowLen r < μ.rowLen (r - 1))

/-- The degrees `μ_r ε₁ + r ε₂` of the minimal generators `x^{μ_r} y^r` of `I_μ`. -/
def gens (μ : YoungDiagram) : Multiset LinForm :=
  (genRows μ).val.map (fun r => ((μ.rowLen r : ℤ), (r : ℤ)))

/-- The degrees of the relations of `I_μ`, one between each two consecutive generators
`x^p y^q`, `x^{p'} y^{q'}` (`q < q'`), of the degree of `x^p y^{q'}`. The relation is indexed
by the row `q' > 0` of the second generator; since no generator lies strictly between them,
`p = μ_{q'-1}`, and the degree is `μ_{q'-1} ε₁ + q' ε₂`. -/
def rels (μ : YoungDiagram) : Multiset LinForm :=
  ((genRows μ).filter (fun r => 0 < r)).val.map (fun r => ((μ.rowLen (r - 1) : ℤ), (r : ℤ)))

/-- `P_μ(z) = ∏_g (d(g) - z) / ∏_r (d(r) - z)` over the generators `g` and the relations
`r` of `I_μ`, recorded by the points `d(g)` (numerator) and `d(r)` (denominator); each
recorded point `p` stands for the factor `p - z`. -/
def P (μ : YoungDiagram) : Ratio := ⟨gens μ, rels μ⟩

/-- `E(T) = ∏_{s ∈ S} lc_{d(s)}(P_μ)`: for each box `s` of `S`, the products of the factors
`d(g) - d(s)` over the generators and of `d(r) - d(s)` over the relations, without the factors
that are `0`. -/
def E (μ lam : YoungDiagram) : Ratio := ∏ s ∈ skew μ lam, (P μ).lc (deg s)

/-! ### Hooks and the window factor `F(T)` -/

/-- The upper hook weight `U_ρ(b) = (a + 1) ε₁ - l ε₂`, with `a`, `l` the arm and leg of `b`
in `ρ`. -/
def hookU (ρ : YoungDiagram) (b : ℕ × ℕ) : LinForm := ((ρ.arm b : ℤ) + 1, -(ρ.leg b : ℤ))

/-- The lower hook weight `L_ρ(b) = a ε₁ - (l + 1) ε₂`, with `a`, `l` the arm and leg of `b`
in `ρ`. -/
def hookL (ρ : YoungDiagram) (b : ℕ × ℕ) : LinForm := ((ρ.arm b : ℤ), -((ρ.leg b : ℤ) + 1))

/-- The window factor `F(T) = ∏_{b ∈ μ, b ∉ R} h_μ(b)/h_λ(b)`: the lower hooks for the boxes
whose row meets `R`, the upper hooks for those whose column meets `R` (a box outside `R` has
at most one of the two). The lower hook enters as `-L`, which gives the same quotient. -/
def F (μ lam : YoungDiagram) : Ratio :=
  (∏ b ∈ μ.cells.filter (fun b => b ∉ window μ lam ∧ b.1 ∈ rowsOf (skew μ lam)),
      (⟨{-hookL μ b}, {-hookL lam b}⟩ : Ratio)) *
    ∏ b ∈ μ.cells.filter (fun b => b ∉ window μ lam ∧ b.2 ∈ colsOf (skew μ lam)),
      (⟨{hookU μ b}, {hookU lam b}⟩ : Ratio)

/-- The upper hook weight in terms of the row and column lengths:
`(ρ_i - j) ε₁ + (i + 1 - ρ'_j) ε₂` for the box `(i, j)`. -/
def hU (ρ : YoungDiagram) (b : ℕ × ℕ) : LinForm :=
  ((ρ.rowLen b.1 : ℤ) - b.2, (b.1 : ℤ) + 1 - ρ.colLen b.2)

/-- Minus the lower hook weight in terms of the row and column lengths:
`(j + 1 - ρ_i) ε₁ + (ρ'_j - i) ε₂` for the box `(i, j)`. -/
def hL (ρ : YoungDiagram) (b : ℕ × ℕ) : LinForm :=
  ((b.2 : ℤ) + 1 - ρ.rowLen b.1, (ρ.colLen b.2 : ℤ) - b.1)

lemma hookU_eq {ρ : YoungDiagram} {b : ℕ × ℕ} (hb : b ∈ ρ) : hookU ρ b = hU ρ b := by
  have h1 := mem_iff_lt_rowLen.1 hb
  have h2 := mem_iff_lt_colLen.1 hb
  simp only [hookU, hU, YoungDiagram.arm, YoungDiagram.leg, Prod.mk.injEq]
  omega

lemma neg_hookL_eq {ρ : YoungDiagram} {b : ℕ × ℕ} (hb : b ∈ ρ) : -hookL ρ b = hL ρ b := by
  have h1 := mem_iff_lt_rowLen.1 hb
  have h2 := mem_iff_lt_colLen.1 hb
  simp only [hookL, hL, YoungDiagram.arm, YoungDiagram.leg, Prod.neg_mk, Prod.mk.injEq]
  omega

/-- The divisor of the lower-hook quotient `L_μ(b)/L_λ(b)`. -/
def dL (μ lam : YoungDiagram) (b : ℕ × ℕ) : Div := dirac (hL μ b) - dirac (hL lam b)

/-- The divisor of the upper-hook quotient `U_μ(b)/U_λ(b)`. -/
def dU (μ lam : YoungDiagram) (b : ℕ × ℕ) : Div := dirac (hU μ b) - dirac (hU lam b)

/-- The divisor of the factor of the box `b` in `F(T)`, in the form used in the proofs: the
lower-hook quotient when the column of `b` does not meet `S`, plus the upper-hook quotient
when the row of `b` does not meet `S`. A box whose row and column both miss `S` has equal
hooks in `μ` and `λ`, so both terms are `0` for it (`toDiv_F`). -/
def Fd (μ lam : YoungDiagram) (b : ℕ × ℕ) : Div :=
  (if b.2 ∈ colsOf (skew μ lam) then 0 else dL μ lam b) +
    (if b.1 ∈ rowsOf (skew μ lam) then 0 else dU μ lam b)

lemma dL_eq_zero {μ lam : YoungDiagram} (hle : μ ≤ lam) {b : ℕ × ℕ}
    (hr : b.1 ∉ rowsOf (skew μ lam)) (hc : b.2 ∉ colsOf (skew μ lam)) : dL μ lam b = 0 := by
  simp [dL, hL, rowLen_eq_of_not_mem_rowsOf hle hr, colLen_eq_of_not_mem_colsOf hle hc]

lemma dU_eq_zero {μ lam : YoungDiagram} (hle : μ ≤ lam) {b : ℕ × ℕ}
    (hr : b.1 ∉ rowsOf (skew μ lam)) (hc : b.2 ∉ colsOf (skew μ lam)) : dU μ lam b = 0 := by
  simp [dU, hU, rowLen_eq_of_not_mem_rowsOf hle hr, colLen_eq_of_not_mem_colsOf hle hc]

/-- For `μ ≤ λ`, the divisor of the window factor `F(T)` is the sum over the boxes `b` of `μ`
of the divisors `Fd μ λ b`. -/
lemma toDiv_F {μ lam : YoungDiagram} (hle : μ ≤ lam) :
    (F μ lam).toDiv = ∑ b ∈ μ.cells, Fd μ lam b := by
  rw [F, Ratio.toDiv_mul, Ratio.toDiv_prod, Ratio.toDiv_prod, sum_filter, sum_filter,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro b hb
  have hbl : b ∈ lam := hle hb
  simp only [Ratio.toDiv_mk, cnt_singleton, neg_hookL_eq hb, neg_hookL_eq hbl,
    hookU_eq hb, hookU_eq hbl, window, mem_product, Fd]
  by_cases hr : b.1 ∈ rowsOf (skew μ lam) <;> by_cases hc : b.2 ∈ colsOf (skew μ lam)
  · simp [hr, hc]
  · simp [hr, hc, dL]
  · simp [hr, hc, dU]
  · simp [hr, hc, dL_eq_zero hle hr hc, dU_eq_zero hle hr hc]

/-! ### The operations of the steps E1, E2 and E2ᵗ -/

/-- The diagram `ρ + b` obtained by adding the box `b`, given that the result is a lower set. -/
def addCell (ρ : YoungDiagram) (b : ℕ × ℕ)
    (h : IsLowerSet (↑(insert b ρ.cells) : Set (ℕ × ℕ))) : YoungDiagram :=
  ⟨insert b ρ.cells, h⟩

/-- The boxes of `ρ + b` are `b` and the boxes of `ρ`. -/
@[simp] lemma mem_addCell {ρ : YoungDiagram} {b : ℕ × ℕ} {h} {x : ℕ × ℕ} :
    x ∈ addCell ρ b h ↔ x = b ∨ x ∈ ρ := by
  simp [addCell]

/-- The boxes of the diagram `(w₀, ρ)` with the new first row of length `w₀`. -/
def newRowCells (ρ : YoungDiagram) (w0 : ℕ) : Finset (ℕ × ℕ) :=
  (range w0).image (fun c => (0, c)) ∪ ρ.cells.image (fun b => (b.1 + 1, b.2))

lemma mem_newRowCells {ρ : YoungDiagram} {w0 : ℕ} {x : ℕ × ℕ} :
    x ∈ newRowCells ρ w0 ↔ (x.1 = 0 ∧ x.2 < w0) ∨ (0 < x.1 ∧ (x.1 - 1, x.2) ∈ ρ) := by
  obtain ⟨i, j⟩ := x
  simp only [newRowCells, mem_union, mem_image, mem_range, mem_cells, Prod.mk.injEq]
  constructor
  · rintro (⟨c, hc, rfl, rfl⟩ | ⟨⟨a, b⟩, hab, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, hc⟩
    · exact Or.inr ⟨Nat.succ_pos _, by simpa using hab⟩
  · rintro (⟨rfl, hj⟩ | ⟨hi, hm⟩)
    · exact Or.inl ⟨j, hj, rfl, rfl⟩
    · exact Or.inr ⟨(i - 1, j), hm, by omega, rfl⟩

/-- The diagram `(w₀, ρ)`: a new row `0` of length `w₀ ≥ ρ_0`, with the rows of `ρ` moved down by
one. -/
def newRow (ρ : YoungDiagram) (w0 : ℕ) (h : ρ.rowLen 0 ≤ w0) : YoungDiagram where
  cells := newRowCells ρ w0
  isLowerSet := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hba ha
    simp only [Finset.mem_coe, mem_newRowCells] at ha ⊢
    obtain ⟨hb1, hb2⟩ := Prod.mk_le_mk.1 hba
    rcases ha with ⟨rfl, ha2⟩ | ⟨ha1, hm⟩
    · left; exact ⟨by omega, by omega⟩
    · by_cases hb : b1 = 0
      · left
        refine ⟨hb, ?_⟩
        have h1 := mem_iff_lt_rowLen.1 hm
        have h2 := ρ.rowLen_anti 0 (a1 - 1) (Nat.zero_le _)
        omega
      · right
        exact ⟨Nat.pos_of_ne_zero hb, ρ.up_left_mem (by omega) hb2 hm⟩

/-- A box `(i, j)` lies in `(w₀, ρ)` exactly when `i = 0` and `j < w₀`, or `i > 0` and
`(i - 1, j)` lies in `ρ`. -/
@[simp] lemma mem_newRow {ρ : YoungDiagram} {w0 : ℕ} {h} {x : ℕ × ℕ} :
    x ∈ newRow ρ w0 h ↔ (x.1 = 0 ∧ x.2 < w0) ∨ (0 < x.1 ∧ (x.1 - 1, x.2) ∈ ρ) :=
  mem_newRowCells

/-- The diagram with a new first column of length `h₀ ≥ ℓ(ρ)` to the left of `ρ`, the
transpose of `newRow` applied to the transpose. -/
def newCol (ρ : YoungDiagram) (h0 : ℕ) (h : ρ.colLen 0 ≤ h0) : YoungDiagram :=
  (newRow ρ.transpose h0 (by rwa [rowLen_transpose])).transpose

end UnionCorr.Windowing
