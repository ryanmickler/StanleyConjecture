import StanleyConj.MacdonaldFlowHorizontalStep

/-!
# The vertical Pieri coefficient on a fixed list of columns

Let ν ⊆ ρ with ρ/ν a vertical strip, and let c be an increasing list of columns that contains
every column of ρ/ν. This module writes the vertical Pieri coefficient ψ′_{ρ/ν}, divided by the
change H_c(ρ)/H_c(ν) of the box factors in the columns of c, as a product over ordered pairs of
positions in c (`MacdonaldFlow.Strip.Covers.vertical_square`). The factor of a pair (i, j) is
the product, over the rows of the new cells in column c_j, of the change of the box factor of the
cell in column c_i. It is one if c_i is to the right of c_j (`MacdonaldFlow.Strip.rowFactor_right`),
and it is given by arms and legs otherwise (`MacdonaldFlow.Strip.rowFactor_diag`,
`MacdonaldFlow.Strip.rowFactor_left`).
`StanleyConj.MacdonaldFlowVerticalSegment` compares these factors with the residual strip product.

## Main results

* `MacdonaldFlow.Strip.Covers.vertical_coefficient`: ψ′_{ρ/ν} is the product of b_ρ(x)/b_ν(x)
  over the cells x of ρ in the columns of c and in rows that do not meet ρ/ν.
* `MacdonaldFlow.Strip.Covers.vertical_rows`: ψ′_{ρ/ν} · H_c(ν)/H_c(ρ) is the product of
  b_ν(x)/b_ρ(x) over the cells x of ρ in the columns of c and in rows that meet ρ/ν.
* `MacdonaldFlow.Strip.Covers.vertical_square`: the same quotient is ∏_{i,j} R(c_i, c_j), with the
  row factor R (`MacdonaldFlow.Strip.rowFactor`).

## Notation

Columns and rows are numbered from zero (French notation), ρ_r is the length of row r and ρ′_j
the height of column j of ρ. ρ/ν is a vertical strip if ρ_r ≤ ν_r + 1 for every row r. The
new cells of column j are in the rows ν′_j ≤ r < ρ′_j.

* b(a, l) := (1 − q^a t^{l+1})/(1 − q^{a+1} t^l) (`MacDual.bN`), and b_ρ(x) := b(a, l) for a
  cell x of ρ with arm a and leg l, and b_ρ(x) := 1 if x is not in ρ (`SymFun.macBox`).
* ψ′_{ρ/ν} is the coefficient of P_ρ in P_ν e_{|ρ|−|ν|} (Macdonald, *Symmetric Functions and Hall
  Polynomials*, 2nd ed. (1995), VI (6.13), p. 336, and (6.24)(iv); `SymFun.vPieriCoeff`). Its cell
  form VI (6.23), p. 340, is `UnionCorr.Hook21Mac.macdonald1995_vi_eq_6_23_psi_prime_cell_form`.
* H_c(ρ) is the product of b_ρ(x) over the cells x of ρ in the columns of c
  (`MacdonaldFlow.Strip.hooks`), and c covers the step from ν to ρ if every column of ρ/ν is in
  c (`MacdonaldFlow.Strip.Covers`).
* The row factor is R(i, j) := ∏_{ν′_j ≤ r < ρ′_j} b_ν(r, i)/b_ρ(r, i)
  (`MacdonaldFlow.Strip.rowFactor`).

## Sources

Macdonald, VI (6.13), p. 336, and VI (6.23), p. 340. The note `bdd_shifts.md`, §4, on the unpushed
branch `codex/bdd-circular-lattice` (commit `e8b6749`), treats the shift formula when λ/ν is a
vertical strip. The proof is outlined in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section "The strip shift and the
cone".
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun YoungDiagram MacDual

namespace MacdonaldFlow.Strip

variable {n : ℕ} {ν lam σ ρ : YoungDiagram}

variable {c : Fin n ↪o ℕ}

/-- If c covers the step from ν to ρ, a product over the cells of ρ/ν equals the product over
the positions j of c and the rows ν′(c_j) ≤ r < ρ′(c_j) of the cell (r, c_j). A column of
c that does not grow contributes an empty product. -/
theorem Covers.prod_skew (hc : Covers c ν ρ) (f : ℕ × ℕ → QQt) :
    (∏ a ∈ skew ν ρ, f a) = ∏ j, ∏ r ∈ Ico (ν.colLen (c j)) (ρ.colLen (c j)), f (r,c j) := by
  rw [prod_finset_product_right _ (univ.image c) (fun j => Ico (ν.colLen j) (ρ.colLen j)) ?_,
    prod_image (fun _ _ _ _ e => c.injective e)]
  rintro ⟨r,j⟩
  simp only [mem_skew_col, mem_image, mem_univ, true_and, mem_Ico]
  exact ⟨fun h => ⟨hc j (h.1.trans_lt h.2), h⟩, And.right⟩

/-- Let ν ⊆ ρ with ρ/ν a vertical strip, and let c cover the step from ν to ρ. Then ψ′_{ρ/ν}
is the product of b_ρ(x)/b_ν(x) over the cells x of ρ in the columns of c and in rows that do
not meet ρ/ν. This is the cell form of Macdonald VI (6.23). A cell in a column of c that does
not grow and in a row that does not meet ρ/ν has the same arm and leg in ν and ρ, so it
contributes one. -/
theorem Covers.vertical_coefficient (hc : Covers c ν ρ) (h : ν ≤ ρ)
    (hv : ∀ r, ρ.rowLen r ≤ ν.rowLen r + 1) :
    vPieriCoeff ν ρ =
      ∏ a ∈ (ρ.cells.filter fun a => a.2 ∈ univ.image c).filter
        (fun a => ¬ ν.rowLen a.1 < ρ.rowLen a.1), macBox ρ a / macBox ν a := by
  rw [Hook21Mac.macdonald1995_vi_eq_6_23_psi_prime_cell_form h hv, Hook21Mac.psiBox]
  refine prod_subset ?_ ?_
  · rintro ⟨r,j⟩ ha
    obtain ⟨hr, hg, he⟩ := (Jack613Aux.mem_colNotRow _ _).mp ha
    obtain ⟨i, hi⟩ := hc j hg
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_cells _).mpr (mem_iff_lt_rowLen.mpr hr),
      mem_image.mpr ⟨i, mem_univ _, hi⟩⟩, he⟩
  · rintro ⟨r,j⟩ ha hn
    simp only [mem_filter, mem_cells, mem_iff_lt_rowLen] at ha
    rw [Jack613Aux.mem_colNotRow] at hn
    have hr := Jack613Aux.rowLen_le h r
    have hj := colLen_mono h j
    have e : ν.rowLen r = ρ.rowLen r := by omega
    have e' : ν.colLen j = ρ.colLen j := by omega
    have hm : (r,j) ∈ ν := mem_iff_lt_rowLen.mpr (by omega)
    rw [macBox_eq hm, macBox_eq (h hm)]
    simp only [arm, leg, e, e', div_self (bN_ne_zero _ _)]

/-- Let ν ⊆ ρ with ρ/ν a vertical strip, and let c cover the step from ν to ρ. Then
ψ′_{ρ/ν} · H_c(ν)/H_c(ρ) is the product of b_ν(x)/b_ρ(x) over the cells x of ρ in the columns
of c and in rows that meet ρ/ν. -/
theorem Covers.vertical_rows (hc : Covers c ν ρ) (h : ν ≤ ρ)
    (hv : ∀ r, ρ.rowLen r ≤ ν.rowLen r + 1) :
    vPieriCoeff ν ρ * (hooks c ν / hooks c ρ) =
      ∏ a ∈ (ρ.cells.filter fun a => a.2 ∈ univ.image c).filter
        (fun a => ν.rowLen a.1 < ρ.rowLen a.1), macBox ν a / macBox ρ a := by
  have hn : vPieriCoeff ν ρ ≠ 0 := by
    rw [hc.vertical_coefficient h hv]
    exact prod_ne_zero_iff.mpr fun a _ => div_ne_zero (macBox_ne_zero _ _) (macBox_ne_zero _ _)
  rw [hc.vertical_coefficient h hv] at hn ⊢
  rw [← inv_div, hooks_ratio c h, ← prod_filter_mul_prod_filter_not
    (ρ.cells.filter fun a => a.2 ∈ univ.image c)
    (fun a => ν.rowLen a.1 < ρ.rowLen a.1), mul_inv, mul_comm _ (_ * _),
    mul_assoc, inv_mul_cancel₀ hn, mul_one, ← prod_inv_distrib]
  simp only [inv_div]

/-- Let ν ⊆ ρ with ρ/ν a vertical strip, and let i be a column. The product of
b_ν(r, i)/b_ρ(r, i) over the rows r < ρ′_i that meet ρ/ν equals the product over the cells x
of ρ/ν of b_ν(r_x, i)/b_ρ(r_x, i), where r_x is the row of x. A row that meets the strip has
exactly one new cell, and a row r ≥ ρ′_i gives the factor one. -/
theorem vertical_row_product (h : ν ≤ ρ) (hv : ∀ r, ρ.rowLen r ≤ ν.rowLen r + 1) (i : ℕ) :
    (∏ r ∈ range (ρ.colLen i) with ν.rowLen r < ρ.rowLen r,
      macBox ν (r,i) / macBox ρ (r,i)) =
      ∏ a ∈ skew ν ρ, macBox ν (a.1,i) / macBox ρ (a.1,i) := by
  trans ∏ a ∈ skew ν ρ with a.1 < ρ.colLen i, macBox ν (a.1,i) / macBox ρ (a.1,i)
  · refine prod_bij (fun r _ => (r,ν.rowLen r)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r hr
      obtain ⟨hl, hg⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨mem_skew_row.mpr ⟨le_rfl,hg⟩,mem_range.mp hl⟩
    · exact fun _ _ _ _ e => congrArg Prod.fst e
    · rintro ⟨r,j⟩ ha
      simp only [mem_filter, mem_skew_row] at ha
      have := hv r
      have he : ν.rowLen r = j := by omega
      exact ⟨r, mem_filter.mpr ⟨mem_range.mpr ha.2, by omega⟩, congrArg (Prod.mk r) he⟩
  · refine prod_subset (filter_subset _ _) fun a ha hn => ?_
    have hm : (a.1,i) ∉ ρ := fun he => hn (mem_filter.mpr ⟨ha,mem_iff_lt_colLen.mp he⟩)
    rw [macBox_of_not_mem hm, macBox_of_not_mem (fun he => hm (h he)), div_one]

/-- The row factor R(i, j) := ∏_{ν′_j ≤ r < ρ′_j} b_ν(r, i)/b_ρ(r, i): the change of the box
factor in column i over the rows of the new cells of column j. -/
def rowFactor (ν ρ : YoungDiagram) (i j : ℕ) : QQt :=
  ∏ r ∈ Ico (ν.colLen j) (ρ.colLen j), macBox ν (r,i) / macBox ρ (r,i)

/-- Let ν ⊆ ρ with ρ/ν a vertical strip, and let c cover the step from ν to ρ. Then
ψ′_{ρ/ν} · H_c(ν)/H_c(ρ) = ∏_i ∏_j R(c_i, c_j), a product over all ordered pairs of positions in
c, including i = j. Each row that meets the strip is indexed by its new cell, which lies in a
column of c. -/
theorem Covers.vertical_square (hc : Covers c ν ρ) (h : ν ≤ ρ)
    (hv : ∀ r, ρ.rowLen r ≤ ν.rowLen r + 1) :
    vPieriCoeff ν ρ * (hooks c ν / hooks c ρ) =
      ∏ i, ∏ j, rowFactor ν ρ (c i) (c j) := by
  rw [hc.vertical_rows h hv, prod_finset_product_right _ (univ.image c)
    (fun i => (range (ρ.colLen i)).filter (fun r => ν.rowLen r < ρ.rowLen r)) ?_,
    prod_image (fun _ _ _ _ e => c.injective e)]
  · refine prod_congr rfl fun i _ => ?_
    rw [vertical_row_product h hv, hc.prod_skew]
    rfl
  rintro ⟨r,j⟩
  simp only [mem_filter, mem_cells, mem_iff_lt_colLen, mem_range, and_assoc, and_left_comm]

/-- Let ρ/ν be a vertical strip and i < j. Then R(j, i) = 1. In a row of a new cell of column
i, that cell is the last cell of the row in ρ, so the cell in column j is in neither diagram. -/
theorem rowFactor_right (hv : ∀ r, ρ.rowLen r ≤ ν.rowLen r + 1)
    {i j : ℕ} (hij : i < j) : rowFactor ν ρ j i = 1 := by
  refine prod_eq_one fun r hr => ?_
  have ht := mem_skew_row.mp (mem_skew_col.mpr (mem_Ico.mp hr) : (r,i) ∈ skew ν ρ)
  have := hv r
  have h1 : (r,j) ∉ ν := fun h => by have := mem_iff_lt_rowLen.mp h; omega
  have h2 : (r,j) ∉ ρ := fun h => by have := mem_iff_lt_rowLen.mp h; omega
  rw [macBox_of_not_mem h1, macBox_of_not_mem h2, div_one]

/-- Let ρ/ν be a vertical strip and i < j. Then ρ′_j ≤ ν′_i: every cell of ρ in column j has
a cell of ν to its left in column i. -/
theorem vertical_bound (hv : ∀ r, ρ.rowLen r ≤ ν.rowLen r + 1)
    {i j : ℕ} (hij : i < j) : ρ.colLen j ≤ ν.colLen i := by
  by_contra! he
  have hm : (ν.colLen i,j) ∈ ρ := mem_iff_lt_colLen.mpr he
  have := mem_iff_lt_rowLen.mp hm
  have := hv (ν.colLen i)
  have hl : (ν.colLen i,i) ∈ ν := mem_iff_lt_rowLen.mpr (by omega)
  exact lt_irrefl _ (mem_iff_lt_colLen.mp hl)

/-- Let ρ/ν be a vertical strip. Then R(j, j) = ∏_{ν′_j ≤ r < ρ′_j} b(0, ρ′_j − r − 1)⁻¹. The
new cell (r, j) is not in ν, and in ρ it has arm zero and leg ρ′_j − r − 1. -/
theorem rowFactor_diag (hv : ∀ r, ρ.rowLen r ≤ ν.rowLen r + 1) (j : ℕ) :
    rowFactor ν ρ j j =
      ∏ r ∈ Ico (ν.colLen j) (ρ.colLen j), (bN 0 (ρ.colLen j - r - 1))⁻¹ := by
  refine prod_congr rfl fun r hr => ?_
  have hm : (r,j) ∈ skew ν ρ := mem_skew_col.mpr (mem_Ico.mp hr)
  have ht := mem_skew_row.mp hm
  have := hv r
  rw [macBox_of_not_mem (mem_skew.mp hm).2, macBox_eq (mem_skew.mp hm).1, one_div]
  simp only [arm, leg, show ρ.rowLen r - j - 1 = 0 by omega]

/-- Let ρ/ν be a vertical strip and i < j. Then
R(i, j) = ∏_{ν′_j ≤ r < ρ′_j} b(j − i − 1, ν′_i − r − 1)/b(j − i, ρ′_i − r − 1). In the row r of
a new cell of column j, the cell (r, i) has arm j − i − 1 and leg ν′_i − r − 1 in ν, and arm
j − i and leg ρ′_i − r − 1 in ρ. -/
theorem rowFactor_left (hv : ∀ r, ρ.rowLen r ≤ ν.rowLen r + 1)
    {i j : ℕ} (hij : i < j) :
    rowFactor ν ρ i j =
      ∏ r ∈ Ico (ν.colLen j) (ρ.colLen j),
        bN (j-i-1) (ν.colLen i - r - 1) / bN (j-i) (ρ.colLen i - r - 1) := by
  refine prod_congr rfl fun r hr => ?_
  have ht := mem_skew_row.mp (mem_skew_col.mpr (mem_Ico.mp hr) : (r,j) ∈ skew ν ρ)
  have := hv r
  rw [macBox_eq (show (r,i) ∈ ν from mem_iff_lt_rowLen.mpr (by omega)),
    macBox_eq (show (r,i) ∈ ρ from mem_iff_lt_rowLen.mpr (by omega))]
  simp only [arm, leg, show ρ.rowLen r - i - 1 = j - i by omega,
    show ν.rowLen r - i - 1 = j - i - 1 by omega]
end MacdonaldFlow.Strip
