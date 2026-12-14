import StanleyConj.MacdonaldFlowHorizontalStep

/-!
# Vertical Pieri on the fixed alphabet

We use Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed.
(1995), VI (6.23), p. 340. Dividing by the change in the hook product
leaves just the rows meeting the vertical strip. Indexing each such
row by its new cell expresses the result as a product on the square
array of column labels, including columns that have stopped growing.
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun YoungDiagram MacDual

namespace MacdonaldFlow.Strip

variable {n : ℕ} {ν lam σ ρ : YoungDiagram}

variable {c : Fin n ↪o ℕ}

/-- Multiply over the skew cells by increasing column index in a
covering alphabet. Empty column intervals have product one. -/
theorem Covers.prod_skew (hc : Covers c ν ρ) (f : ℕ × ℕ → QQt) :
    (∏ a ∈ skew ν ρ, f a) = ∏ j, ∏ r ∈ Ico (ν.colLen (c j)) (ρ.colLen (c j)), f (r,c j) := by
  rw [prod_finset_product_right _ (univ.image c) (fun j => Ico (ν.colLen j) (ρ.colLen j)) ?_,
    prod_image (fun _ _ _ _ e => c.injective e)]
  rintro ⟨r,j⟩
  simp only [mem_skew_col, mem_image, mem_univ, true_and, mem_Ico]
  exact ⟨fun h => ⟨hc j (h.1.trans_lt h.2), h⟩, And.right⟩

/-- The ratio of the box factors on rows missed by the strip gives
the vertical Pieri coefficient. Extra unchanged columns contribute one. -/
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

/-- The complementary factors come from the rows that meet the strip. -/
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

/-- In a vertical strip a changed row has a unique skew cell. A fixed
column beyond that cell has both box factors equal to one. -/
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

/-- Row factor on column i for the new cells in column j. -/
def rowFactor (ν ρ : YoungDiagram) (i j : ℕ) : QQt :=
  ∏ r ∈ Ico (ν.colLen j) (ρ.colLen j), macBox ν (r,i) / macBox ρ (r,i)

/-- The vertical coefficient divided by the hook change is indexed by
all ordered pairs of letters, including equal letters. -/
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

/-- Only columns up to the newly added cell can contribute on its row. -/
theorem rowFactor_right (hv : ∀ r, ρ.rowLen r ≤ ν.rowLen r + 1)
    {i j : ℕ} (hij : i < j) : rowFactor ν ρ j i = 1 := by
  refine prod_eq_one fun r hr => ?_
  have ht := mem_skew_row.mp (mem_skew_col.mpr (mem_Ico.mp hr) : (r,i) ∈ skew ν ρ)
  have := hv r
  have h1 : (r,j) ∉ ν := fun h => by have := mem_iff_lt_rowLen.mp h; omega
  have h2 : (r,j) ∉ ρ := fun h => by have := mem_iff_lt_rowLen.mp h; omega
  rw [macBox_of_not_mem h1, macBox_of_not_mem h2, div_one]

/-- The height of a column in the vertical extension is bounded by
the old height of every column strictly to its left. -/
theorem vertical_bound (hv : ∀ r, ρ.rowLen r ≤ ν.rowLen r + 1)
    {i j : ℕ} (hij : i < j) : ρ.colLen j ≤ ν.colLen i := by
  by_contra! he
  have hm : (ν.colLen i,j) ∈ ρ := mem_iff_lt_colLen.mpr he
  have := mem_iff_lt_rowLen.mp hm
  have := hv (ν.colLen i)
  have hl : (ν.colLen i,i) ∈ ν := mem_iff_lt_rowLen.mpr (by omega)
  exact lt_irrefl _ (mem_iff_lt_colLen.mp hl)

/-- At a new cell, only the new diagram contributes a box factor. -/
theorem rowFactor_diag (hv : ∀ r, ρ.rowLen r ≤ ν.rowLen r + 1) (j : ℕ) :
    rowFactor ν ρ j j =
      ∏ r ∈ Ico (ν.colLen j) (ρ.colLen j), (bN 0 (ρ.colLen j - r - 1))⁻¹ := by
  refine prod_congr rfl fun r hr => ?_
  have hm : (r,j) ∈ skew ν ρ := mem_skew_col.mpr (mem_Ico.mp hr)
  have ht := mem_skew_row.mp hm
  have := hv r
  rw [macBox_of_not_mem (mem_skew.mp hm).2, macBox_eq (mem_skew.mp hm).1, one_div]
  simp only [arm, leg, show ρ.rowLen r - j - 1 = 0 by omega]

/-- The two arms differ by one to the left of the added cell.
The leg of the new box factor uses the final column height. -/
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
