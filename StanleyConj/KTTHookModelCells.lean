import StanleyConj.KTTHookModelChart

/-!
# `KTT.HookModel`: the chart of `ν = (2, 1^k)` in the numbering of its cells by `Fin (k + 2)`

Numbers the cells of `ν = (2, 1^k)` by `Fin (k + 2)` and writes the matrices of a chart point in
this numbering.

**Sources.** `hook_model_algebraic.tex` (version of 8 December 2026, called the note below, ours,
unpublished and not refereed), Section 2 and Step 11 ((C3)).

* `cellEquiv k`: the cell `(i, 0)` has the index `i ≤ k`, the cell `(0, 1)` the index `k + 1`.
* `chartMat z d`: the matrix `mulMat (hook21 k) z d` in this numbering; `isChartShape_chartMat`:
  its fixed columns are those of `IsChartShape`.
* `chartPt Mx My`: the point of the chart space whose coordinates are the entries of `Mx`, `My`
  at the free places; `chartMat_chartPt`: for matrices of chart shape, its matrices are `Mx`, `My`;
  `chartPt_chartMat`: every point is the point of its matrices ((C3) of the note).
-/

open Polynomial

namespace UnionCorr

namespace KTT

namespace Hook

noncomputable section

/-- The cell `(i, j)` (row `i`, column `j`) lies in `(2, 1^k)` if and only if `i ≤ k`, `j ≤ 1`,
and `i = 0` or `j = 0`. -/
theorem mem_hook21 (k : ℕ) (c : ℕ × ℕ) :
    c ∈ (hook21 k).cells ↔ c.1 < k + 1 ∧ c.2 < 2 ∧ (c.1 = 0 ∨ c.2 = 0) := by
  simp [hook21, and_assoc]

/-- The numbering of the cells of `(2, 1^k)`: `(i, 0) ↦ i`, `(0, 1) ↦ k + 1`. -/
def cellEquiv (k : ℕ) : Cell (hook21 k) ≃ Fin (k + 2) where
  toFun c := if c.1.2 = 0 then ⟨c.1.1, by have := ((mem_hook21 k c.1).1 c.2).1; omega⟩
    else Fin.last (k + 1)
  invFun j := if h : (j : ℕ) < k + 1 then ⟨((j : ℕ), 0), (mem_hook21 k _).2 ⟨h, by omega, by simp⟩⟩
    else ⟨(0, 1), (mem_hook21 k _).2 ⟨by omega, by omega, by simp⟩⟩
  left_inv c := by
    obtain ⟨⟨r, c'⟩, hc⟩ := c
    have h := (mem_hook21 k _).1 hc
    by_cases h0 : c' = 0
    · subst h0
      have hr : r < k + 1 := h.1
      simp [hr]
    · have h1 : c' = 1 := by omega
      have h2 : r = 0 := by omega
      subst h1 h2
      simp only [one_ne_zero, if_false, Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true]
  right_inv j := by
    by_cases h : (j : ℕ) < k + 1
    · simp only [dif_pos h, if_true]
    · have hj : j = Fin.last (k + 1) := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
      subst hj
      simp only [Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true, one_ne_zero, if_false]

/-- The cell with index `j` is `(j, 0)` for `j ≤ k` and `(0, 1)` for `j = k + 1`. -/
theorem cellEquiv_symm_val (k : ℕ) (j : Fin (k + 2)) :
    ((cellEquiv k).symm j).1 = if (j : ℕ) < k + 1 then ((j : ℕ), 0) else (0, 1) := by
  show (if h : (j : ℕ) < k + 1 then _ else _ : Cell (hook21 k)).1 = _
  split_ifs <;> rfl

theorem cellEquiv_apply_val (k : ℕ) (c : Cell (hook21 k)) :
    ((cellEquiv k c : Fin (k + 2)) : ℕ) = if c.1.2 = 0 then c.1.1 else k + 1 := by
  show ((if c.1.2 = 0 then _ else Fin.last (k + 1) : Fin (k + 2)) : ℕ) = _
  split_ifs <;> rfl

/-- `(2, 1^k)` has `k + 2` cells. -/
theorem card_cell_hook21 (k : ℕ) : Fintype.card (Cell (hook21 k)) = k + 2 := by
  rw [Fintype.card_congr (cellEquiv k), Fintype.card_fin]

variable {S : Type*} [CommRing S] {k : ℕ}

/-- The matrix `mulMat (hook21 k) z d` with rows and columns numbered by `Fin (k + 2)`. -/
def chartMat (z : ChartVar (hook21 k) → S) (d : Dir) : Matrix (Fin (k + 2)) (Fin (k + 2)) S :=
  (mulMat (hook21 k) z d).submatrix (cellEquiv k).symm (cellEquiv k).symm

/-- The cell one step in the direction `d` (one row down for `y`, one column right for `x`) from
the cell with index `j` lies in `(2, 1^k)` if and only if `d = y` and `j < k`, or `d = x` and
`j = 0`. -/
theorem step_mem_iff (d : Dir) (j : Fin (k + 2)) :
    step d ((cellEquiv k).symm j).1 ∈ (hook21 k).cells ↔
      (d = .y ∧ (j : ℕ) < k) ∨ (d = .x ∧ (j : ℕ) = 0) := by
  rw [cellEquiv_symm_val, mem_hook21]
  have := j.isLt
  cases d <;> split_ifs <;> simp [step, -Fin.val_eq_zero_iff] <;> omega

/-- In the numbering of the cells, `c_r = step y c_i` exactly when `r = i + 1`, for `i < k`. -/
theorem cell_eq_step_y (r : Fin (k + 2)) {i : ℕ} (hi : i < k) :
    ((cellEquiv k).symm r).1 = step .y ((cellEquiv k).symm ⟨i, by omega⟩).1 ↔ (r : ℕ) = i + 1 := by
  rw [cellEquiv_symm_val, cellEquiv_symm_val, if_pos (show i < k + 1 by omega)]
  simp only [step]
  have hr := r.isLt
  by_cases hr1 : (r : ℕ) < k + 1
  · rw [if_pos hr1]
    simp
  · rw [if_neg hr1]
    simp only [Prod.mk.injEq, one_ne_zero, and_false, false_iff]
    omega

/-- `c_r = step x c_0` exactly when `r = k + 1`. -/
theorem cell_eq_step_x (r : Fin (k + 2)) :
    ((cellEquiv k).symm r).1 = step .x ((cellEquiv k).symm 0).1 ↔ (r : ℕ) = k + 1 := by
  rw [cellEquiv_symm_val, cellEquiv_symm_val, if_pos (show ((0 : Fin (k + 2)) : ℕ) < k + 1 by simp)]
  simp only [step, Fin.val_zero]
  have hr := r.isLt
  by_cases hr1 : (r : ℕ) < k + 1
  · rw [if_pos hr1]
    simp only [Prod.mk.injEq, zero_ne_one, and_false, false_iff]
    omega
  · rw [if_neg hr1]
    simp only [true_iff]
    omega

/-- The two matrices `chartMat z x`, `chartMat z y` of a point `z` of the chart space have the
chart shape: the column `i < k` of the matrix of `y` is `e_{i+1}`, and the column `0` of the matrix
of `x` is `e_x`. -/
theorem isChartShape_chartMat (z : ChartVar (hook21 k) → S) :
    IsChartShape (chartMat z .x) (chartMat z .y) := by
  constructor
  · intro r i hi
    have hs : step .y ((cellEquiv k).symm ⟨i, by omega⟩).1 ∈ (hook21 k).cells :=
      (step_mem_iff .y _).2 (Or.inl ⟨rfl, hi⟩)
    rw [chartMat, Matrix.submatrix_apply, mulMat, dif_neg (not_not.2 hs)]
    exact if_congr (cell_eq_step_y r hi) rfl rfl
  · intro r
    have hs : step .x ((cellEquiv k).symm 0).1 ∈ (hook21 k).cells :=
      (step_mem_iff .x _).2 (Or.inr ⟨rfl, rfl⟩)
    rw [chartMat, Matrix.submatrix_apply, mulMat, dif_neg (not_not.2 hs)]
    exact if_congr (cell_eq_step_x r) rfl rfl

/-- The point of the chart space with the entries of `Mx`, `My` at the free places. -/
def chartPt (Mx My : Matrix (Fin (k + 2)) (Fin (k + 2)) S) : ChartVar (hook21 k) → S :=
  fun v => (match v.1.1 with
    | .x => Mx
    | .y => My) (cellEquiv k v.1.2.1) (cellEquiv k v.1.2.2)

/-- For matrices `Mx`, `My` of chart shape, the two matrices of the point `chartPt Mx My` are `Mx`
and `My`. -/
theorem chartMat_chartPt {Mx My : Matrix (Fin (k + 2)) (Fin (k + 2)) S} (h : IsChartShape Mx My)
    (d : Dir) : chartMat (chartPt Mx My) d = (match d with
      | .x => Mx
      | .y => My) := by
  ext r j
  rw [chartMat, Matrix.submatrix_apply, mulMat]
  by_cases hs : step d ((cellEquiv k).symm j).1 ∈ (hook21 k).cells
  · rw [dif_neg (not_not.2 hs)]
    rcases (step_mem_iff d j).1 hs with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
    · have hj' : j = ⟨j, by omega⟩ := rfl
      rw [hj', if_congr (cell_eq_step_y r hj) rfl rfl]
      exact (h.y r j hj).symm
    · have hj' : j = 0 := Fin.ext hj
      subst hj'
      rw [if_congr (cell_eq_step_x r) rfl rfl]
      exact (h.x r).symm
  · rw [dif_pos hs]
    cases d <;> simp [chartPt]

/-- For matrices `Mx`, `My` of chart shape, the matrix of `x` of the point `chartPt Mx My` is
`Mx`. -/
theorem chartMat_chartPt_x {Mx My : Matrix (Fin (k + 2)) (Fin (k + 2)) S}
    (h : IsChartShape Mx My) : chartMat (chartPt Mx My) .x = Mx := chartMat_chartPt h .x

/-- For matrices `Mx`, `My` of chart shape, the matrix of `y` of the point `chartPt Mx My` is
`My`. -/
theorem chartMat_chartPt_y {Mx My : Matrix (Fin (k + 2)) (Fin (k + 2)) S}
    (h : IsChartShape Mx My) : chartMat (chartPt Mx My) .y = My := chartMat_chartPt h .y

/-- **(C3)**: a point of the chart space is the point of its two matrices. -/
theorem chartPt_chartMat (z : ChartVar (hook21 k) → S) :
    chartPt (chartMat z .x) (chartMat z .y) = z := by
  funext ⟨⟨d, b, c⟩, hv⟩
  cases d <;> simp [chartPt, chartMat, mulMat, hv]

/-- For a ring homomorphism `f`, applying `f` to the entries of `chartMat z d` gives the matrix
`chartMat (f ∘ z) d`. -/
theorem chartMat_map {S' : Type*} [CommRing S'] (f : S →+* S') (z : ChartVar (hook21 k) → S)
    (d : Dir) : (chartMat z d).map f = chartMat (f ∘ z) d := by
  ext r j
  simp only [chartMat, Matrix.map_apply, Matrix.submatrix_apply, mulMat, Function.comp_apply]
  split_ifs <;> first | rfl | simp

/-- For a ring homomorphism `f`, applying `f` to the coordinates of `chartPt Mx My` gives the point
`chartPt (f(Mx)) (f(My))` of the matrices with `f` applied to the entries. -/
theorem chartPt_map {S' : Type*} [CommRing S'] (f : S →+* S')
    (Mx My : Matrix (Fin (k + 2)) (Fin (k + 2)) S) :
    f ∘ chartPt Mx My = chartPt (Mx.map f) (My.map f) := by
  funext ⟨⟨d, b, c⟩, hv⟩
  cases d <;> rfl

end

end Hook

end KTT

end UnionCorr
