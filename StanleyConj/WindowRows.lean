import StanleyConj.WindowDefs

/-!
# Cor. 1.5 (i) for k rows: the combinatorics of removing empty rows.

This file proves `RowsMatchStatement` (`WindowDefs.lean`): when the rows `i, …, i + k - 1` of
`λ/μ` are empty, moving the boxes in the rows `≥ i` up by `k` rows is a bijection of the boxes of
`λ/μ` onto those of the smaller skew shape that preserves the matrices `X_T`, `Y_T`.
`WindowCor.lean` uses it for Cor. 1.5 and 1.6.

**Sources.** `stanley/hidden_structure_2/window_germ_note.tex` (ours, note of 8 December 2026),
Cor. 1.5 (i).

The auxiliary lemmas are in the namespace `UnionCorr.Window.RowsAux`: the row lengths of
`removeRows` (`rowLen_removeRows`), membership in `removeRows` through the map `unshift`
(`mem_removeRows`), the position of the boxes of `λ/μ` relative to the empty rows (`skew_row`,
`skew_col`), the bijection `shiftEquiv`, and the compatibility of `rowShift` with `step`
(`step_iff`), `cellWt` and `lowerI`.
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

namespace Window

namespace RowsAux

/-! ## Row lengths after removing rows -/

/-- A row length is determined by the cells of the row. -/
theorem rowLen_eq' {μ : YoungDiagram} {i L : ℕ} (h : ∀ j, (i, j) ∈ μ ↔ j < L) :
    μ.rowLen i = L :=
  eq_of_forall_lt_iff fun j => by rw [← YoungDiagram.mem_iff_lt_rowLen, h]

/-- A cell is in `ofRowLens w` exactly when its column index is less than the entry of `w` at its
row, read as `0` past the end of `w`. -/
theorem mem_ofRowLens_iff {w : List ℕ} {hw : w.SortedGE} {c : ℕ × ℕ} :
    c ∈ YoungDiagram.ofRowLens w hw ↔ c.2 < w[c.1]?.getD 0 := by
  rw [YoungDiagram.mem_ofRowLens]
  constructor
  · rintro ⟨h, hc⟩
    rw [List.getElem?_eq_getElem h]
    simpa using hc
  · intro hc
    by_cases h : c.1 < w.length
    · refine ⟨h, ?_⟩
      rw [List.getElem?_eq_getElem h] at hc
      simpa using hc
    · rw [List.getElem?_eq_none (by omega)] at hc
      simp at hc

/-- The entry of `rowLens` at row `r`, read as `0` past the end, is the length of row `r`. -/
theorem rowLens_getD (lam : YoungDiagram) (r : ℕ) : lam.rowLens[r]?.getD 0 = lam.rowLen r := by
  by_cases h : r < lam.rowLens.length
  · rw [List.getElem?_eq_getElem h]
    simp [YoungDiagram.get_rowLens]
  · rw [List.getElem?_eq_none (by omega)]
    simp only [Option.getD_none]
    rw [YoungDiagram.length_rowLens] at h
    symm
    by_contra hne
    have : (r, 0) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne)
    exact h (YoungDiagram.mem_iff_lt_colLen.1 this)

/-- The row lengths of `removeRow λ i`: row `r` of `λ` for `r < i`, row `r + 1` otherwise. -/
theorem rowLen_removeRow (lam : YoungDiagram) (i r : ℕ) :
    (removeRow lam i).rowLen r = if r < i then lam.rowLen r else lam.rowLen (r + 1) := by
  apply rowLen_eq'
  intro j
  rw [removeRow, mem_ofRowLens_iff]
  dsimp only
  rw [List.getElem?_eraseIdx]
  split_ifs <;> rw [rowLens_getD]

/-- Removing `k + 1` rows is removing `k` rows and then one more row at `i`. -/
theorem removeRows_succ (lam : YoungDiagram) (i k : ℕ) :
    removeRows lam i (k + 1) = removeRow (removeRows lam i k) i :=
  Function.iterate_succ_apply' _ _ _

/-- The row lengths of `removeRows λ i k`: row `r` of `λ` for `r < i`, row `r + k` otherwise. -/
theorem rowLen_removeRows (lam : YoungDiagram) (i k r : ℕ) :
    (removeRows lam i k).rowLen r = if r < i then lam.rowLen r else lam.rowLen (r + k) := by
  induction k generalizing r with
  | zero => simp [removeRows]
  | succ k ih =>
    rw [removeRows_succ, rowLen_removeRow]
    split_ifs with h
    · rw [ih, if_pos h]
    · rw [ih, if_neg (by omega)]
      congr 1
      omega

/-! ## The inverse of `rowShift` -/

/-- Move a box in a row `≥ i` down by `k` rows. -/
def unshift (i k : ℕ) (b : ℕ × ℕ) : ℕ × ℕ := if b.1 < i then b else (b.1 + k, b.2)

/-- A cell is in `removeRows λ i k` exactly when its image under `unshift i k` is in `λ`. -/
theorem mem_removeRows {lam : YoungDiagram} {i k : ℕ} {b : ℕ × ℕ} :
    b ∈ removeRows lam i k ↔ unshift i k b ∈ lam := by
  obtain ⟨r, c⟩ := b
  rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_removeRows, unshift]
  dsimp only
  split_ifs <;> rw [YoungDiagram.mem_iff_lt_rowLen]

/-- `rowShift i k` undoes `unshift i k`. -/
theorem rowShift_unshift (i k : ℕ) (b : ℕ × ℕ) : rowShift i k (unshift i k b) = b := by
  obtain ⟨r, c⟩ := b
  by_cases h1 : r < i
  · simp [rowShift, unshift, h1]
  · have h2 : ¬ r + k < i := by omega
    simp [rowShift, unshift, h1, h2]

/-- On the rows `< i` and `≥ i + k`, `unshift i k` undoes `rowShift i k`. -/
theorem unshift_rowShift {i k : ℕ} {b : ℕ × ℕ} (hb : b.1 < i ∨ i + k ≤ b.1) :
    unshift i k (rowShift i k b) = b := by
  obtain ⟨r, c⟩ := b
  dsimp only at hb
  by_cases h1 : r < i
  · simp [rowShift, unshift, h1]
  · have h2 : ¬ r - k < i := by omega
    have h3 : r - k + k = r := by omega
    simp [rowShift, unshift, h1, h2, h3]

/-! ## The boxes of `λ/μ` -/

/-- A box of `λ/μ` lies in a row `< i` or in a row `≥ i + k`. -/
theorem skew_row {μ lam : YoungDiagram} {i k : ℕ} (h : EmptyRows μ lam i k) {b : ℕ × ℕ}
    (hb : b ∈ lam.cells \ μ.cells) : b.1 < i ∨ i + k ≤ b.1 := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hb
  by_contra hc
  push_neg at hc
  obtain ⟨r, c⟩ := b
  dsimp only at hc
  have e := h.rows r hc.1 hc.2
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, e] at hb
  exact hb.2 hb.1

/-- When `1 ≤ k`, a box of `λ/μ` in a row `< i` lies to the right of a box of `λ/μ` in a row
`≥ i + k`. -/
theorem skew_col {μ lam : YoungDiagram} {i k : ℕ} (h : EmptyRows μ lam i k) (hk : 1 ≤ k)
    {p q : ℕ × ℕ} (hp : p ∈ lam.cells \ μ.cells) (hq : q ∈ lam.cells \ μ.cells)
    (hq1 : q.1 < i) (hp1 : i + k ≤ p.1) : p.2 < q.2 := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hp hq
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  dsimp only at hq1 hp1 ⊢
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen] at hp hq
  have e := h.rows (i + k - 1) (by omega) (by omega)
  have h1 := μ.rowLen_anti q1 (i + k - 1) (by omega)
  have h2 := lam.rowLen_anti (i + k - 1) p1 (by omega)
  omega

/-- When the rows `i, …, i + k - 1` are empty in `λ/μ`, `rowShift i k` maps the boxes of `λ/μ`
to boxes of `removeRows λ i k / removeRows μ i k`. -/
theorem rowShift_mem {μ lam : YoungDiagram} {i k : ℕ} (h : EmptyRows μ lam i k) {b : ℕ × ℕ}
    (hb : b ∈ lam.cells \ μ.cells) :
    rowShift i k b ∈ (removeRows lam i k).cells \ (removeRows μ i k).cells := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_removeRows,
    mem_removeRows, unshift_rowShift (skew_row h hb)]
  rwa [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hb

/-- `unshift i k` maps the boxes of `removeRows λ i k / removeRows μ i k` to boxes of `λ/μ`. -/
theorem unshift_mem {μ lam : YoungDiagram} {i k : ℕ} {b : ℕ × ℕ}
    (hb : b ∈ (removeRows lam i k).cells \ (removeRows μ i k).cells) :
    unshift i k b ∈ lam.cells \ μ.cells := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_removeRows,
    mem_removeRows] at hb
  rwa [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]

/-- When the rows `i, …, i + k - 1` are empty in `λ/μ`, the bijection `rowShift i k` from the
boxes of `λ/μ` to the boxes of `removeRows λ i k / removeRows μ i k`. -/
def shiftEquiv {μ lam : YoungDiagram} {i k : ℕ} (h : EmptyRows μ lam i k) :
    Skew μ lam ≃ Skew (removeRows μ i k) (removeRows lam i k) where
  toFun b := ⟨rowShift i k b.1, rowShift_mem h b.2⟩
  invFun b := ⟨unshift i k b.1, unshift_mem b.2⟩
  left_inv b := Subtype.ext (unshift_rowShift (skew_row h b.2))
  right_inv b := Subtype.ext (rowShift_unshift i k b.1)

/-! ## Compatibility of `rowShift` with `step`, `cellWt` and `lowerI` -/

/-- For boxes `p`, `q` of `λ/μ`, `p = step d q` exactly when the same holds after `rowShift`. -/
theorem step_iff {μ lam : YoungDiagram} {i k : ℕ} (h : EmptyRows μ lam i k) (d : Dir)
    {p q : ℕ × ℕ} (hp : p ∈ lam.cells \ μ.cells) (hq : q ∈ lam.cells \ μ.cells) :
    rowShift i k p = step d (rowShift i k q) ↔ p = step d q := by
  have rp := skew_row h hp
  have rq := skew_row h hq
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have e : ∀ b : ℕ × ℕ, rowShift i 0 b = b := fun b => by
      simp only [rowShift, Nat.sub_zero]
      split_ifs <;> rfl
    rw [e, e]
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  dsimp only at rp rq
  rcases rp with rp | rp <;> rcases rq with rq | rq
  · have a : ¬ i ≤ p1 := by omega
    cases d <;> simp [rowShift, step, rp, rq, Prod.ext_iff]
  · cases d <;> simp [rowShift, step, rp, Nat.not_lt.2 (le_trans (Nat.le_add_right i k) rq),
      Prod.ext_iff] <;> omega
  · have hc := skew_col h hk hp hq rq rp
    dsimp only at hc
    cases d <;> simp [rowShift, step, rq, Nat.not_lt.2 (le_trans (Nat.le_add_right i k) rp),
      Prod.ext_iff] <;> omega
  · cases d <;> simp [rowShift, step, Nat.not_lt.2 (le_trans (Nat.le_add_right i k) rp),
      Nat.not_lt.2 (le_trans (Nat.le_add_right i k) rq), Prod.ext_iff] <;> omega

/-- `cellWt b = cellWt (rowShift i k b) + lowerI i b • wt2 0 k` on the rows `< i` and `≥ i + k`. -/
theorem cellWt_rowShift {i k : ℕ} {b : ℕ × ℕ} (hb : b.1 < i ∨ i + k ≤ b.1) :
    cellWt b = cellWt (rowShift i k b) + lowerI i b • wt2 0 k := by
  obtain ⟨r, c⟩ := b
  dsimp only at hb
  rcases hb with hb | hb
  · simp [rowShift, lowerI, hb, Nat.not_le.2 hb]
  · have h1 : ¬ r < i := by omega
    have h2 : i ≤ r := by omega
    simp only [rowShift, lowerI, h1, h2, if_false, if_true, one_smul, cellWt, wt2]
    ext t
    cases t
    · simp
    · simp [Nat.cast_sub (show k ≤ r by omega)]
    · simp

/-- `lowerI i b = lowerI i (rowShift i k b)` on the rows `< i` and `≥ i + k`. -/
theorem lowerI_rowShift {i k : ℕ} {b : ℕ × ℕ} (hb : b.1 < i ∨ i + k ≤ b.1) :
    lowerI i b = lowerI i (rowShift i k b) := by
  obtain ⟨r, c⟩ := b
  dsimp only at hb
  simp only [lowerI, rowShift]
  split_ifs <;> first | rfl | omega

end RowsAux

open RowsAux in
/-- Proof of `RowsMatchStatement` (Cor. 1.5 (i) of `window_germ_note.tex`, for `k` rows), with
the bijection `shiftEquiv`. -/
theorem rowsMatch : RowsMatchStatement := by
  intro μ lam i k h
  refine ⟨shiftEquiv h, fun b => rfl, ?_, fun b => cellWt_rowShift (skew_row h b.2),
    fun b => lowerI_rowShift (skew_row h b.2), ?_⟩
  · intro d
    ext p q
    simp only [Matrix.submatrix_apply, skewMat]
    exact if_congr (step_iff h d p.2 q.2) rfl rfl
  · intro hk d p q hpq
    have hpq' : p.1 = step d q.1 := by
      by_contra hne
      exact hpq (by simp [skewMat, hne])
    obtain ⟨⟨p1, p2⟩, hp⟩ := p
    obtain ⟨⟨q1, q2⟩, hq⟩ := q
    have hp' := unshift_mem hp
    have hq' := unshift_mem hq
    dsimp only at hpq' ⊢
    cases d
    · simp only [step, Prod.mk.injEq] at hpq'
      simp only [lowerI, hpq'.1]
    · simp only [step, Prod.mk.injEq] at hpq'
      obtain ⟨rfl, rfl⟩ := hpq'
      by_cases hq1 : q1 + 1 = i
      · exfalso
        subst hq1
        have := skew_col h hk hp' hq' (by simp [unshift]) (by simp [unshift])
        simp [unshift] at this
      · simp only [lowerI]
        split_ifs <;> first | rfl | omega

end Window

end

end UnionCorr
