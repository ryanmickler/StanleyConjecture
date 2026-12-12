import StanleyConj.ShiftedTableau

/-!
# Removing a common corner

Rows and columns start at zero. The two lengths at an addable position
(t,j) are j and t, respectively. Deletion leaves every other row length
and every other column height unchanged.
-/

namespace ShiftedJack
open YoungDiagram Finset
variable {μ ν lam η β γ : YoungDiagram} {b : ℕ × ℕ} {i j t : ℕ}

/-- The corner itself belongs to the diagram. -/
theorem Corner.mem (h : Corner μ b) : b ∈ μ :=
  mem_iff_lt_rowLen.mpr (show b.2 < μ.rowLen b.1 by rw [h.1]; omega)

/-- The smaller shape is obtained by removing the indicated corner. -/
structure Cut (μ η : YoungDiagram) (b : ℕ × ℕ) : Prop where
  corner : Corner μ b
  cells : η.cells = μ.cells.erase b

/-- Removing a maximal cell preserves downward closure. -/
theorem Corner.exists_cut (h : Corner μ b) : ∃ η, Cut μ η b := by
  refine ⟨⟨μ.cells.erase b,?_⟩,h,rfl⟩
  intro a c hca ha
  rw [mem_coe, mem_erase] at ha ⊢
  refine ⟨?_,μ.isLowerSet hca ha.2⟩
  rintro rfl
  apply ha.1
  obtain ⟨hx,hy⟩ := Prod.le_def.mp hca
  have hx' := mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl hy ha.2)
  have hy' := mem_iff_lt_rowLen.mp (μ.up_left_mem hx le_rfl ha.2)
  rw [h.2] at hx'
  rw [h.1] at hy'
  exact Prod.ext (by omega) (by omega)

/-- Membership after removing the corner. -/
theorem Cut.mem (h : Cut μ η b) {c : ℕ × ℕ} : c ∈ η ↔ c ≠ b ∧ c ∈ μ := by
  rw [← mem_cells,h.cells,mem_erase,mem_cells]

/-- The reduced diagram is contained in the original one. -/
theorem Cut.sub (h : Cut μ η b) : η ≤ μ := fun _ hc => (h.mem.mp hc).2

/-- The removed cell is absent. -/
theorem Cut.absent (h : Cut μ η b) : b ∉ η := fun he => (h.mem.mp he).1 rfl

/-- Restoring the corner recovers the cell set. -/
theorem Cut.insert (h : Cut μ η b) : insert b η.cells = μ.cells := by
  rw [h.cells,insert_erase h.corner.mem]

/-- Deletion subtracts one from the size. -/
theorem Cut.size (h : Cut μ η b) : μ.size = η.size+1 := by
  unfold YoungDiagram.size
  rw [← h.insert,card_insert_of_notMem h.absent]

/-- If one diagram contains the other, containment persists after deleting
the same box from both. -/
theorem Cut.le_iff (h : Cut μ η b) (g : Cut lam γ b) : μ ≤ lam ↔ η ≤ γ := by
  constructor
  · intro H c hc
    exact g.mem.mpr ⟨(h.mem.mp hc).1,H (h.sub hc)⟩
  · intro H c hc
    by_cases e : c = b
    · exact e.symm ▸ g.corner.mem
    exact g.sub (H (h.mem.mpr ⟨e,hc⟩))

/-- The row length at the deletion site. -/
theorem Cut.row (h : Cut μ η (t,j)) : η.rowLen t = j := by
  have hu : ¬ j < η.rowLen t := fun he => h.absent (mem_iff_lt_rowLen.mpr he)
  have hl : μ.rowLen t = j+1 := h.corner.1
  by_contra hn
  have he : (t,η.rowLen t) ∈ η :=
    h.mem.mpr ⟨by simp [hn],mem_iff_lt_rowLen.mpr (by omega)⟩
  exact lt_irrefl _ (mem_iff_lt_rowLen.mp he)

/-- The column height at the deletion site. -/
theorem Cut.col (h : Cut μ η (t,j)) : η.colLen j = t := by
  have hu : ¬ t < η.colLen j := fun he => h.absent (mem_iff_lt_colLen.mpr he)
  have hl : μ.colLen j = t+1 := h.corner.2
  by_contra hn
  have he : (η.colLen j,j) ∈ η :=
    h.mem.mpr ⟨by simp [hn],mem_iff_lt_colLen.mpr (by omega)⟩
  exact lt_irrefl _ (mem_iff_lt_colLen.mp he)

/-- Other row lengths are unchanged. -/
theorem Cut.row_eq (h : Cut μ η (t,j)) (hi : i ≠ t) : μ.rowLen i = η.rowLen i := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with he|he
  · exact lt_irrefl _ (mem_iff_lt_rowLen.mp (h.sub (mem_iff_lt_rowLen.mpr he)))
  · exact lt_irrefl _ (mem_iff_lt_rowLen.mp
      (h.mem.mpr ⟨by simp [hi],mem_iff_lt_rowLen.mpr he⟩))

/-- Other column heights are unchanged. -/
theorem Cut.col_eq (h : Cut μ η (t,j)) (hi : i ≠ j) : μ.colLen i = η.colLen i := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with he|he
  · exact lt_irrefl _ (mem_iff_lt_colLen.mp (h.sub (mem_iff_lt_colLen.mpr he)))
  · exact lt_irrefl _ (mem_iff_lt_colLen.mp
      (h.mem.mpr ⟨by simp [hi],mem_iff_lt_colLen.mpr he⟩))

/-- A position in the common row and column, either present (e=1)
or absent (e=0). -/
structure Site (μ : YoungDiagram) (t j e : ℕ) : Prop where
  small : e ≤ 1
  row : μ.rowLen t = j+e
  col : μ.colLen j = t+e

/-- Before a cut the site is removable. -/
theorem Cut.before (h : Cut μ η (t,j)) : Site μ t j 1 :=
  ⟨le_rfl,h.corner.1,h.corner.2⟩

/-- After a cut the site is addable. -/
theorem Cut.after (h : Cut μ η (t,j)) : Site η t j 0 :=
  ⟨by decide,h.row,h.col⟩

end ShiftedJack
