import StanleyConj.HookRibbonSchurMultiplicity
import StanleyConj.MacdonaldSchubertRows

/-!
# Hook support in terms of occupied rows

Combinatorial lemmas from HookRibbonAssignments, HookRibbonRowFlags and
HookRibbonSplitPaths for our *Individual Schubert contributions for a
hook input* (23 December 2026, unpublished), Theorem 1. -/

noncomputable section
open Finset YoungDiagram UnionCorr MacdonaldFlow SchurFacts
namespace SymFun.HookRibbon
variable {μ ρ lam : YoungDiagram} {m b : ℕ}

namespace Subdivision
/-- The corner and the leg give the full height of the hook. -/
theorem length_hookShape (r l : ℕ) : (hookShape r l).length = l+1 := by
  have h : ∀ i, i < (hookShape r l).length ↔ i ≤ l := by
    intro i
    change i < (hookShape r l).colLen 0 ↔ _
    rw [← YoungDiagram.mem_iff_lt_colLen, mem_hookShape_pair]
    omega
  have := h (l+1)
  have := h l
  omega
end Subdivision

namespace RowFlags
/-- A cell is skew precisely between the two row lengths. -/
private theorem mem_skew_iff {i j : ℕ} :
    (i,j) ∈ skewCells μ lam ↔ j < lam.rowLen i ∧ μ.rowLen i ≤ j := by
  simp only [skewCells, mem_sdiff, mem_cells, mem_iff_lt_rowLen, not_lt]

/-- Positive row lengths are exactly those below the diagram height. -/
private theorem row_pos {θ : YoungDiagram} {i : ℕ} :
    0 < θ.rowLen i ↔ i < θ.length := by
  rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen]
  rfl
/-- Counting row ends gives one row for each skew cell that does not
start a horizontal edge. -/
theorem growing_rows_add_edges (μ lam : YoungDiagram) :
    ((range lam.length).filter fun i => μ.rowLen i < lam.rowLen i).card +
      skewHEdges μ lam = (skewCells μ lam).card := by
  let P := fun c : ℕ × ℕ => (c.1,c.2+1) ∈ skewCells μ lam
  rw [add_comm]
  refine Eq.trans (congrArg (skewHEdges μ lam + ·) ?_)
    (card_filter_add_card_filter_not (s := skewCells μ lam) P)
  symm
  apply card_bij (fun c _ => c.1)
  · rintro ⟨i,j⟩ h
    simp only [mem_filter,P,mem_skew_iff] at h
    simp only [mem_filter, mem_range, ← row_pos]
    omega
  · rintro ⟨i,j⟩ h ⟨i',j'⟩ h' he
    simp only [mem_filter,P,mem_skew_iff] at h h'
    change i = i' at he
    subst i'
    exact Prod.ext rfl (by dsimp; omega)
  · intro i h
    obtain ⟨_,h⟩ := mem_filter.mp h
    refine ⟨(i,lam.rowLen i-1),?_,rfl⟩
    simp only [mem_filter,P,mem_skew_iff]
    omega
end RowFlags

namespace HookCut
open scoped Classical

/-- The common interlacing inequality forbids a skew square. -/
theorem no_square (h : ∀ i, lam.rowLen (i+1) ≤ μ.rowLen i + 1) : NoSquare μ lam := by
  rintro ⟨i,j⟩ hc _ _ hxy
  have hm : (i,j) ∉ μ.cells := (mem_sdiff.mp hc).2
  have hl : (i+1,j+1) ∈ lam.cells := (mem_sdiff.mp hxy).1
  rw [mem_cells,mem_iff_lt_rowLen] at hm hl
  have := h i
  omega

/-- If the horizontal strip is first, each upper end of a skew
vertical edge must be in the last strip. -/
theorem upper_end (hh : ρ ∈ hStrips μ m) {i j : ℕ} (hc : (i,j) ∈ skewCells μ lam)
    (hy : (i+1,j) ∈ skewCells μ lam) : (i+1,j) ∈ skewCells ρ lam := by
  refine mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,?_⟩
  have hm := (mem_sdiff.mp hc).2
  rw [mem_cells,mem_iff_lt_rowLen] at hm ⊢
  have := (mem_filter.mp hh).2.2 i
  omega

/-- A horizontal strip followed by a vertical strip forces both
the square obstruction and the leg bound. -/
theorem horizontal_bounds (hh : ρ ∈ hStrips μ m) (hv : lam ∈ vStrips ρ b) :
    NoSquare μ lam ∧ skewVEdges μ lam ≤ b := by
  obtain ⟨hs,hle,hw⟩ := (mem_vStrips_iff _ _ _).mp hv
  refine ⟨no_square fun i => (hw (i+1)).trans (Nat.succ_le_succ ((mem_filter.mp hh).2.2 i)),?_⟩
  have he : (skewCells ρ lam).card = b := by
    rw [skewCells,card_sdiff_of_subset (cells_subset_iff.mpr hle)]
    change lam.size - ρ.size = b
    omega
  rw [← he]
  unfold skewVEdges
  refine card_le_card_of_injOn (fun c => (c.1+1,c.2)) ?_ ?_
  · rintro ⟨i,j⟩ h
    exact upper_end hh (mem_filter.mp h).1 (mem_filter.mp h).2
  rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
  simpa using h
end HookCut

end SymFun.HookRibbon

namespace SymFun.HookRibbon
open ColumnSplit MacdonaldFlow SymFun.HookRibbon.Dilation

variable {P : YoungDiagram → SymFun QQt} {μ lam : YoungDiagram} {a b : ℕ}

/-- Under size matching, the hook support criterion in occupied-row
notation. When there is no square, each ribbon has one start. -/
theorem schurSupported_hook_iff_rows (hs : μ.size + (hookShape a b).size = lam.size) :
    SchurSupported μ (hookShape a b) lam ↔
      μ ≤ lam ∧ NoSquare μ lam ∧ b+1 ≤ growingRows μ lam ∧
        growingRows μ lam ≤ b + (starts μ lam).card := by
  rw [schurSupported_hook_iff]
  rw [size_hookShape] at hs
  have he := RowFlags.growing_rows_add_edges μ lam
  change growingRows μ lam + skewHEdges μ lam = _ at he
  have hsize (h : μ ≤ lam) : (skewCells μ lam).card = a + b + 1 := by
    rw [skewCells, card_sdiff_of_subset (cells_subset_iff.mpr h)]
    change lam.size - μ.size = _
    omega
  constructor
  · rintro ⟨hm,_,hn,ha,hb⟩
    have := card_starts hn
    have := hsize hm
    exact ⟨hm,hn,by omega,by omega⟩
  · rintro ⟨hm,hn,hr,hr'⟩
    have := card_starts hn
    have := hsize hm
    exact ⟨hm,by omega,hn,by omega,by omega⟩
/-- The individual hook support statement of *Individual Schubert
contributions for a hook input*, 23 December 2026 (unpublished),
"Positions and support", for the ordered formula. Proved in
`individualHookSupport_holds` in `MacdonaldSchubertHook`. -/
def IndividualHookSupport (hp : IsMacdonaldP macQ macT P) : Prop :=
  ∀ (μ lam : YoungDiagram) (a b : ℕ), μ.size + (hookShape a b).size = lam.size →
    ∀ S : Finset (Fin lam.length), schubertCoefficient hp μ (hookShape a b) lam S ≠ 0 →
      μ ≤ lam ∧ NoSquare μ lam ∧ b+1 ≤ growingRows μ lam ∧
        growingRows μ lam ≤ b + (starts μ lam).card
end SymFun.HookRibbon
