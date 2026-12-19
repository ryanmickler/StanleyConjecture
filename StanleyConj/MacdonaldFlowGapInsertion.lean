import StanleyConj.SchurLittlewoodRichardson
import StanleyConj.MacdonaldFlowComponentGaps
import StanleyConj.ShiftedMacExistence

/-!
# Inserting arbitrary gaps between components of a skew diagram

Construction in §4 of `notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md`
(19 December 2026). A cut after column b extends the first ν′_b rows of
both diagrams. We prove that the translated growing columns have exactly
the old heights and exhaust the new growing columns.
-/

noncomputable section

open Finset UnionCorr.Windowing YoungDiagram MacCongruence.ShiftedInterp

namespace MacdonaldFlow.Component

variable {ν lam : YoungDiagram} (g : Gap ν lam → ℕ)

/-- Width added to row r in both partitions. -/
def extra (r : ℕ) : ℕ :=
  ∑ b : Gap ν lam, if r < ν.colLen (column ν lam b.val) then g b else 0

/-- Width inserted to the left of column c. -/
def beforeCol (c : ℕ) : ℕ :=
  ∑ b : Gap ν lam, if column ν lam b.val < c then g b else 0

/-- The extended partition. The row bound accommodates both original diagrams. -/
def expand (ρ : YoungDiagram) : YoungDiagram :=
  ydOfAntitone (fun r => ρ.rowLen r + extra g r) (by
    intro i j hij
    refine Nat.add_le_add (ρ.rowLen_anti _ _ hij) (sum_le_sum fun b _ => ?_)
    split_ifs <;> omega) (ρ.colLen 0 + ν.colLen 0)

/-- Exact row lengths, also above the last nonempty row. -/
theorem expand_row (ρ : YoungDiagram) (r : ℕ) :
    (expand g ρ).rowLen r = ρ.rowLen r + extra g r := by
  apply eq_of_forall_lt_iff
  intro c
  erw [← mem_iff_lt_rowLen, expand, mem_ydOfAntitone]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  by_contra! hr
  have he : extra g r = 0 := sum_eq_zero fun b _ => by
    have := ν.colLen_anti 0 (column ν lam b.val) (by omega)
    rw [ite_eq_right (by omega)]
  have hρ : (r,0) ∈ ρ := mem_iff_lt_rowLen.mpr (by omega)
  have := mem_iff_lt_colLen.mp hρ
  omega

/-- Adding the same widths preserves containment. -/
theorem expand_le (h : ν ≤ lam) : expand g ν ≤ expand g lam := by
  rintro ⟨r,c⟩ hc
  rw [mem_iff_lt_rowLen, expand_row] at hc ⊢
  exact lt_of_lt_of_le hc (Nat.add_le_add_right (rowLen_mono h r) _)

/-- Lower rows on a column contain all gaps to its left. -/
theorem before_le_extra {r c : ℕ} (hr : r < lam.colLen c) :
    beforeCol g c ≤ extra g r := by
  refine sum_le_sum fun b _ => ?_
  split_ifs with h h'
  · exact le_rfl
  · have := lam.colLen_anti (column ν lam b.val + 1) c h
    have := b.property.2
    omega
  all_goals omega

/-- Above a column of ν no gap at or to its right contributes. -/
theorem extra_le_before {r c : ℕ} (hr : ν.colLen c ≤ r) :
    extra g r ≤ beforeCol g c := by
  refine sum_le_sum fun b _ => ?_
  split_ifs with h h'
  · exact le_rfl
  · have := ν.colLen_anti c (column ν lam b.val) (by omega)
    omega
  all_goals omega

/-- A column at its translated position retains its height in each
partition between the endpoints. -/
theorem expand_col {ρ : YoungDiagram} (hl : ν ≤ ρ) (hu : ρ ≤ lam) (c : ℕ) :
    (expand g ρ).colLen (c + beforeCol g c) = ρ.colLen c := by
  apply eq_of_forall_lt_iff
  intro r
  rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen, expand_row]
  constructor
  · intro h
    by_contra! hr
    have := extra_le_before g ((colLen_mono hl c).trans hr)
    have hc : ¬ c < ρ.rowLen r := fun hc =>
      hr.not_gt (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hc))
    omega
  · intro hr
    exact Nat.add_lt_add_of_lt_of_le (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hr))
      (before_le_extra g (hr.trans_le (colLen_mono hu c)))

/-- The growing columns after insertion, in order. -/
def translated (i : Fin (growingColumns ν lam)) : ℕ :=
  column ν lam i + beforeCol g (column ν lam i)

/-- The translation is strictly increasing. -/
theorem translated_strict : StrictMono (translated g) := by
  intro i j hij
  have hc := (column ν lam).strictMono hij
  refine Nat.add_lt_add_of_lt_of_le hc (sum_le_sum fun b _ => ?_)
  split_ifs <;> omega

/-- Every growing column arises from a skew cell before translation. -/
theorem translated_image (h : ν ≤ lam) :
    univ.image (translated g) = colsOf (skew (expand g ν) (expand g lam)) := by
  ext d
  rw [mem_colsOf_skew, mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    rw [translated, expand_col g le_rfl h, expand_col g h le_rfl]
    exact column_grows ν lam i
  · intro hd
    let r := (expand g ν).colLen d
    have hr : r < (expand g lam).colLen d := hd
    have hu := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hr)
    have hl : ¬ d < (expand g ν).rowLen r := fun h' =>
      (lt_irrefl r) (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr h'))
    rw [expand_row] at hu hl
    let c := d - extra g r
    have hc : r < lam.colLen c :=
      mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by dsimp [c]; omega))
    have hv : ν.colLen c ≤ r := by
      by_contra! hh
      have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hh)
      dsimp [c] at this
      omega
    obtain ⟨i,hi⟩ := exists_column (hv.trans_lt hc)
    refine ⟨i,mem_univ _,?_⟩
    rw [translated, hi, le_antisymm (before_le_extra g hc) (extra_le_before g hv)]
    dsimp [c]
    omega

/-- Every nonnegative gap vector gives the column data required by the
kernel specialization, for the canonical successive component ratios. -/
theorem inserted_expand (h : ν ≤ lam) :
    Inserted ν lam (expand g ν) (expand g lam) (labels ν lam) g := by
  have hn : growingColumns ν lam = growingColumns (expand g ν) (expand g lam) := by
    unfold growingColumns
    rw [← translated_image g h, card_image_of_injective _ (translated_strict g).injective,
      card_univ, Fintype.card_fin]
    rfl
  have he (i) : column (expand g ν) (expand g lam) (Fin.cast hn i) = translated g i := by
    have eq : (fun j => translated g (Fin.cast hn.symm j)) =
        ⇑(column (expand g ν) (expand g lam)) := by
      apply orderEmbOfFin_unique rfl
      · intro j
        rw [← translated_image g h]
        exact mem_image_of_mem _ (mem_univ _)
      · exact (translated_strict g).comp (Fin.cast_strictMono _)
    rw [← eq]
    simp
  refine ⟨hn, ?_, ?_, ?_⟩
  · intro i
    rw [he]
    simp [translated, beforeCol, labels, shift, ite_mul]
  · intro i
    rw [he, translated, expand_col g le_rfl h]
  · intro i
    rw [he, translated, expand_col g h le_rfl]


/-- The inserted pair remains on Schur support. Apply the library
row-addition inequality with second triple (∅, δ, δ), where δ records
the added widths. Only positivity is needed. -/
theorem supported_expand {μ : YoungDiagram} (hs : SchurSupported μ ν lam) :
    SchurSupported μ (expand g ν) (expand g lam) := by
  let δ := expand g ⊥
  unfold SchurSupported at *
  apply lt_of_lt_of_le hs
  apply SchurFacts.lrCoeff_le_of_rowLen_add (μ₂ := ⊥) (ν₂ := δ) (lam₂ := δ) hs.ne'
  · simp [SchurFacts.lrCoeff_bot_left]
  · intro j
    simp [SchurFacts.rowLen_bot]
  · intro j
    simp [δ, expand_row, SchurFacts.rowLen_bot]
  · intro j
    simp [δ, expand_row, SchurFacts.rowLen_bot]

/-- Thus the inserted flow ambient exists at every gap, independently
of the outstanding compatibility of the component grading. -/
theorem presentation_expand {μ : YoungDiagram} (hm : 0 < μ.size) (hn : 0 < ν.size)
    (hs : SchurSupported μ ν lam) :
    Nonempty (Cone.Presentation μ (expand g ν) (expand g lam)) := by
  refine Cone.nonempty_presentation hm (lt_of_lt_of_le hn ?_) (supported_expand g hs)
  apply card_le_card
  rintro ⟨r,c⟩ hc
  rw [mem_cells, mem_iff_lt_rowLen, expand_row]
  exact lt_of_lt_of_le (mem_iff_lt_rowLen.mp hc) (Nat.le_add_right _ _)

end MacdonaldFlow.Component
