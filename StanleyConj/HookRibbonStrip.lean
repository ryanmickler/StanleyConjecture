import StanleyConj.HookRibbonWindow
import StanleyConj.MacHPieri
import StanleyConj.MacVerticalPieriCell

/-!
# Rows and columns of a skew diagram without squares

Let `ν ⊆ λ` and suppose that `λ/ν` contains no square of four cells. Its edge-connected
components are ribbons. We describe them by their rows and columns, with rows counted upwards
from zero and columns counted to the right from zero.

* An active row or column meets `λ/ν` (`actRows`, `actCols`).
* A top row is an active row `i` with `λ_{i+1} ≤ ν_i`. It is the top row of a component, and the
  first cell of that component is `(i, ν_i)` (`tops`).
* A bottom row is an active row `i` with `i = 0` or `λ_i ≤ ν_{i-1}`. It is the bottom row of a
  component, and the last cell of that component is `(i, λ_i - 1)` (`bots`).
* A linked column is an active column with a horizontal edge to the column on its left
  (`linkCols`).

An intermediate diagram `ν ⊆ ρ ⊆ λ`, with `ρ/ν` a vertical and `λ/ρ` a horizontal strip
(`Mid`), is determined by the set of top rows `i` whose cell `(i, ν_i)` is not in `ρ`. We collect
the facts about these sets that the product of the two Pieri coefficients needs.

This is the combinatorial part of §2 of Codex's `bdd_hook_ribbons.md` (12 December 2026,
`52e4bc7`), unpublished and ours. The description by rows and the splittings below were written
by Claude on 23 December 2026.
-/

open YoungDiagram Finset

namespace SymFun.HookRibbon

/-- The cell `(i, c)` is in `σ` exactly when `i` is less than the height of column `c`, and
exactly when `c` is less than the length of row `i`. -/
theorem lt_col_iff_lt_row (σ : YoungDiagram) (i c : ℕ) : i < σ.colLen c ↔ c < σ.rowLen i := by
  rw [← mem_iff_lt_colLen, ← mem_iff_lt_rowLen]

/-- Containment of diagrams compares the lengths of the rows. -/
theorem rowLen_mono_diagram {σ τ : YoungDiagram} (h : σ ≤ τ) (i : ℕ) : σ.rowLen i ≤ τ.rowLen i :=
  EnumerativeCombinatorics.rowLen_le_rowLen_of_le h i

/-- **The ribbon condition.** The diagram `ν` is contained in `λ`, and `λ_{i+1} ≤ ν_i + 1` for
every row `i`. The second condition says that `λ/ν` contains no square of four cells. -/
structure Rib (ν lam : YoungDiagram) : Prop where
  /-- Containment. -/
  le : ν ≤ lam
  /-- Consecutive rows of `λ/ν` have at most one common column. -/
  step : ∀ i, lam.rowLen (i + 1) ≤ ν.rowLen i + 1

/-- **An intermediate diagram of the double Pieri rule**: `ρ/ν` is a vertical strip and `λ/ρ` is a
horizontal strip. -/
structure Mid (ν ρ lam : YoungDiagram) : Prop where
  /-- `ν ⊆ ρ`. -/
  le_left : ν ≤ ρ
  /-- `ρ ⊆ λ`. -/
  le_right : ρ ≤ lam
  /-- `ρ/ν` is a vertical strip. -/
  vert : ∀ i, ρ.rowLen i ≤ ν.rowLen i + 1
  /-- `λ/ρ` is a horizontal strip. -/
  horiz : ∀ i, lam.rowLen (i + 1) ≤ ρ.rowLen i

section Sets

variable (ν lam : YoungDiagram)

/-- The rows that meet `λ/ν`. -/
def actRows : Finset ℕ := (range lam.length).filter fun i => ν.rowLen i < lam.rowLen i

/-- The top rows of the components of `λ/ν`. -/
def tops : Finset ℕ := (actRows ν lam).filter fun i => lam.rowLen (i + 1) ≤ ν.rowLen i

/-- The active rows that are not the top row of their component. -/
def inner : Finset ℕ := (actRows ν lam).filter fun i => ¬ lam.rowLen (i + 1) ≤ ν.rowLen i

/-- The bottom rows of the components of `λ/ν`. -/
def bots : Finset ℕ :=
  (actRows ν lam).filter fun i => i = 0 ∨ lam.rowLen i ≤ ν.rowLen (i - 1)

/-- The columns that meet `λ/ν`. -/
def actCols : Finset ℕ := (range (lam.rowLen 0)).filter fun c => ν.colLen c < lam.colLen c

/-- The active columns with a horizontal edge to the column on their left. -/
def linkCols : Finset ℕ :=
  (actCols ν lam).filter fun c => c ≠ 0 ∧ ν.colLen (c - 1) < lam.colLen c

/-- The columns of the first cells of the components. -/
def firstCols : Finset ℕ := (tops ν lam).image ν.rowLen

/-- The columns of the last cells of the components. -/
def lastCols : Finset ℕ := (bots ν lam).image fun e => lam.rowLen e - 1

end Sets

variable {ν ρ lam : YoungDiagram}

/-- A row is active exactly when `λ` is longer than `ν` there. -/
theorem mem_actRows {i : ℕ} : i ∈ actRows ν lam ↔ ν.rowLen i < lam.rowLen i := by
  rw [actRows, mem_filter, mem_range, YoungDiagram.length, and_iff_right_iff_imp]
  intro h
  rw [lt_col_iff_lt_row]
  omega

/-- A column is active exactly when `λ` is higher than `ν` there. -/
theorem mem_actCols {c : ℕ} : c ∈ actCols ν lam ↔ ν.colLen c < lam.colLen c := by
  rw [actCols, mem_filter, mem_range, and_iff_right_iff_imp]
  intro h
  rw [← lt_col_iff_lt_row]
  omega

/-- Membership in the set of top rows. -/
theorem mem_tops {i : ℕ} :
    i ∈ tops ν lam ↔ ν.rowLen i < lam.rowLen i ∧ lam.rowLen (i + 1) ≤ ν.rowLen i := by
  rw [tops, mem_filter, mem_actRows]

/-- Membership in the set of active rows that are not top rows. -/
theorem mem_inner {i : ℕ} :
    i ∈ inner ν lam ↔ ν.rowLen i < lam.rowLen i ∧ ν.rowLen i < lam.rowLen (i + 1) := by
  rw [inner, mem_filter, mem_actRows, not_le]

/-- Membership in the set of bottom rows. -/
theorem mem_bots {i : ℕ} :
    i ∈ bots ν lam ↔
      ν.rowLen i < lam.rowLen i ∧ (i = 0 ∨ lam.rowLen i ≤ ν.rowLen (i - 1)) := by
  rw [bots, mem_filter, mem_actRows]

/-- Membership in the set of linked columns. -/
theorem mem_linkCols {c : ℕ} :
    c ∈ linkCols ν lam ↔ c ≠ 0 ∧ ν.colLen (c - 1) < lam.colLen c := by
  rw [linkCols, mem_filter, mem_actCols, and_iff_right_iff_imp]
  exact fun h => (ν.colLen_anti _ _ (Nat.sub_le c 1)).trans_lt h.2

/-- The active rows are the top rows and the inner rows. -/
theorem actRows_eq : actRows ν lam = tops ν lam ∪ inner ν lam :=
  (filter_union_filter_not_eq _ _).symm

/-- Top rows and inner rows are disjoint. -/
theorem disjoint_tops_inner : Disjoint (tops ν lam) (inner ν lam) :=
  disjoint_filter_filter_not _ _ _

/-- An active row is a bottom row, or the row above an inner row. -/
theorem actRows_eq_bots : actRows ν lam = bots ν lam ∪ (inner ν lam).image (· + 1) := by
  ext i
  rw [mem_union, mem_image, mem_actRows, mem_bots]
  constructor
  · intro h
    by_cases hb : i = 0 ∨ lam.rowLen i ≤ ν.rowLen (i - 1)
    · exact Or.inl ⟨h, hb⟩
    · right
      obtain ⟨h0, h1⟩ := not_or.mp hb
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      refine ⟨j, mem_inner.mpr ?_, rfl⟩
      have := lam.rowLen_anti j (j + 1) (Nat.le_succ j)
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h1
      omega
  · rintro (h | ⟨j, hj, rfl⟩)
    · exact h.1
    · have := mem_inner.mp hj
      have := ν.rowLen_anti j (j + 1) (Nat.le_succ j)
      omega

/-- No bottom row is directly above an inner row. -/
theorem disjoint_bots_inner_succ : Disjoint (bots ν lam) ((inner ν lam).image (· + 1)) := by
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨j, hj', rfl⟩ := mem_image.mp hj
  have h1 := (mem_bots.mp hi).2
  have h2 := (mem_inner.mp hj').2
  simp only [Nat.add_sub_cancel] at h1
  omega

/-- There are as many bottom rows as top rows: one of each for every component. -/
theorem card_bots : (bots ν lam).card = (tops ν lam).card := by
  have h1 := congrArg card (actRows_eq (ν := ν) (lam := lam))
  have h2 := congrArg card (actRows_eq_bots (ν := ν) (lam := lam))
  rw [card_union_of_disjoint disjoint_tops_inner] at h1
  rw [card_union_of_disjoint disjoint_bots_inner_succ,
    card_image_of_injective _ (add_left_injective 1)] at h2
  omega

/-- At a top row `i` the column `ν_i` of the first cell has height `i + 1` in `λ`. -/
theorem colLen_first {i : ℕ} (h : i ∈ tops ν lam) : lam.colLen (ν.rowLen i) = i + 1 := by
  obtain ⟨h1, h2⟩ := mem_tops.mp h
  have h3 := (lt_col_iff_lt_row lam i (ν.rowLen i)).mpr h1
  have h4 := mt (lt_col_iff_lt_row lam (i + 1) (ν.rowLen i)).mp (by omega)
  omega

/-- Different top rows have different first columns. -/
theorem first_inj : Set.InjOn ν.rowLen (tops ν lam : Set ℕ) := by
  intro i hi j hj h
  have h1 := colLen_first hi
  have h2 := colLen_first hj
  rw [h] at h1
  omega

/-- At a bottom row `e` the column `λ_e - 1` of the last cell has height `e` in `ν`. -/
theorem colLen_last {e : ℕ} (h : e ∈ bots ν lam) : ν.colLen (lam.rowLen e - 1) = e := by
  obtain ⟨h1, h2⟩ := mem_bots.mp h
  have h3 := mt (lt_col_iff_lt_row ν e (lam.rowLen e - 1)).mp (by omega)
  rcases h2 with rfl | h2
  · omega
  · have h4 := lt_col_iff_lt_row ν (e - 1) (lam.rowLen e - 1)
    have h5 := h4.mpr (by omega)
    omega

/-- Different bottom rows have different last columns. -/
theorem last_inj : Set.InjOn (fun e => lam.rowLen e - 1) (bots ν lam : Set ℕ) := by
  intro i hi j hj h
  have h1 := colLen_last hi
  have h2 := colLen_last hj
  dsimp only at h
  rw [h] at h1
  omega

/-- An active column is linked to the column on its left, or contains the first cell of a
component. -/
theorem actCols_eq : actCols ν lam = linkCols ν lam ∪ firstCols ν lam := by
  ext c
  rw [mem_union, mem_actCols, mem_linkCols, firstCols, mem_image]
  constructor
  · intro h
    by_cases hc : c ≠ 0 ∧ ν.colLen (c - 1) < lam.colLen c
    · exact Or.inl hc
    · right
      set i := lam.colLen c - 1 with hi
      have h1 := (lt_col_iff_lt_row lam i c).mp (by omega)
      have h2 := mt (lt_col_iff_lt_row lam (i + 1) c).mpr (by omega)
      have h3 := mt (lt_col_iff_lt_row ν i c).mpr (by omega)
      have h4 : c ≤ ν.rowLen i := by
        by_cases h0 : c = 0
        · omega
        · have h5 : ¬ ν.colLen (c - 1) < lam.colLen c := fun h => hc ⟨h0, h⟩
          have := (lt_col_iff_lt_row ν i (c - 1)).mp (by omega)
          omega
      exact ⟨i, mem_tops.mpr (by omega), by omega⟩
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact (ν.colLen_anti _ _ (Nat.sub_le c 1)).trans_lt h.2
    · have h1 := colLen_first hi
      have h2 := mt (lt_col_iff_lt_row ν i (ν.rowLen i)).mp (lt_irrefl _)
      omega

/-- The first column of a component is not linked to the column on its left. -/
theorem disjoint_link_first : Disjoint (linkCols ν lam) (firstCols ν lam) := by
  rw [disjoint_left]
  intro c hc hf
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hf
  obtain ⟨h0, h1⟩ := mem_linkCols.mp hc
  rw [colLen_first hi] at h1
  have := (lt_col_iff_lt_row ν i (ν.rowLen i - 1)).mpr (by omega)
  omega

/-- An active column contains the last cell of a component, or is directly left of a linked
column. -/
theorem actCols_eq_last :
    actCols ν lam = lastCols ν lam ∪ (linkCols ν lam).image (· - 1) := by
  ext c
  rw [mem_union, mem_actCols, lastCols, mem_image, mem_image]
  constructor
  · intro h
    by_cases hc : ν.colLen c < lam.colLen (c + 1)
    · exact Or.inr ⟨c + 1, mem_linkCols.mpr ⟨Nat.succ_ne_zero c, by simpa using hc⟩, by simp⟩
    · left
      set e := ν.colLen c with he
      have h1 := (lt_col_iff_lt_row lam e c).mp (by omega)
      have h2 := mt (lt_col_iff_lt_row lam e (c + 1)).mpr (by omega)
      have h3 := mt (lt_col_iff_lt_row ν e c).mpr (by omega)
      refine ⟨e, mem_bots.mpr ⟨by omega, ?_⟩, by omega⟩
      by_cases h0 : e = 0
      · exact Or.inl h0
      · have := (lt_col_iff_lt_row ν (e - 1) c).mp (by omega)
        omega
  · rintro (⟨e, he, rfl⟩ | ⟨d, hd, rfl⟩)
    · rw [colLen_last he, lt_col_iff_lt_row]
      have := (mem_bots.mp he).1
      omega
    · exact (mem_linkCols.mp hd).2.trans_le (lam.colLen_anti _ _ (Nat.sub_le d 1))

/-- The last column of a component is not directly left of a linked column. -/
theorem disjoint_last_link : Disjoint (lastCols ν lam) ((linkCols ν lam).image (· - 1)) := by
  rw [disjoint_left]
  intro c hc hd
  obtain ⟨e, he, rfl⟩ := mem_image.mp hc
  obtain ⟨d, hd', h⟩ := mem_image.mp hd
  obtain ⟨h0, h1⟩ := mem_linkCols.mp hd'
  rw [h, colLen_last he, lt_col_iff_lt_row] at h1
  have := (mem_bots.mp he).1
  omega

/-- The shift to the left is injective on linked columns, which are positive. -/
theorem link_inj : Set.InjOn (· - 1) (linkCols ν lam : Set ℕ) := by
  intro c hc d hd h
  have h1 := (mem_linkCols.mp hc).1
  have h2 := (mem_linkCols.mp hd).1
  dsimp only at h
  omega

end SymFun.HookRibbon
