import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Block ranks from minors of opposite matchings

An argument for the rank comparison in *Exact prefix and circular counts*, §5
(unpublished `prefix_count.md` at `6ea539c`). The two lists of arrows have the same
size, an upper bound on the rank of one matrix. Each sublist gives a nonzero minor.
To compare counts on a component, take the first list inside it and the second list
outside. A single zero off-diagonal block makes the resulting minor block triangular.
Interchanging the lists proves equality.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Matrix

variable {p a : ℕ} {K : Type*} [Field K]
  {M : Matrix (Fin p) (Fin p) K} {E F : Finset (Fin p × Fin p)}

/-- The square submatrix selected by arrows `(column, row)`. Both
the rows and columns are indexed by the arrows themselves. -/
def arrowMatrix {R : Type*} (M : Matrix (Fin p) (Fin p) R) (E : Finset (Fin p × Fin p)) :
    Matrix (↥E) (↥E) R := M.submatrix (fun e => e.val.2) (fun e => e.val.1)

/-- Every submatching selects a nonzero minor. This is the condition
on the matrix over the field at a nonzero value of the parameter. -/
def MatchingMinors (M : Matrix (Fin p) (Fin p) K) (E : Finset (Fin p × Fin p)) : Prop :=
  ∀ U ⊆ E, (arrowMatrix M U).det ≠ 0

/-- Two nonzero minors with a zero rectangular block between them
give a nonzero minor of the sum of their sizes. No separate
injectivity conditions on the row and column lists are needed. -/
theorem add_card_le_rank (hE : (arrowMatrix M E).det ≠ 0) (hF : (arrowMatrix M F).det ≠ 0)
    (h0 : ∀ e ∈ E, ∀ f ∈ F, M e.2 f.1 = 0) : E.card + F.card ≤ M.rank := by
  let r : (↥E ⊕ ↥F) → Fin p := Sum.elim (fun e => e.val.2) (fun f => f.val.2)
  let c : (↥E ⊕ ↥F) → Fin p := Sum.elim (fun e => e.val.1) (fun f => f.val.1)
  let B : Matrix (↥F) (↥E) K := M.submatrix (fun f => f.val.2) (fun e => e.val.1)
  have h : M.submatrix r c = fromBlocks (arrowMatrix M E) 0 B (arrowMatrix M F) := by
    ext (e | f) (u | v)
    · rfl
    · exact h0 e.val e.property v.val v.property
    · rfl
    · rfl
  have hdet : (M.submatrix r c).det ≠ 0 := by
    rw [h, det_fromBlocks_zero₁₂]
    exact mul_ne_zero hE hF
  have hr := M.rank_submatrix_le r c
  rw [rank_of_det_ne_zero hdet, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hr
  exact hr

/-- Given the rank bound and the full second matching, taking the
first matching on the chosen columns cannot increase the count. -/
theorem MatchingMinors.count_le (hE : MatchingMinors M E) (hF : MatchingMinors M F)
    (hr : M.rank ≤ a) (hf : F.card = a) (C : Finset (Fin p))
    (h0 : ∀ e ∈ E, e.1 ∈ C → ∀ i ∉ C, M e.2 i = 0) :
    (E.filter (fun e => e.1 ∈ C)).card ≤ (F.filter (fun f => f.1 ∈ C)).card := by
  have hl := (add_card_le_rank
    (hE _ (filter_subset (fun e => e.1 ∈ C) E))
    (hF _ (filter_subset (fun f => f.1 ∉ C) F))
    (fun e he f h => h0 e (mem_filter.mp he).1 (mem_filter.mp he).2 f.1
      (mem_filter.mp h).2)).trans hr
  have hc := card_filter_add_card_filter_not (s := F) (fun f => f.1 ∈ C)
  omega

/-- Opposite full matching lists have equal counts on a common block.
Only the rows used by those lists need to vanish off the block. -/
theorem MatchingMinors.balance (hE : MatchingMinors M E) (hF : MatchingMinors M F)
    (hr : M.rank ≤ a) (he : E.card = a) (hf : F.card = a) (C : Finset (Fin p))
    (h₁ : ∀ e ∈ E, e.1 ∈ C → ∀ i ∉ C, M e.2 i = 0)
    (h₂ : ∀ e ∈ F, e.1 ∈ C → ∀ i ∉ C, M e.2 i = 0) :
    (E.filter (fun e => e.1 ∈ C)).card = (F.filter (fun f => f.1 ∈ C)).card :=
  le_antisymm (hE.count_le hF hr hf C h₁) (hF.count_le hE hr he C h₂)

end SymFun.HookRibbon.Circular.Tours
