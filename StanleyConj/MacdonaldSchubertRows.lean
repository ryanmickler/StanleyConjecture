import StanleyConj.MacdonaldSchubertContainment

/-!
# The number of occupied rows for an individual contribution

The lower bound of *Individual Schubert contributions for a hook input*
(unpublished), "Positions and support" (23 December 2026) for arbitrary
second inputs. This proof counts a final vertical strip instead of
deleting unchanged rows.
-/

noncomputable section
open Finset YoungDiagram
namespace SymFun.ColumnSplit

/-- The number of output rows longer than the corresponding rows of the first input. -/
def growingRows (μ lam : YoungDiagram) : ℕ :=
  ((range lam.length).filter fun i => μ.rowLen i < lam.rowLen i).card

variable {P : YoungDiagram → SymFun QQt} {μ ρ ν lam : YoungDiagram}

/-- Every cell of a final vertical strip occurs in a distinct growing
row of the full skew diagram. -/
theorem vertical_le_growingRows {j : ℕ} (hm : μ ≤ ρ) (hv : lam ∈ vStrips ρ j) :
    j ≤ growingRows μ lam := by
  obtain ⟨he,hl,hr⟩ := (SchurFacts.mem_vStrips_iff _ _ _).mp hv
  have hs : lam.size ≤ ρ.size + growingRows μ lam := by
    rw [size_eq_sum_rowLen, size_eq_sum_rowLen ρ, growingRows, card_filter]
    have hh := MacNorm.sum_range_extend ρ id rfl (M := lam.length) (MacDual.colLen_le_of_le hl 0)
    simp only [id_eq] at hh
    rw [← hh, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := EnumerativeCombinatorics.rowLen_le_rowLen_of_le hm i
    have := hr i
    split <;> omega
  omega

/-- For arbitrary triples, each individual Schubert contribution
vanishes if fewer than `ν.length` rows grow from `μ` to `lam`. -/
theorem schubertCoefficient_zero_of_few_rows (hp : IsMacdonaldP macQ macT P)
    (h : growingRows μ lam < ν.length) (S : Finset (Fin lam.length)) :
    schubertCoefficient hp μ ν lam S = 0 := by
  by_contra hn
  obtain ⟨_,_,hm,hv,hj⟩ := Schubert.vertical_predecessor_of_ne hp (by omega) hn
  exact h.not_ge (hj.trans (vertical_le_growingRows hm hv))

end SymFun.ColumnSplit
