import StanleyConj.HookRibbonConnectedPin

/-!
# Rank arguments for extending a prescribed independent interval

For §4 of *A common complement from two rank tests*, unpublished
`common_complement.md` at `91c3699`. These arguments require no cyclic
interval basis test.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A I K B : Finset ℕ} {R : Finset ℕ → ℕ} {j : ℕ}

/-- A normalized rank with the unit bound is at most cardinality. -/
theorem UnitRank.le_card (u : UnitRank R) (zero : R ∅ = 0) (I : Finset ℕ) :
    R I ≤ I.card := by
  simpa [zero] using u ∅ I

/-- An independent set meets each subset in at most its rank. -/
theorem UnitRank.inter_le (u : UnitRank R) (ind : R B = B.card) (I : Finset ℕ) :
    (B ∩ I).card ≤ R I := by
  have := u I B
  have := card_sdiff_add_card_inter B I
  omega

/-- Every subset of an independent set is independent. -/
theorem UnitRank.indep_subset (u : UnitRank R) (zero : R ∅ = 0)
    (ind : R B = B.card) (sub : I ⊆ B) : R I = I.card := by
  apply le_antisymm (u.le_card zero I)
  simpa [inter_eq_right.mpr sub] using u.inter_le ind I

/-- If j is spanned by K, it is spanned by every superset of K. -/
theorem Rank.span_mono (r : Rank R) (sub : K ⊆ I) (span : R (insert j K) = R K) :
    R (insert j I) = R I := by
  have le := r.sub (insert j K) I
  rw [insert_union,union_eq_right.mpr sub,span] at le
  have := r.mono (show K ⊆ insert j K ∩ I from subset_inter (subset_insert _ _) sub)
  have := r.mono (subset_insert j I)
  omega

/-- Extend K to a basis of A by retaining each new point just when
the rank increases. The extension need not follow a cyclic order. -/
theorem Rank.extend_basis (r : Rank R) (u : UnitRank R) (sub : K ⊆ A) (ind : R K = K.card) :
    ∃ B, K ⊆ B ∧ B ⊆ A ∧ R B = B.card ∧ B.card = R A := by
  have aux (S : Finset ℕ) : ∃ B, K ⊆ B ∧ B ⊆ K ∪ S ∧ R B = B.card ∧ B.card = R (K ∪ S) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨K,Subset.refl _,subset_union_left,ind,by simp [ind]⟩
    | @insert z S _ ih =>
      obtain ⟨B,kb,bs,bi,full⟩ := ih
      rw [union_insert]
      by_cases eq : R (insert z (K ∪ S)) = R (K ∪ S)
      · exact ⟨B,kb,bs.trans (subset_insert _ _),bi,full.trans eq.symm⟩
      have ne : R (insert z B) ≠ R B := fun e => eq (r.span_mono bs e)
      have out : z ∉ B := fun h => ne (by rw [insert_eq_of_mem h])
      have := r.mono (subset_insert z B)
      have := r.mono (insert_subset_insert z bs)
      have := u.insert_le (K ∪ S) z
      refine ⟨insert z B,kb.trans (subset_insert _ _),insert_subset_insert _ bs,?_,?_⟩ <;>
        rw [card_insert_of_notMem out] <;> omega
  simpa only [union_eq_right.mpr sub] using aux A

end SymFun.HookRibbon.Circle
