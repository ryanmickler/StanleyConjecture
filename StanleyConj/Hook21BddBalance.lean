import StanleyConj.Hook21BddMatching

/-!
# Balance of the full minimizing supports

This finishes the sign count of §5 of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026). If an upper square occurs, the pivot is absent and
one even pair can be dropped by equality of the side totals. Without
an upper square at least two even edges are missing, so the possible
pivot still leaves at most `m` negative labels. Both sign bounds are
equalities on a full support.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Lattice

open Finset Subdivision

namespace Balance

variable {m : ℕ} {F : Finset (Index m)}

/-- An upper square in row `i` forces the column at `i` to vanish on
the negative labels. The equality of side totals recovers the omitted
row coordinate from the other pairs. -/
theorem negative_card_upper (hf : Valid F) (hi : Independent (project m) F)
    {i j : Fin (m+1)} (ha : Sum.inl (i,j) ∈ F) (hl : i < j) :
    (negative F).card ≤ m := by
  have hp := hf.no_pivot ha hl
  apply rank_bound hi (filter_subset _ F) i.succAbove i.succAbove
  intro x hx he
  have hu (k : Fin (m+1)) (hk : k ≠ i) : U k x = 0 ∧ V k x = 0 := by
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hk
    exact even_zero hf hp hx _ (he a)
  have hv (k : Fin (m+1)) : V k x = 0 := by
    by_cases hk : k = i
    · subst k
      exact price_zero hx (upper_column_zero hf hp ha hl)
    · exact (hu k hk).2
  have hr : U i x = 0 := by
    have ht := totals x
    rw [sum_eq_single i (fun k _ hk => (hu k hk).1) (by simp), sum_eq_zero (fun k _ => hv k)] at ht
    exact ht
  ext a
  cases a with
  | inl a =>
    rw [project_row]
    by_cases he : a.castSucc = i
    · rw [he]; exact hr
    · exact (hu _ he).1
  | inr a => rw [project_col]; exact hv _

/-- Without an upper square, all negative labels belong to the pivot
and the even matching. Two omitted edges give the required bound. -/
theorem negative_card_edges (hm : 0 < m) (hf : Valid F)
    (h : ∀ i j : Fin (m+1), Sum.inl (i,j) ∈ F → ¬i < j) :
    (negative F).card ≤ m := by
  obtain ⟨a, _, ha⟩ := hf.missing_even hm 0
  obtain ⟨b, hba, hb⟩ := hf.missing_even hm a
  let S := ((univ : Finset (Fin (m+1))).erase a).erase b
  let d := fun j : Fin (m+1) => (Sum.inr (.inl j) : Index m)
  have hs : negative F ⊆ insert (.inl (corner m)) (S.image d) := by
    intro z hz
    obtain ⟨hz, hn⟩ := mem_filter.mp hz
    rcases z with ⟨i,j⟩ | i | i
    · by_cases he : (i,j) = corner m
      · rw [he]; exact mem_insert_self _ _
      · rw [weight, if_neg he] at hn
        dsimp only at hn
        have := h i j hz
        omega
    · have hia : i ≠ a := by rintro rfl; contradiction
      have hib : i ≠ b := by rintro rfl; contradiction
      exact mem_insert_of_mem (mem_image.mpr ⟨i, by simp [S, hia, hib], rfl⟩)
    · simp [weight] at hn
  have hc : S.card = m - 1 := by
    rw [show S = ((univ : Finset (Fin (m+1))).erase a).erase b from rfl,
      card_erase_of_mem (by simp [hba]), card_erase_of_mem (mem_univ a), card_univ,
      Fintype.card_fin]
    omega
  apply (card_le_card hs).trans
  have h₁ := card_insert_le (Sum.inl (corner m) : Index m) (S.image d)
  have h₂ : (S.image d).card ≤ S.card := card_image_le
  omega

/-- Every independent minimizing family on a nonempty interior path
has at most `m` negative labels. -/
theorem negative_card (hm : 0 < m) (hf : Valid F) (hi : Independent (project m) F) :
    (negative F).card ≤ m := by
  by_cases h : ∃ i j : Fin (m+1), Sum.inl (i,j) ∈ F ∧ i < j
  · obtain ⟨_, _, ha, hl⟩ := h
    exact negative_card_upper hf hi ha hl
  push Not at h
  exact negative_card_edges hm hf fun i j hij => not_lt.mpr (h i j hij)

end Balance

/-- With `m+2` active columns, each full minimizing support contains
`m+1` labels of each sign. The separate matching bounds are sharp since
they sum to the full dimension `2(m+1)`. Reversing the negative labels
therefore cancels the common sign `(-1)^(m+1)` in the Macdonald window. -/
theorem signCounts_holds (m : ℕ) : SignCounts m := by
  intro F
  obtain ⟨hf, hc⟩ := F.property
  have hv := Balance.valid_cell hf
  have hp := Balance.positive_card hv hf.independent
  have hn := Balance.negative_card (Nat.succ_pos _) hv hf.independent
  have ht : (Balance.negative F.val).card + (Balance.positive F.val).card = F.val.card :=
    card_filter_add_card_filter_not (s := F.val) (fun i => weight i < 0)
  change (Balance.negative F.val).card = m+1
  omega

end UnionCorr.Zeta.HookFan.Lattice
