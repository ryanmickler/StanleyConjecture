import StanleyConj.Hook21BddRank

/-!
# The two matching projections for the sign count

In §5 of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), the positive
labels use the odd matching and the negative labels use the even one.
When the matching edge is present, the two coordinates agree on all
labels of that sign. Otherwise at most one coordinate occurs among
the square labels, by the order of their row and column sets.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Lattice.Balance

open Finset Subdivision

variable {m : ℕ} {F : Finset (Index m)} {x : Index m → ℚ}

/-- The unreversed labels of a support. The weights are odd on
ordinary squares and have absolute value one on edges. -/
def positive (F : Finset (Index m)) := F.filter fun a => ¬weight a < 0

/-- The reversed labels of a support. -/
def negative (F : Finset (Index m)) := F.filter fun a => weight a < 0

/-- An unreversed square is an ordinary lower or diagonal square. -/
theorem positive_square {i j : Fin (m+1)} (h : Sum.inl (i,j) ∈ positive F) :
    Sum.inl (i,j) ∈ F ∧ (i,j) ≠ corner m ∧ j ≤ i := by
  obtain ⟨ha, hb⟩ := mem_filter.mp h
  rw [weight] at hb
  split at hb
  · omega
  next hn =>
    dsimp only at hb
    exact ⟨ha, hn, by omega⟩

/-- If the odd edge is absent, every nonzero row coordinate at this
pair comes from a positive square in this row. -/
private theorem positive_row (u : Fin m) (he : Sum.inr (.inr u) ∉ F)
    {a : Index m} (ha : a ∈ positive F) (h : (vector a).1 u.castSucc ≠ 0) :
    ∃ j, Sum.inl (u.castSucc,j) ∈ positive F := by
  rcases a with ⟨i,j⟩ | i | i
  · rw [(square_entries (positive_square ha).2.1 _ u.succ).1] at h
    have hi : u.castSucc = i := Classical.byContradiction fun hn => h (by simp [hn])
    exact ⟨j, hi.symm ▸ ha⟩
  · simp [positive, weight] at ha
  · have hi : u ≠ i := by rintro rfl; exact he (mem_filter.mp ha).1
    simp [vector, oddVec, pairVec, unit, hi] at h

/-- If the odd edge is absent, a nonzero column coordinate at this
pair comes from a positive square in this column. -/
private theorem positive_col (u : Fin m) (he : Sum.inr (.inr u) ∉ F)
    {a : Index m} (ha : a ∈ positive F) (h : (vector a).2 u.succ ≠ 0) :
    ∃ i, Sum.inl (i,u.succ) ∈ positive F := by
  rcases a with ⟨i,j⟩ | i | i
  · rw [(square_entries (positive_square ha).2.1 u.castSucc _).2] at h
    have hj : u.succ = j := Classical.byContradiction fun hn => h (by simp [hn])
    exact ⟨i, hj.symm ▸ ha⟩
  · simp [positive, weight] at ha
  · have hi : u ≠ i := by rintro rfl; exact he (mem_filter.mp ha).1
    simp [vector, oddVec, pairVec, unit, hi] at h

/-- On the positive labels, zero sum at a pair of the odd matching
forces both coordinates to vanish. -/
theorem odd_zero (hf : Valid F) (hx : active x ⊆ positive F) (u : Fin m)
    (he : U u.castSucc x + V u.succ x = 0) :
    U u.castSucc x = 0 ∧ V u.succ x = 0 := by
  apply pair_zero hx _ _ _ he
  by_cases hu : Sum.inr (.inr u) ∈ F
  · right; right
    rintro (⟨i,j⟩ | i | i) ha
    · obtain ⟨hi, hn, hl⟩ := positive_square ha
      have h₁ : u.castSucc ≠ i := by rintro rfl; exact hf.no_odd_row hi hl hu
      have h₂ : u.succ ≠ j := by rintro rfl; exact hf.no_odd_col hi hl hu
      obtain ⟨hr, hc⟩ := square_entries hn u.castSucc u.succ
      simp [hr, hc, h₁, h₂]
    · simp [positive, weight] at ha
    · simp [vector, oddVec, pairVec, unit, Pi.single_apply]
  · by_contra! h
    obtain ⟨⟨a, ha, hra⟩, ⟨d, hd, hcd⟩, _⟩ := h
    obtain ⟨j, hj⟩ := positive_row u hu ha hra
    obtain ⟨i, hi⟩ := positive_col u hu hd hcd
    obtain ⟨ha, hn, hl⟩ := positive_square hj
    obtain ⟨hb, hm, hk⟩ := positive_square hi
    exact (show u.castSucc < u.succ from Fin.castSucc_lt_succ).not_ge
      (hf.lower hn hm ha hb hl hk)

/-- Each independent minimizing support has at most `m` positive labels. -/
theorem positive_card (hf : Valid F) (hi : Independent (project m) F) :
    (positive F).card ≤ m := by
  apply rank_bound hi (filter_subset _ F) Fin.castSucc Fin.succ
  intro x hx he
  ext u
  cases u with
  | inl i => rw [project_row]; exact (odd_zero hf hx i (he i)).1
  | inr i => rw [project_col]; exact (odd_zero hf hx i (he i)).2

/-- With the pivot excluded, a reversed square is strictly upper. -/
theorem negative_square (hp : Sum.inl (corner m) ∉ F) {i j : Fin (m+1)}
    (h : Sum.inl (i,j) ∈ negative F) : Sum.inl (i,j) ∈ F ∧ i < j := by
  obtain ⟨ha, hb⟩ := mem_filter.mp h
  have hn : (i,j) ≠ corner m := fun he => hp (he ▸ ha)
  rw [weight, if_neg hn] at hb
  dsimp only at hb
  exact ⟨ha, by omega⟩

/-- If neither the pivot nor the even edge is present, the only
possible contribution to this row comes from an upper square. -/
private theorem negative_row (hp : Sum.inl (corner m) ∉ F) (u : Fin (m+1))
    (he : Sum.inr (.inl u) ∉ F) {a : Index m} (ha : a ∈ negative F)
    (h : (vector a).1 u ≠ 0) : ∃ j, Sum.inl (u,j) ∈ negative F := by
  rcases a with ⟨i,j⟩ | i | i
  · rw [(square_entries (upper_ne (negative_square hp ha).2) _ u).1] at h
    have hi : u = i := Classical.byContradiction fun hn => h (by simp [hn])
    exact ⟨j, hi.symm ▸ ha⟩
  · have hi : u ≠ i := by rintro rfl; exact he (mem_filter.mp ha).1
    simp [vector, evenVec, pairVec, unit, hi] at h
  · simp [negative, weight] at ha

/-- With an upper square in row `u`, all negative labels have zero
column coordinate at `u`. -/
theorem upper_column_zero (hf : Valid F) (hp : Sum.inl (corner m) ∉ F)
    {u j : Fin (m+1)} (hi : Sum.inl (u,j) ∈ F) (hl : u < j)
    (a : Index m) (ha : a ∈ negative F) : (vector a).2 u = 0 := by
  rcases a with ⟨k,l⟩ | k | k
  · obtain ⟨hk, hkl⟩ := negative_square hp ha
    have hn := (hf.upper hi hk hl hkl).ne
    rw [(square_entries (upper_ne hkl) u u).2, if_neg hn, neg_zero]
  · have hn : u ≠ k := by rintro rfl; exact hf.no_even_row hi hl (mem_filter.mp ha).1
    simp [vector, evenVec, pairVec, unit, hn]
  · simp [negative, weight] at ha

/-- In the absence of a pivot, zero sum at a pair of the even
matching forces both coordinates of a negative combination to vanish. -/
theorem even_zero (hf : Valid F) (hp : Sum.inl (corner m) ∉ F)
    (hx : active x ⊆ negative F) (u : Fin (m+1)) (he : U u x + V u x = 0) :
    U u x = 0 ∧ V u x = 0 := by
  apply pair_zero hx _ _ _ he
  by_cases hu : Sum.inr (.inl u) ∈ F
  · right; right
    rintro (⟨i,j⟩ | i | i) ha
    · obtain ⟨hi, hl⟩ := negative_square hp ha
      have h₁ : u ≠ i := by rintro rfl; exact hf.no_even_row hi hl hu
      have h₂ : u ≠ j := by rintro rfl; exact hf.no_even_col hi hl hu
      obtain ⟨hr, hc⟩ := square_entries (upper_ne hl) u u
      simp [hr, hc, h₁, h₂]
    · simp [vector, evenVec, pairVec, unit]
    · simp [negative, weight] at ha
  · by_cases h : ∀ a ∈ negative F, (vector a).1 u = 0
    · exact Or.inl h
    push Not at h
    obtain ⟨a, ha, he⟩ := h
    obtain ⟨j, hj⟩ := negative_row hp u hu ha he
    obtain ⟨hi, hl⟩ := negative_square hp hj
    exact Or.inr (Or.inl (upper_column_zero hf hp hi hl))

end UnionCorr.Zeta.HookFan.Lattice.Balance
