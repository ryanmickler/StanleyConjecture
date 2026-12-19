import StanleyConj.Hook21BddExclusions

/-!
# Exchanges involving the pivot

For the last two cases of §5 of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), a pivot and an upper square admit an explicit cheaper
replacement. Start with the odd matching, delete the edges between
the two zero demands, and insert the intervening even edges. In the
other direction, all but one even edge can be replaced by a pivot
and a diagonal square, which improves the secondary price.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Lattice.Balance

open Finset Subdivision

variable {m : ℕ} {F : Finset (Index m)}

/-- The pivot projects to the sum of the odd matching. -/
theorem odd_matching (m : ℕ) :
    (∑ i : Fin m, project m (atom (.inr (.inr i)))) =
      project m (atom (.inl (corner m))) := by
  simp_rw [project_odd]
  rw [project_atom, ray, vector, if_pos rfl]
  ext j
  cases j <;> simp [row, col, Finset.sum_apply, rational, trim, uniform, coord, unit,
    Pi.single_apply]

/-- The even matching has the same projection as the pivot. -/
theorem even_matching (m : ℕ) :
    (∑ i : Fin (m+1), project m (atom (.inr (.inl i)))) =
      project m (atom (.inl (corner m))) := by
  simp_rw [project_even]
  rw [project_atom, ray, vector, if_pos rfl]
  ext j
  cases j <;> simp [row, col, Finset.sum_apply, rational, trim, uniform, coord, unit,
    Pi.single_apply]

/-- If every odd edge in the interval from `i` through `j-1` is
available, the sum of those odd edges and the upper square is
represented by one fewer edge. The induction moves the row index
one step toward `j` and retains the edges outside the interval. -/
theorem replace_odd (S : Finset (Fin m)) (i j : Fin (m+1)) (h : i < j)
    (hs : ∀ a : Fin m, i ≤ a.castSucc → a.castSucc < j → a ∈ S) :
    ∃ y : Index m → ℚ, 0 ≤ y ∧
      project m y = (∑ a ∈ S, project m (atom (.inr (.inr a)))) - (row i + col j) ∧
      primary m y = 2 * (S.card : ℚ) - 2 := by
  induction S using Finset.strongInductionOn generalizing i
  rename_i S ih
  let a : Fin m := ⟨i.val, by omega⟩
  have ha : a.castSucc = i := Fin.ext rfl
  have hm : a ∈ S := hs a ha.ge (ha.symm ▸ h)
  have hj : a.succ ≤ j := by
    change i.val + 1 ≤ j.val
    exact h
  have he : (S.card : ℚ) = ((S.erase a).card : ℚ) + 1 := by
    exact_mod_cast (card_erase_add_one hm).symm
  rw [← add_sum_erase S _ hm, project_odd, ha, he]
  rcases hj.eq_or_lt with heq | hj
  · rw [← heq]
    refine ⟨∑ k ∈ S.erase a, atom (.inr (.inr k)), sum_nonneg (fun _ _ => atom_nonneg _), ?_, ?_⟩
    · rw [map_sum]; abel
    · rw [map_sum]
      simp only [primary_edge, sum_const, nsmul_eq_mul]
      ring
  · have hs' (k : Fin m) (hl : a.succ ≤ k.castSucc) (hu : k.castSucc < j) : k ∈ S.erase a := by
      have ht := lt_of_lt_of_le (show a.castSucc < a.succ from Fin.castSucc_lt_succ) hl
      exact mem_erase.mpr ⟨by rintro rfl; exact ht.false, hs k (ha ▸ ht.le) hu⟩
    obtain ⟨y, hy, hp, ht⟩ := ih (S.erase a) (erase_ssubset hm) a.succ hj hs'
    refine ⟨atom (.inr (.inl a.succ)) + y, add_nonneg (atom_nonneg _) hy, ?_, ?_⟩
    · rw [map_add, project_even, hp]; abel
    · rw [map_add, primary_edge, ht]; ring

/-- No strictly upper square can occur with the pivot on a minimizing
support. The replacement decreases the primary cost by two. -/
theorem Valid.no_pivot (h : Valid F) {i j : Fin (m+1)} (hi : Sum.inl (i,j) ∈ F)
    (hl : i < j) : Sum.inl (corner m) ∉ F := by
  intro hc
  obtain ⟨y, hy, he, hp⟩ := replace_odd univ i j hl (fun _ _ _ => mem_univ _)
  rw [odd_matching] at he
  have hh := (h.pair hc hi hy (by rw [map_add, project_square_atom (upper_ne hl),
    he, sub_eq_add_neg])).1
  rw [map_add, primary_pivot, primary_square (upper_ne hl), hp, card_univ,
    Fintype.card_fin] at hh
  linarith

/-- The even matching with one edge deleted is a pivot and a diagonal
square in projected coordinates. -/
theorem deleted_matching (i : Fin (m+1)) (hi : (i,i) ≠ corner m) :
    project m (∑ j ∈ univ.erase i, atom (.inr (.inl j))) =
      project m (atom (.inl (corner m)) + atom (.inl (i,i))) := by
  have he := even_matching m
  rw [← add_sum_erase univ _ (mem_univ i), project_even] at he
  rw [map_sum, map_add, project_square_atom hi, ← he]
  abel

/-- For a nonempty interior, at least two of the even edges are
absent from a minimizing support. Otherwise replacing all edges
except one lowers the secondary price from `-m` to `-(m+1)`. -/
theorem Valid.missing_even (h : Valid F) (hm : 0 < m) (i : Fin (m+1)) :
    ∃ j : Fin (m+1), j ≠ i ∧ Sum.inr (.inl j) ∉ F := by
  by_contra! hh
  have hi : (i,i) ≠ corner m := by
    intro he
    simp only [corner, Prod.mk.injEq] at he
    have hn := congrArg Fin.val (he.1.symm.trans he.2)
    simp at hn
    omega
  let S := (univ : Finset (Fin (m+1))).erase i
  have hs : S.card = m := by simp [S]
  let x := ∑ j ∈ S, atom (.inr (.inl j))
  have hx : active x ⊆ F := by
    refine active_subset.mpr fun k hk => ?_
    dsimp only [x]
    rw [Finset.sum_apply]
    apply sum_eq_zero
    intro j hj
    exact Pi.single_eq_of_ne (show k ≠ Sum.inr (.inl j) by
      rintro rfl; exact hk (hh j (mem_erase.mp hj).1)) _
  have ht := (h x _ (sum_nonneg fun _ _ => atom_nonneg _) hx
    (add_nonneg (atom_nonneg _) (atom_nonneg _)) (deleted_matching i hi)).2
  have he : primary m x = 2 * (m : ℚ) := by
    simp only [x, map_sum, primary_edge, sum_const, hs, nsmul_eq_mul]
    ring
  specialize ht (by rw [he, map_add, primary_pivot, primary_square hi]; ring)
  have hp : price penalty x = -(m : ℚ) := by
    simp [x, map_sum, penalty, weight, hs]
  rw [hp, map_add, price_atom, square_penalty hi] at ht
  simp [penalty, weight] at ht
  linarith

end UnionCorr.Zeta.HookFan.Lattice.Balance
