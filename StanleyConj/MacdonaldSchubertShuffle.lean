import StanleyConj.MacdonaldSchubertMove

/-!
# Sum of the Hecke shuffles for two blocks

Induction on the number of active slots proves the polynomial identity
behind the grouping in (2) of `bottom_positions.md` (17 December 2026,
version `585b6fbf46c8`). No filling formula or geometric input is used.
-/

noncomputable section
open Finset MvPolynomial
namespace SymFun.ColumnSplit.Schubert

variable {n : ℕ}

/-- The initial segment of length zero is empty. -/
theorem slots_zero : slots n 0 = ∅ := by ext; simp

/-- All slots occur in the full segment. -/
theorem slots_self : slots n n = univ := by ext i; simp [i.isLt]

/-- Slots beyond the prefix do not affect the shuffle word. -/
theorem positionWord_congr {I J : Finset (Fin n)} {m : ℕ}
    (h : ∀ i : Fin n, i.val < m → (i ∈ I ↔ i ∈ J)) :
    positionWord I m = positionWord J m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have he : (I.filter (fun i => i.val < m)) = J.filter (fun i => i.val < m) := by
      ext i
      simp only [mem_filter]
      exact and_congr_left fun hi => h i (by omega)
    have hs : (∃ i ∈ I, i.val = m) ↔ ∃ i ∈ J, i.val = m := by
      constructor
      · rintro ⟨i,hi,him⟩; exact ⟨i,(h i (by omega)).mp hi,him⟩
      · rintro ⟨i,hi,him⟩; exact ⟨i,(h i (by omega)).mpr hi,him⟩
    rw [positionWord, positionWord, he, ih (fun i hi => h i (by omega))]
    simp only [hs]

/-- If the last slot is unselected, no operator is added. -/
theorem positionWord_skip {I : Finset (Fin n)} {m : ℕ} (hi : I ⊆ slots n m) :
    positionWord I (m+1) = positionWord I m := by
  have hn : ¬ ∃ i ∈ I, i.val = m := by
    rintro ⟨i,h,e⟩
    exact (mem_slots.mp (hi h)).ne e
  rw [positionWord]
  simp only [hn, ↓reduceIte]

/-- If the last slot is selected, the first operation moves a letter
from the end of the selected block to this slot. -/
theorem positionWord_take {I : Finset (Fin n)} {m : ℕ} (hm : m < n) (hi : I ⊆ slots n m) :
    positionWord (insert ⟨m,hm⟩ I) (m+1) = positionWord I m * move n I.card m := by
  let z : Fin n := ⟨m,hm⟩
  have hy : ∃ i ∈ insert z I, i.val = m := ⟨z, mem_insert_self .., rfl⟩
  have he : (insert z I).filter (fun i => i.val < m) = I := by
    ext i
    rw [mem_filter, mem_insert]
    exact ⟨fun ⟨h,h'⟩ => h.resolve_left (by intro e; subst i; exact lt_irrefl _ h'),
      fun h => ⟨Or.inr h, mem_slots.mp (hi h)⟩⟩
  have hw : positionWord (insert z I) m = positionWord I m := by
    apply positionWord_congr
    intro i h
    simp [z, Fin.ext_iff, h.ne]
  rw [positionWord, ite_eq_left hy, he, hw, move]

/-- A shuffle of two blocks, one of them empty, is the identity. -/
theorem positionWord_full {m : ℕ} (hm : m ≤ n) : positionWord (slots n m) m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [slots_succ hm, positionWord_take hm (Subset.refl _), ih (by omega),
      show (slots n m).card = m from prefix_card (by omega)]
    simp [move]

/-- With no selected letters the word is empty. -/
theorem positionWord_empty (n m : ℕ) : positionWord (∅ : Finset (Fin n)) m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [positionWord_skip (empty_subset _), ih]

/-- Localized sum of the normalized polynomial words. -/
def words (f : Alphabet n) (m j : ℕ) : Localized n :=
  ∑ I ∈ (slots n m).powersetCard j,
    algebraMap _ (Localized n) (macT^(j*(m-j)) • positionWord I m f)

/-- Splitting the sum of shuffles at the last slot gives the same
recurrence as `weighted_succ`. -/
theorem words_succ (f : Alphabet n) {m j : ℕ} (hm : m < n) (hj : j < m) :
    words f (m+1) (j+1) =
      scalar n macT ^ (j+1) * words f m (j+1) +
        words (macT^(m-j) • move n j m f) m j := by
  let z : Fin n := ⟨m,hm⟩
  have hz : z ∉ slots n m := by simp [z]
  rw [words, slots_succ hm, sum_last_slot hz, words, words, mul_sum]
  congr 1
  · refine sum_congr rfl fun I hi => ?_
    rw [positionWord_skip (mem_powersetCard.mp hi).1,
      show (m+1-(j+1)) = 1 + (m-(j+1)) by omega, mul_add, mul_one, pow_add,
      mul_smul, smul_eq_C_mul, map_mul, map_pow, map_pow]
    rfl
  · refine sum_congr rfl fun I hi => ?_
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hi
    rw [positionWord_take hm hs, hc, Module.End.mul_apply, map_smul (positionWord I m),
      smul_smul, Nat.add_sub_add_right, add_mul, one_mul, pow_add]

/-- The two-block shuffle formula for any equivariant table of localized
values with polynomial representative `f` at the initial subset. -/
theorem words_eq_weighted {m j : ℕ} (hm : m ≤ n) (hj : j ≤ m)
    {D : Table n} (h : Covariant D (slots n m)) {f : Alphabet n}
    (hf : algebraMap _ (Localized n) f = D (slots n j)) :
    words f m j = weighted D (slots n m) j := by
  induction m generalizing j D f with
  | zero =>
    have : j = 0 := by omega
    subst j
    rw [slots_zero] at hf
    simp [words, slots_zero, weighted, positionWord, crossing, hf]
  | succ m ih =>
    have hm' : m < n := hm
    by_cases he : j = m+1
    · subst j
      have hc : (slots n (m+1)).card = m+1 := prefix_card hm
      have hs : (slots n (m+1)).powersetCard (m+1) = {slots n (m+1)} :=
        by simpa only [hc] using powersetCard_self (slots n (m+1))
      simp [words, weighted, hs, positionWord_full hm, crossing, hf]
    cases j with
    | zero =>
      rw [slots_zero] at hf
      simp [words, weighted, positionWord_empty, crossing, hf]
    | succ j =>
      let z : Fin n := ⟨m,hm'⟩
      have hz : z ∉ slots n m := by simp [z]
      have h' := h
      rw [slots_succ hm'] at h'
      rw [words_succ f hm' (by omega), slots_succ hm', weighted_succ _ hz,
        ih hm'.le (by omega) (h.mono (slots_mono (by omega))) hf,
        ih hm'.le (by omega) (h'.branch hz) (move_spec (by omega) hm' h hf)]

end SymFun.ColumnSplit.Schubert
