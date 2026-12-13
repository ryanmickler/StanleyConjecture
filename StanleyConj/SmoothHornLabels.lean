import StanleyConj.SmoothHornSections

/-!
# Splitting the repeated row and column labels

In §2 of `notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026), copies of each
positive row are divided between two blocks. Padding by empty rows lets
both blocks have the same rank. We construct the required permutations by
counting the occurrences of each row index, including a single label for
all empty rows.
-/

noncomputable section
namespace UnionCorr.StanleySmooth.Horn.Flags

variable {ι : Type} [Fintype ι] {n p q l : ℕ}

/-- The number of indices whose label is strictly below a given cutoff. -/
def below (f : ι → ℕ) (k : ℕ) : ℕ := ∑ i, if f i < k then 1 else 0

/-- Successive values of the counting function recover the cardinality
of each fibre. -/
theorem below_succ (f : ι → ℕ) (k : ℕ) :
    below f (k + 1) = below f k + Fintype.card {i // f i = k} := by
  rw [below, below, Fintype.card_subtype, ← Nat.cast_id (Finset.card _),
    ← Finset.sum_boole, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

/-- Equal counts below every cutoff give a permutation matching all labels. -/
theorem perm_of_below (f g : ι → ℕ) (h : ∀ k, below f k = below g k) :
    ∃ e : Equiv.Perm ι, ∀ i, g (e i) = f i := by
  have he (k : ℕ) : Fintype.card {i // f i = k} = Fintype.card {i // g i = k} := by
    apply Nat.add_left_cancel (n := below g k)
    rw [← below_succ, ← h, ← h, below_succ]
  let e := fun k => Fintype.equivOfCardEq (he k)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

/-- Each positive row has `p` successive copies. All padded positions use
the common label `l`, the number of positive rows. -/
def label (p l i : ℕ) : ℕ := min (i / p) l

/-- A block of rank `n` containing all the repeated rows has precisely
`p * k` labels below `k` until the cutoff passes the padding label. -/
theorem below_label (u : ι ≃ Fin n) (hp : 0 < p) (h : p * l ≤ n) (k : ℕ) :
    below (fun i => label p l (u i)) k = if k ≤ l then p * k else n := by
  unfold below
  rw [Equiv.sum_comp u (fun i => if label p l i < k then (1 : ℕ) else 0)]
  split
  next hk =>
    have hh := (Nat.mul_le_mul_left p hk).trans h
    have he : (Finset.range n).filter (fun i => label p l i < k) = Finset.range (p * k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, label, min_lt_iff,
        Nat.div_lt_iff_lt_mul hp, Nat.mul_comm k p]
      omega
    rw [Fin.sum_univ_eq_sum_range (fun i => if label p l i < k then (1 : ℕ) else 0),
      Finset.sum_boole, he, Finset.card_range, Nat.cast_id]
  next hk =>
    have he (i : Fin n) : label p l i < k := lt_of_le_of_lt (min_le_right _ _) (by omega)
    simp [he]

/-- When two multiplicities sum to the large multiplicity and each
smaller list fits, we may interleave the two lists by a permutation.
This includes all the empty rows of the two lists. -/
theorem interleave (u : ι ≃ Fin n) (U : ι ⊕ ι ≃ Fin (n+n))
    {t : ℕ} (hp : 0 < p) (hq : 0 < q) (ht : p + q = t)
    (h₁ : p * l ≤ n) (h₂ : q * l ≤ n) :
    ∃ e : Equiv.Perm (ι ⊕ ι),
      (∀ i, label t l (U (e (.inl i))) = label p l (u i)) ∧
      (∀ i, label t l (U (e (.inr i))) = label q l (u i)) := by
  subst t
  let f : ι ⊕ ι → ℕ := Sum.elim (fun i => label p l (u i)) (fun i => label q l (u i))
  let g : ι ⊕ ι → ℕ := fun i => label (p+q) l (U i)
  have h (k : ℕ) : below f k = below g k := by
    have he : below f k = below (fun i => label p l (u i)) k +
        below (fun i => label q l (u i)) k := Fintype.sum_sum_type _
    have h₃ : (p+q) * l ≤ n+n := by rw [Nat.add_mul]; omega
    rw [he, below_label u hp h₁, below_label u hq h₂, below_label U (by omega) h₃]
    split <;> simp [Nat.add_mul]
  obtain ⟨e, he⟩ := perm_of_below f g h
  exact ⟨e, fun i => he (.inl i), fun i => he (.inr i)⟩

end UnionCorr.StanleySmooth.Horn.Flags
