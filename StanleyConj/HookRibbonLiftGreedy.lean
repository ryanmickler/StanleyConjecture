import StanleyConj.HookRibbonLiftMiddle

/-!
# Choosing the two orders in one block

We prove the common-order assertion used in Lemma 6 of *Interval bounds
and changes of matching in the hook degeneration*, unpublished
`bdd_circular_intervals.md` at `52e4bc7`, §4. Instead of forming both
maxima in §3, Lemma 5, assign the largest remaining top letter to the
earliest eligible unused slot. Each threshold either has all eligible
slots filled or reduces to the preceding threshold. The opposite
comparison can then be applied directly.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {n m q t : ℕ} {X Y A B : ℕ → ℕ} {σ : Perm ℕ}

/-- The `n` slots are permuted among themselves. -/
theorem slot_lt (fix : ∀ i, n ≤ i → σ i = i) (ht : t < n) : σ t < n := by
  by_contra! ge
  have e := σ.injective (fix _ ge)
  omega

/-- The index at a slot of the permuted block also belongs to the block. -/
theorem input_lt (fix : ∀ i, n ≤ i → σ i = i) (ht : t < n) : σ.symm t < n := by
  by_contra! ge
  have e := fix _ ge
  rw [apply_symm_apply] at e
  omega

/-- Eligible positions for a physical threshold or a tied blank.
The list `A` gives slot capacities. -/
theorem hits_card (A : ℕ → ℕ) (q n : ℕ) :
    hits A q n = ((range n).filter (fun i => q ≤ A i)).card := by
  simp [hits]

/-- A greedy placement of the suffix from index `m` onward.
Letters have been indexed from smallest to largest. A later letter
gets priority over every earlier one at its eligible slots. -/
structure SuffixSlots (n m : ℕ) (X A : ℕ → ℕ) (σ : Perm ℕ) : Prop where
  /-- The permutation acts on the block. -/
  fixed : ∀ i, n ≤ i → σ i = i
  /-- Every chosen slot can accept its assigned letter. -/
  fits : ∀ i, m ≤ i → i < n → X i ≤ A (σ i)
  /-- Each assigned slot is the earliest then available. -/
  first : ∀ i, m ≤ i → i < n → ∀ j < i, X i ≤ A (σ j) → σ i < σ j

/-- When at least `n-m` slots are eligible, one is still unused after
assigning the `n-m-1` larger letters. -/
theorem SuffixSlots.choose (h : SuffixSlots n (m+1) X A σ) (hm : m < n)
    (enough : n-m ≤ hits A (X m) n) :
    ∃ i ≤ m, X m ≤ A (σ i) ∧ ∀ j ≤ m, X m ≤ A (σ j) → σ i ≤ σ j := by
  let D := (range (m+1)).filter (fun i => X m ≤ A (σ i))
  have nonempty : D.Nonempty := by
    by_contra no
    have sub : ((range n).filter fun z => X m ≤ A z) ⊆ (Ico (m+1) n).image σ := by
      intro z hz
      obtain ⟨lt,fits⟩ := mem_filter.mp hz
      have lo : m+1 ≤ σ.symm z := by
        by_contra! le
        exact no ⟨_,mem_filter.mpr ⟨mem_range.mpr le,by rwa [apply_symm_apply]⟩⟩
      exact mem_image.mpr ⟨_,mem_Ico.mpr ⟨lo,input_lt h.fixed (mem_range.mp lt)⟩,
        apply_symm_apply _ _⟩
    have card := (card_le_card sub).trans card_image_le
    rw [Nat.card_Ico,← hits_card] at card
    omega
  obtain ⟨i,hi,minimal⟩ := exists_min_image D σ nonempty
  obtain ⟨le,fits⟩ := mem_filter.mp hi
  exact ⟨i,Nat.le_of_lt_succ (mem_range.mp le),fits,fun j hj test =>
    minimal j (mem_filter.mpr ⟨mem_range.mpr (by omega),test⟩)⟩

/-- Extending the greedy assignment by one letter preserves the slots
already assigned and their priority. -/
theorem SuffixSlots.extend (h : SuffixSlots n (m+1) X A σ) (hm : m < n)
    (enough : n-m ≤ hits A (X m) n) : ∃ π, SuffixSlots n m X A π := by
  obtain ⟨i,le,ok,first⟩ := h.choose hm enough
  have small {x j : ℕ} (ix : i < x) (mx : m < x) (jx : j < x) : swap m i j < x := by
    rw [swap_apply_def]; split_ifs <;> omega
  refine ⟨(swap m i).trans σ,?_,?_,?_⟩
  · intro j hj
    rw [trans_apply,swap_apply_of_ne_of_ne (by omega) (by omega),h.fixed j hj]
  · intro j hj jn
    rw [trans_apply]
    rcases hj.eq_or_lt with rfl|lt
    · rw [swap_apply_left]; exact ok
    · rw [swap_apply_of_ne_of_ne (by omega) (by omega)]
      exact h.fits _ lt jn
  intro x mx xn j jx test
  rw [trans_apply] at test
  rw [trans_apply,trans_apply]
  rcases mx.eq_or_lt with rfl|lt
  · rw [swap_apply_left]
    have bound : swap m i j ≤ m := by rw [swap_apply_def]; split_ifs <;> omega
    have ne : i ≠ swap m i j := by
      intro e
      exact jx.ne' ((swap m i).injective ((swap_apply_left m i).trans e))
    exact lt_of_le_of_ne (first _ bound test) (σ.injective.ne ne)
  rw [swap_apply_of_ne_of_ne (by omega : x ≠ m) (by omega : x ≠ i)]
  exact h.first _ lt xn _ (small (by omega) lt jx) test

/-- The full block of top slots can be assigned in decreasing order
of the required letters. -/
theorem greedy_slots (enough : ∀ i < n, n-i ≤ hits A (X i) n) :
    ∃ σ, SuffixSlots n 0 X A σ := by
  suffices ∀ m ≤ n, ∃ σ, SuffixSlots n m X A σ from this 0 (Nat.zero_le _)
  intro m hm
  induction hm using Nat.decreasingInduction with
  | self => exact ⟨Equiv.refl _,fun _ _ => rfl,by intros; omega,by intros; omega⟩
  | of_succ m hm ih =>
    obtain ⟨σ,h⟩ := ih
    exact h.extend hm (enough m hm)

/-- If the current letter is not yet in the prefix, every slot in
the prefix eligible for it was assigned to a larger letter. -/
theorem SuffixSlots.full (h : SuffixSlots n 0 X A σ)
    (hq : q < n) (ht : t ≤ σ q) :
    hits A (X q) t ≤ countGE σ q t := by
  apply sum_le_sum
  intro z hz
  have less := (mem_range.mp hz).trans_le ht
  split
  next ok =>
    have le : q ≤ σ.symm z := by
      by_contra! low
      have bad := h.first _ (Nat.zero_le _) hq _ low (by rwa [apply_symm_apply])
      rw [apply_symm_apply] at bad
      omega
    rw [ite_eq_left le]
  next => exact Nat.zero_le _

/-- **Threshold transfer to the greedy top order.** If the chosen
letter is in the prefix, removing it reduces the obligation to the
next index. Otherwise the eligible slots are saturated. -/
theorem SuffixSlots.test (h : SuffixSlots n 0 X A σ)
    (total : ∀ y t, t ≤ n → hits B y t ≤ hits Y y n)
    (bounds : ∀ x < n, ∀ y t, t ≤ n → hits B y t ≤ hits A (X x) t + hits Y y x) :
    PrefixTest n σ Y B := by
  intro x hx y t ht
  induction hx using Nat.decreasingInduction with
  | self => exact (total _ _ ht).trans (Nat.le_add_left _ _)
  | of_succ x hx ih =>
    by_cases e : t ≤ σ x
    · exact (bounds _ hx _ _ ht).trans (Nat.add_le_add_right (h.full hx e) _)
    rw [countGE_drop,ite_eq_left (by omega : σ x < t)]
    rw [hits_succ] at ih
    split at ih <;> omega


/-- Dominating the index thresholds dominates the actual top-letter
thresholds, including ties from the blanks. -/
theorem SuffixSlots.upper {ρ : Perm ℕ} (h : SuffixSlots n 0 X A σ)
    (mon : ∀ i j, i ≤ j → j < n → X i ≤ X j) (fix : ∀ i, n ≤ i → ρ i = i)
    (le : PrefixLE 0 ρ σ) (q t : ℕ) (ht : t ≤ n) :
    hits (X ∘ ρ.symm) q t ≤ hits A q t := by
  let D := (range n).filter fun i => q ≤ X i
  let x := if hn : D.Nonempty then D.min' hn else n
  have iffX (i : ℕ) (hi : i < n) : q ≤ X i ↔ x ≤ i := by
    by_cases hn : D.Nonempty
    · simp only [x,hn,dite_eq_left]
      refine ⟨fun test => min'_le D i (mem_filter.mpr ⟨mem_range.mpr hi,test⟩),?_⟩
      exact fun le => (mem_filter.mp (min'_mem D hn)).2.trans (mon _ _ le hi)
    have no : ¬ q ≤ X i := fun e => hn ⟨_,mem_filter.mpr ⟨mem_range.mpr hi,e⟩⟩
    simp [x,hn,no,hi.not_ge]
  have e : hits (X ∘ ρ.symm) q t = countGE ρ x t := by
    apply sum_congr rfl
    intro i hi
    simp only [Function.comp_apply,iffX _ (input_lt fix ((mem_range.mp hi).trans_le ht))]
  rw [e]
  apply (le x (Nat.zero_le _) t).trans
  apply sum_le_sum
  intro i hi
  have lt := input_lt h.fixed ((mem_range.mp hi).trans_le ht)
  split
  next test =>
    have ok := ((iffX _ lt).mpr test).trans (h.fits _ (Nat.zero_le _) lt)
    rw [apply_symm_apply] at ok
    rw [ite_eq_left ok]
  next => exact Nat.zero_le _

/-- **One-block form of Lemma 6.** With pairs indexed by increasing
top letter `X`, let `Y` list the opposite right letters. Given the
block sizes, the two one-sided margins and the mixed inequalities,
there is a joint order with the required bounds at all thresholds.
It preserves every comparison that agrees in the two reading orders. -/
theorem block_orders (mon : ∀ i j, i ≤ j → j < n → X i ≤ X j)
    (enough : ∀ i < n, n-i ≤ hits A (X i) n)
    (total : ∀ y t, t ≤ n → hits B y t ≤ hits Y y n)
    (bounds : ∀ x < n, ∀ y t, t ≤ n → hits B y t ≤ hits A (X x) t + hits Y y x) :
    ∃ ρ : Perm ℕ, (∀ i, n ≤ i → ρ i = i) ∧
      (∀ q t, t ≤ n → hits (X ∘ ρ.symm) q t ≤ hits A q t) ∧
      (∀ q t, t ≤ n → hits B q t ≤ hits (Y ∘ ρ.symm) q t) ∧
      (∀ i j, i < j → j < n → Y j ≤ Y i → ρ i < ρ j) := by
  obtain ⟨σ,h⟩ := greedy_slots enough
  obtain ⟨ρ,g⟩ := (h.test total bounds).common_order h.fixed
  exact ⟨ρ,g.fixed,h.upper mon g.fixed g.upper,g.lower,g.shortest⟩

end SymFun.HookRibbon.Circular.Tours
