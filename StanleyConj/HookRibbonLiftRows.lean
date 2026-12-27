import StanleyConj.HookRibbonLiftGreedy
import StanleyConj.HookRibbonLiftBounds

/-!
# From physical interval bounds to the two block orders

We use the physical comparisons in *Interval bounds and changes of
matching in the hook degeneration*, unpublished
`bdd_circular_intervals.md` at `52e4bc7`, §4, Lemma 6, including the
perfect-label case in GPT Astra 6.3, *A Boolean interval partition of
the residual circular complex*, unpublished `residual_tour.md` at
`786eebf`, §4, Lemma 5. Physical rows start at 1 and every blank has row
0.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a t : ℕ} {P : Finset (LSite p)} {E : Perm ℕ} {X Y : ℕ → ℕ} {c : Bool}

/-- Top capacities of the outgoing grid, in target order. -/
def topSlots (P : Finset (LSite p)) (c : Bool) (t : ℕ) :=
  (exits P (!c)).symm t + 1 - p

/-- Right requirements of the incoming grid, in target order. -/
def rightSlots (P : Finset (LSite p)) (c : Bool) (t : ℕ) :=
  (exits P c).symm (2*p-1-t) + 1 - p

/-- At physical thresholds the top capacities are the ordinary
prefix counts in the outgoing grid. -/
theorem hits_top (P : Finset (LSite p)) (c : Bool) (v t : ℕ) :
    hits (topSlots P c) (v+1) t = countGE (exits P (!c)) (p+v) t := by
  apply sum_congr rfl
  intro i _
  unfold topSlots
  split_ifs <;> omega

/-- At physical thresholds the right requirements are complementary
to the prefix counts in the incoming grid. -/
theorem hits_right (P : Finset (LSite p)) (c : Bool) (s : ℕ) (ht : t ≤ p) :
    countGE (exits P c) (p+s) (2*p-t) + hits (rightSlots P c) (s+1) t = p-s := by
  induction t with
  | zero =>
    have h := right_count P c s (Nat.zero_le p)
    simpa [hits,height_bottom,exits] using h
  | succ t ih =>
    specialize ih (by omega)
    rw [show 2*p-t = 2*p-1-t+1 by omega,countGE_succ] at ih
    rw [show 2*p-(t+1) = 2*p-1-t by omega,hits_succ,rightSlots]
    split_ifs at ih ⊢ <;> omega

/-- The interval inequality compares the incoming prefix with the
capacity of the opposite top prefix and the internal arcs. -/
theorem IntervalBounds.slots (h : IntervalBounds P a E) (c : Bool) (s v : ℕ)
    (ht : t ≤ p) :
    hits (rightSlots P c) (s+1) t ≤ hits (topSlots P c) (v+1) t +
      physicalScore p a E c s v := by
  rw [hits_top]
  have := h c s v t ht
  have := hits_right P c s ht
  omega

/-- The full interval bounds all incoming prefixes by the total
number of physical starts of the requested colour and threshold. -/
theorem IntervalBounds.starts (h : IntervalBounds P a E) (c : Bool) (s : ℕ)
    (ht : t ≤ p) :
    hits (rightSlots P c) (s+1) t ≤ physicalScore p a E c s p := by
  have bound := h.slots c s p ht
  rw [hits_top] at bound
  have top := top_count P (!c) p ht
  rw [Nat.sub_eq_zero_of_le ht] at top
  unfold exits at bound
  omega

/-- The interval contributions in a list of pairs, with `X` the
top row and `Y` the opposite right row, both including zero blanks. -/
def rowCount (X Y : ℕ → ℕ) (p s v : ℕ) :=
  ∑ i ∈ range p, if s < Y i ∧ X i ≤ v then 1 else 0

/-- With the top rows ordered, an arc below the threshold at index
`t` has its top letter in the first `t` positions. -/
theorem rowCount_le
    (s : ℕ) (ht : t ≤ p) (v : ℕ) (cut : ∀ i < p, t ≤ i → v < X i) :
    rowCount X Y p s v ≤ hits Y (s+1) t := by
  let f := fun i => if s < Y i ∧ X i ≤ v then 1 else 0
  have same : (∑ i ∈ range t, f i) = rowCount X Y p s v := by
    apply sum_subset (range_mono ht)
    intro i hi h
    have := cut i (mem_range.mp hi) (by simpa using h)
    exact ite_eq_right (by omega)
  rw [← same]
  apply sum_le_sum
  intro i _
  unfold f
  split_ifs <;> omega

/-- The zero threshold includes all the letters, including blanks. -/
theorem hits_zero (f : ℕ → ℕ) (n : ℕ) : hits f 0 n = n := by simp [hits]

/-- If the suffix from `i` onward meets the threshold, its size
is bounded by the threshold count. -/
theorem hits_suffix {i : ℕ} (_hi : i < p) (mon : ∀ j k, j ≤ k → k < p → X j ≤ X k) :
    p-i ≤ hits X (X i) p := by
  rw [hits_card]
  have sub : Ico i p ⊆ (range p).filter fun k => X i ≤ X k := by
    intro k hk
    obtain ⟨l,r⟩ := mem_Ico.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr r,mon _ _ l r⟩
  simpa only [Nat.card_Ico] using card_le_card sub

/-- **From physical intervals to common orders.** In a block with
incoming colour `c`, list the pairs by increasing outgoing top row.
The physical counts of this list must agree with the diagram and
the other sources must complement these top letters. The interval
bounds alone then give both prefix comparisons and shortest order. -/
theorem IntervalBounds.row_orders (h : IntervalBounds P a E)
    (mon : ∀ i j, i ≤ j → j < p → X i ≤ X j)
    (count : ∀ s v, physicalScore p a E c s v = rowCount X Y p s v)
    (compl : ∀ v, hits X (v+1) p + physicalScore p a E (!c) v p = p-v) :
    ∃ ρ : Perm ℕ, (∀ i, p ≤ i → ρ i = i) ∧
      (∀ q t, t ≤ p → hits (X ∘ ρ.symm) q t ≤ hits (topSlots P c) q t) ∧
      (∀ q t, t ≤ p → hits (rightSlots P c) q t ≤ hits (Y ∘ ρ.symm) q t) ∧
      (∀ i j, i < j → j < p → Y j ≤ Y i → ρ i < ρ j) := by
  have full_le (x : ℕ) : hits X (X x) p ≤ hits (topSlots P c) (X x) p := by
    cases e : X x with
    | zero => rw [hits_zero,hits_zero]
    | succ v =>
      have full := hits_right P (!c) v (le_refl p)
      rw [show 2*p-p = p by omega] at full
      rw [hits_top]
      have := h.starts (!c) v (le_refl p)
      have := compl v
      omega
  apply block_orders mon
  · exact fun i hi => (hits_suffix hi mon).trans (full_le i)
  · intro y t ht
    cases y with
    | zero => simpa only [hits_zero] using ht
    | succ s =>
      have le := h.starts c s ht
      rw [count] at le
      exact le.trans (rowCount_le s le_rfl p (by intros; omega))
  intro x hx y t ht
  cases y with
  | zero =>
    rw [hits_zero,hits_zero]
    have lower := hits_suffix hx mon
    have comp := full_le x
    have lip (u : ℕ) (hu : t ≤ u) :
        hits (topSlots P c) (X x) u + t ≤ hits (topSlots P c) (X x) t + u := by
      induction hu with
      | refl => exact le_rfl
      | step hu ih => rw [hits_succ]; split <;> omega
    have := lip p ht
    omega
  | succ s =>
    cases ex : X x with
    | zero =>
      rw [hits_zero]
      have le : hits (rightSlots P c) (s+1) t ≤ t := by
        rw [hits_card]; exact (card_filter_le _ _).trans_eq (card_range _)
      exact le.trans (Nat.le_add_right _ _)
    | succ v =>
      have le := h.slots c s v ht
      rw [count] at le
      exact le.trans (Nat.add_le_add_left
        (rowCount_le s hx.le v (fun i hi xi => by have := mon _ _ xi hi; omega)) _)

end SymFun.HookRibbon.Circular.Tours
