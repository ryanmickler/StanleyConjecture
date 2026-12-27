import StanleyConj.HookRibbonLiftOpen

/-!
# The fixed blank contribution to the length

We count the fixed paths in GPT Astra 6.3, *A Boolean interval partition
of the residual circular complex*, unpublished `residual_tour.md` at
`786eebf`, §1, Lemma 1. Agreement with the order of the blanks at each
end suffices for this part of the calculation.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a i j : ℕ} {E σ τ : Perm ℕ}

/-- A fixed path contributes one exactly for inputs to its right
ending to its left. The two blank-order conditions exclude a double
reversal. -/
theorem CutOrders.fixed_pair (h : CutOrders p a E σ τ)
    (bx : ∀ i j, i < j → j < p → σ i < σ j)
    (by' : ∀ i j, i < j → j < p → τ i < τ j)
    (hi : i < p) (ne : i ≠ a) (hj : j < 2*p) :
    pairCost E σ i j + (if E i < E j then 1 else 0) = (if i < j then 1 else 0) := by
  have fixed := (h.fixed i hi ne).1
  have ex := E.injective
  have ord (l : E i < E j) : σ i < σ j := by
    have ei := slot_lt h.outside hj
    have left := (h.meet i (by omega) (2*p-1-E i)).mpr (by omega)
    have right := (h.meet j hj (2*p-1-E j)).mpr (by omega)
    have := by' (2*p-1-E j) (2*p-1-E i) (by omega) (by omega)
    omega
  rcases lt_trichotomy i j with lt|rfl|lt
  · have := ex.ne lt.ne
    have := σ.injective.ne lt.ne
    unfold pairCost directedCost
    split_ifs <;> omega
  · simp [pairCost,directedCost]
  have := bx j i lt hi
  have := h.blank_input (lt.trans hi)
  unfold pairCost directedCost
  split_ifs <;> omega

/-- Sum over the second path. The two endpoint counts differ
by the displacement `p` of the fixed path. -/
theorem CutOrders.fixed_sum (h : CutOrders p a E σ τ)
    (bx : ∀ i j, i < j → j < p → σ i < σ j)
    (by' : ∀ i j, i < j → j < p → τ i < τ j)
    (hi : i < p) (ne : i ≠ a) :
    (∑ j ∈ range (2*p), pairCost E σ i j) = p := by
  have count (u : ℕ) : (∑ j ∈ range (2*p), if u < j then 1 else 0) = 2*p-(u+1) := by
    rw [← countGE_refl]
    apply sum_congr rfl
    intro j _
    rw [show (Equiv.refl ℕ).symm j = j from rfl]
    split_ifs <;> omega
  have sum := sum_congr (s₁ := range (2*p)) rfl
    (fun j hj => h.fixed_pair bx by' hi ne (mem_range.mp hj))
  rw [sum_add_distrib,reindex_rows (perm_range h.outside)
    (fun j => if E i < j then 1 else 0),count,count,(h.fixed _ hi ne).1] at sum
  omega

/-- Extract the fixed rows and columns of a symmetric matrix
whose fixed-by-fixed submatrix vanishes. -/
theorem sum_without_fixed {D N : Finset ℕ} (sub : D ⊆ N) {f : ℕ → ℕ → ℕ}
    (sym : ∀ i j, f i j = f j i)
    (zero : ∀ i ∈ N \ D, ∀ j ∈ N \ D, f i j = 0)
    (row : ∀ i ∈ N \ D, (∑ j ∈ N, f i j) = p) :
    (∑ i ∈ N, ∑ j ∈ N, f i j) =
      (∑ i ∈ D, ∑ j ∈ D, f i j) + 2*((N \ D).card * p) := by
  have left : (∑ i ∈ N \ D, ∑ j ∈ N, f i j) = (N \ D).card * p := by
    rw [sum_congr rfl row]
    simp
  have right : (∑ i ∈ D, ∑ j ∈ N \ D, f i j) = (N \ D).card * p := by
    rw [sum_comm,← left]
    apply sum_congr rfl
    intro i hi
    rw [← sum_sdiff sub (f := f i),sum_eq_zero (zero _ hi),zero_add]
    exact sum_congr rfl fun j _ => sym _ _
  have total := sum_sdiff sub (f := fun i => ∑ j ∈ N, f i j)
  rw [left] at total
  have split : (∑ i ∈ D, ∑ j ∈ N, f i j) =
      (∑ i ∈ D, ∑ j ∈ N \ D, f i j) + ∑ i ∈ D, ∑ j ∈ D, f i j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (sum_sdiff sub).symm
  rw [split,right] at total
  omega

/-- All fixed blank pairs contribute a constant to the double
inversion count, independent of the matching on the extended line. -/
theorem CutOrders.fixed_split (h : CutOrders p a E σ τ)
    (bx : ∀ i j, i < j → j < p → σ i < σ j)
    (by' : ∀ i j, i < j → j < p → τ i < τ j) :
    (∑ i ∈ range (2*p), ∑ j ∈ range (2*p), pairCost E σ i j) =
      (∑ i ∈ extendedInputs p a, ∑ j ∈ extendedInputs p a, pairCost E σ i j) +
        2*(((range (2*p)) \ extendedInputs p a).card * p) := by
  have sub : extendedInputs p a ⊆ range (2*p) := fun _ hi => mem_range.mpr (mem_extendedInputs.mp hi).1
  have blank : ∀ i ∈ range (2*p) \ extendedInputs p a, i < p ∧ i ≠ a := by
    intro z hz
    simp only [mem_sdiff,mem_range,mem_extendedInputs,onLine] at hz
    omega
  apply sum_without_fixed sub (pairCost_symm E σ)
  · intro x hx y hy
    obtain ⟨lx,nx⟩ := blank _ hx
    obtain ⟨ly,ny⟩ := blank _ hy
    have e := h.fixed_pair bx by' lx nx (show y < 2*p by omega)
    rw [(h.fixed _ lx nx).1,(h.fixed _ ly ny).1] at e
    split_ifs at e <;> omega
  intro x hx
  exact h.fixed_sum bx by' (blank _ hx).1 (blank _ hx).2

end SymFun.HookRibbon.Circular.Tours
