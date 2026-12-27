import StanleyConj.HookRibbonToursExitCounts
import StanleyConj.HookRibbonToursInversions

/-!
# Charging each inversion to its larger input

We prove the charge identity used for equation (6) in Lemma 4 of Codex's
unpublished `bdd_circular_chains.md`, §3 at `52e4bc7`. A label's charge
equals its displacement to the left plus the number of larger labels
preceding it. We give the formula in terms of the two exit counts,
counting larger inputs in decreasing source order.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p n i j : ℕ} {σ : Perm ℕ} {S : Finset (LSite p)} {c : Bool}

/-- A sorted grid fixes all positions beyond the two boundaries. -/
theorem sorted_fixed (S : Finset (LSite p)) (c : Bool) {t : ℕ} (ht : t ≤ p*p)
    (hi : 2*p ≤ i) : sorted S c t i = i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hk := lower_bound (p := p) (t := t) (by unfold length; omega)
    rw [sorted]
    unfold compareAt
    split_ifs <;> simp [ih (by omega),swap_apply_of_ne_of_ne
      (show i ≠ lower p t by omega) (show i ≠ lower p t+1 by omega)]

/-- Inputs in the square have exits in the square. -/
theorem exits_lt (S : Finset (LSite p)) (c : Bool) (hi : i < 2*p) :
    exits S c i < 2*p := by
  by_contra! h
  have he : exits S c (exits S c i) = exits S c i := sorted_fixed S c le_rfl h
  have := (exits S c).injective he
  omega

/-- An input's leftward displacement corrected by the larger inputs
preceding it. -/
def charge (σ : Perm ℕ) (x : ℕ) := x + countGE σ x (σ x) - σ x

/-- The charge identity has no truncated subtraction. -/
theorem charge_eq (σ : Perm ℕ) (x : ℕ) :
    charge σ x + σ x = x + countGE σ x (σ x) := by
  have h (n q : ℕ) : n ≤ q + countGE σ q n := by
    induction q with
    | zero => simp [countGE]
    | succ q ih =>
      rw [countGE_drop] at ih
      split at ih <;> omega
  exact Nat.sub_add_cancel (h _ _)

/-- Summing a function of the exits over the input interval is a
permutation of the same sum. -/
theorem perm_sum (h : ∀ i < n, σ i < n) (f : ℕ → ℕ) :
    ∑ i ∈ range n, f (σ i) = ∑ i ∈ range n, f i := by
  have sub : (range n).image σ ⊆ range n := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (h x (mem_range.mp hx))
  have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ σ.injective])
  rw [← sum_image (f := f) σ.injective.injOn,eq]

/-- The sum of the charges is the inversion number. -/
theorem sum_charge (h : ∀ i < n, σ i < n) :
    ∑ i ∈ range n, charge σ i = inversions σ n := by
  have sum := sum_congr (s₁ := range n) (s₂ := range n) rfl (fun x _ => charge_eq σ x)
  rw [sum_add_distrib,sum_add_distrib,perm_sum h (fun x => x)] at sum
  have e : inversions σ n = ∑ i ∈ range n, countGE σ i (σ i) := by
    unfold inversions
    rw [← perm_sum h]
    apply sum_congr rfl
    intro x _
    rw [symm_apply_apply, countGE_drop σ x,ite_eq_right (lt_irrefl _)]
    omega
  omega

/-- The charges of the physical inputs alone never exceed the inversion number. -/
theorem charge_le (S : Finset (LSite p)) (c : Bool) :
    ∑ i ∈ range p, charge (exits S c) (p+i) ≤ inversions (exits S c) (2*p) := by
  rw [← sum_charge (fun _ hi => exits_lt S c hi),two_mul,sum_range_add]
  exact Nat.le_add_left _ _

/-- At top target `j` the preceding larger inputs are exactly those
already counted at the top below `j`. -/
theorem charge_top (h : exits S c (p+i) = j) :
    charge (exits S c) (p+i) + j = p+i + topGE S c (i+1) j := by
  have e := charge_eq (exits S c) (p+i)
  rw [countGE_drop,ite_eq_right (lt_irrefl _),Nat.add_zero,h] at e
  unfold topGE
  rw [← Nat.add_assoc]
  exact e

/-- The count of large inputs in a prefix just before a right exit
is complementary to the right count up to and including that row. -/
theorem right_compl (S : Finset (LSite p)) (c : Bool) (s : ℕ) (hj : j ≤ p) :
    countGE (exits S c) (p+s) (2*p-j) + rightGE S c s j = p-s := by
  rw [rightGE_eq _ _ _ hj]
  exact right_count _ _ _ hj

/-- At a right exit in row `j` the charge plus the number of earlier
right exits below that row is exactly `j`. -/
theorem charge_right (hi : i < p) (hj : j < p) (h : exits S c (p+i) = 2*p-1-j) :
    charge (exits S c) (p+i) + rightGE S c (i+1) j = j := by
  have e := charge_eq (exits S c) (p+i)
  rw [countGE_drop,ite_eq_right (lt_irrefl _),Nat.add_zero,h] at e
  have l := right_compl S c (i+1) (Nat.le_of_lt hj)
  rw [show 2*p-j = 2*p-1-j+1 by omega,countGE_succ,← h,symm_apply_apply,
    ite_eq_right (by omega : ¬ p+(i+1) ≤ p+i),Nat.add_zero,h,← Nat.add_assoc] at l
  omega

end SymFun.HookRibbon.Circular.Tours
