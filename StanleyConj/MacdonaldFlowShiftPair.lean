import StanleyConj.MacdonaldFlowStripBoundary

/-!
# The difference operator on pairs of columns

The operator of `e8b6749:notes/bdd_shifts.md`, §1, (1), is a product
over unordered pairs. The exponent of β counts the pairs on which both
columns grow. A pair with exactly one growing column contributes one
rational factor evaluated at the two nodes.
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun YoungDiagram MacDual

namespace MacdonaldFlow.Strip

variable {n : ℕ} {ν lam σ ρ : YoungDiagram}

/-- Split a square array into diagonal entries and unordered pairs.
The two orientations of a pair stay together. -/
@[to_additive sum_square /-- Sum over the diagonal and unordered pairs in a square array. -/]
theorem prod_square {M : Type*} [CommMonoid M] (I : Finset (Fin n)) (f : Fin n → Fin n → M) :
    (∏ i ∈ I, ∏ j ∈ I, f i j) = (∏ i ∈ I, f i i) *
      ∏ i ∈ I, ∏ j ∈ I with i < j, f i j * f j i := by
  simp only [prod_mul_distrib]
  have h : (∏ i ∈ I, ∏ j ∈ I with i < j, f j i) =
      ∏ i ∈ I, ∏ j ∈ I with j < i, f i j := by
    refine prod_comm' fun i j => ?_
    simp only [mem_filter, and_comm, and_left_comm, and_assoc]
  rw [h, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [← show (∏ j ∈ I, if j = i then f i j else 1) = f i i by simp [hi],
    prod_filter, prod_filter, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne', h.not_gt]
  · simp [h]
  · simp [h, h.ne, h.not_gt]

/-- Count the selected pairs using their smaller member. -/
theorem count_pairs (I : Finset (Fin n)) :
    I.card.choose 2 = ∑ i ∈ I, ∑ _j ∈ I with i < _j, 1 := by
  have h := sum_square I (fun _ _ => (1 : ℕ))
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h ⊢
  rw [Nat.choose_two_right, Nat.mul_sub, mul_one]
  omega

/-- One cross factor, with the selected entry first. -/
def cross (x y : QQt) := (y - beta * x) / (y - x)

/-- One factor for each unordered pair, ordered by the physical alphabet. -/
def shiftPair (y : Fin n → QQt) (I : Finset (Fin n)) (i j : Fin n) : QQt :=
  if i ∈ I then (if j ∈ I then beta else cross (y i) (y j))
  else if j ∈ I then cross (y j) (y i) else 1

/-- The two orientations give precisely the cross terms of the
difference operator. The diagonal never contributes. -/
theorem shiftCoeff_pairs (X : Fin n → QQt) (a : Fin n → ℕ) (I : Finset (Fin n)) :
    shiftCoeff X a I = ∏ i, ∏ j with i < j,
      shiftPair (fun l => u ^ a l * X l) I i j := by
  let y (j : Fin n) := u ^ a j * X j
  let f (i j : Fin n) := if i ∈ I ∧ j ∉ I then cross (y i) (y j) else 1
  have restr (S : Finset (Fin n)) (f : Fin n → QQt) :
      (∏ i ∈ S, f i) = ∏ i, if i ∈ S then f i else 1 := by
    rw [← prod_filter]
    congr 1
    ext i
    simp
  have hcross : (∏ i ∈ I, ∏ j ∈ Iᶜ, cross (y i) (y j)) = ∏ i, ∏ j, f i j := by
    rw [restr I]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I
    · rw [restr Iᶜ]
      simp [f, hi]
    · simp [f, hi]
  have hbeta : beta ^ I.card.choose 2 = ∏ i, ∏ j with i < j,
      if i ∈ I ∧ j ∈ I then beta else 1 := by
    rw [count_pairs, ← prod_pow_eq_pow_sum, restr I]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi, ← prod_pow_eq_pow_sum]
      simp only [pow_one, hi, true_and, ← prod_filter, filter_filter]
      congr 1
      ext j
      simp [and_comm]
    · simp [hi]
  have hd : (∏ i, f i i) = 1 := prod_eq_one fun i _ => by simp [f]
  change beta ^ I.card.choose 2 * (∏ i ∈ I, ∏ j ∈ Iᶜ, cross (y i) (y j)) = _
  rw [hcross, prod_square, hd, one_mul, hbeta, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [f, shiftPair, hi, hj, y]

/-- Node at the top of physical column j of the current diagram. -/
def node (ρ : YoungDiagram) (j : ℕ) := macT ^ ρ.colLen j / macQ ^ j

/-- A physical node is nonzero. -/
theorem node_ne (ρ : YoungDiagram) (j : ℕ) : node ρ j ≠ 0 :=
  div_ne_zero (pow_ne_zero _ macT_ne_zero) (pow_ne_zero _ macQ_ne_zero)

/-- The ratio of the two nodes in a partition uses nonnegative
exponents when the smaller column index is in the numerator. -/
theorem node_eq {i j : ℕ} (ρ : YoungDiagram) (h : i ≤ j) :
    node ρ i = macQ ^ (j-i) * macT ^ (ρ.colLen i - ρ.colLen j) * node ρ j := by
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  rw [pow_sub₀ _ hq h, pow_sub₀ _ ht (ρ.colLen_anti i j h), node, node]
  field_simp

/-- Adding only the left column increases the height difference by one. -/
theorem cross_left (b d : ℕ) {y : QQt} (hy : y ≠ 0) :
    cross (macQ ^ b * macT ^ (d+1) * y) y = (bN b d)⁻¹ := by
  let z := macQ ^ b * macT ^ (d+1)
  have he : beta * z = macQ ^ (b+1) * macT ^ d := by
    unfold beta z
    rw [pow_succ, pow_succ]
    field_simp [macT_ne_zero]
  change (y - beta * (z * y)) / (y - z * y) = _
  rw [← mul_assoc, ← one_sub_mul, ← one_sub_mul, mul_div_mul_right _ _ hy, he,
    bN, inv_div]

/-- Adding only the right column decreases the height difference by one.
The remaining arm increment belongs to the unchanged left column. -/
theorem cross_right (b d : ℕ) {y : QQt} (hy : y ≠ 0) :
    cross y (macQ ^ (b+1) * macT ^ d * y) = beta * bN b d := by
  let z := macQ ^ (b+1) * macT ^ d
  have he : beta * (macQ ^ b * macT ^ (d+1)) = z := by
    unfold beta z
    rw [pow_succ, pow_succ]
    field_simp [macT_ne_zero]
  change (z*y - beta*y) / (z*y - y) = _
  rw [← neg_div_neg_eq, neg_sub, neg_sub, ← sub_mul, ← one_sub_mul, mul_div_mul_right _ _ hy,
    bN, ← mul_div_assoc, mul_sub, mul_one, he]

/-- Increasing the upper bound contributes the last b factor. -/
theorem levels_succ (b d : ℕ) : levels b (d+1) = levels b d * bN b d :=
  prod_range_succ _ _

/-- A horizontal step from σ to ρ supported on a fixed increasing
alphabet c of physical columns. Add one cell in each column indexed
by I, leave every other column unchanged and require containment.
The alphabet can include columns that do not change on this step.
Its indices are shared by all shifts in the word. -/
structure Step (c : Fin n ↪o ℕ) (σ ρ : YoungDiagram) (I : Finset (Fin n)) : Prop where
  /-- The starting diagram is contained in the ending one. -/
  le : σ ≤ ρ
  /-- All changed columns belong to the fixed alphabet. -/
  covers : Covers c σ ρ
  /-- The height increments on the alphabet give the selected subset. -/
  change : ∀ i, ρ.colLen (c i) = σ.colLen (c i) + if i ∈ I then 1 else 0

variable {I : Finset (Fin n)} {c : Fin n ↪o ℕ}

/-- The unchanged left column contributes one arm increment if and
only if its partner on the right grows. -/
def armRatio (σ : YoungDiagram) (i j : ℕ) : QQt :=
  bN (j-i-1) (σ.colLen i - σ.colLen j - 1) / bN (j-i) (σ.colLen i - σ.colLen j - 1)

/-- At a horizontal step, factor the coefficient for a pair into a
boundary quotient and the arm increment on any unchanged left column. -/
theorem Step.shiftPair_eq (h : Step c σ ρ I) {i j : Fin n} (hij : i < j) :
    shiftPair (fun l => node ρ (c l)) I i j =
      pair ρ (c i) (c j) / pair σ (c i) (c j) *
        if i ∉ I ∧ j ∈ I then armRatio σ (c i) (c j) else 1 := by
  have ht := c.strictMono hij
  have hp := ρ.colLen_anti _ _ ht.le
  have hs := σ.colLen_anti _ _ ht.le
  have hi := h.change i
  have hj := h.change j
  have hd : c j - c i = c j - c i - 1 + 1 := by omega
  by_cases h1 : i ∈ I <;> by_cases h2 : j ∈ I <;>
    simp only [shiftPair, h1, h2, ite_true, ite_false, not_true_eq_false, false_and,
      not_false_eq_true, true_and, mul_one] at hi hj ⊢
  · rw [pair, pair, hi, hj, Nat.add_sub_add_right, pow_succ]
    field_simp [beta_ne, levels_ne]
  · rw [node_eq ρ ht.le, show ρ.colLen (c i) - ρ.colLen (c j) =
        σ.colLen (c i) - σ.colLen (c j) + 1 by omega,
      cross_left _ _ (node_ne _ _), pair, pair, hi, hj, add_zero,
      show σ.colLen (c i) + 1 - σ.colLen (c j) = σ.colLen (c i) - σ.colLen (c j) + 1 by omega,
      levels_succ]
    field_simp [beta_ne, levels_ne, bN_ne_zero]
  · rw [node_eq ρ ht.le, hd, cross_right _ _ (node_ne _ _), pair, pair,
      hi, hj, add_zero, Nat.sub_add_eq, pow_succ, armRatio]
    conv => rhs; lhs; rhs; arg 2; arg 2
            rw [show σ.colLen (c i) - σ.colLen (c j) =
              σ.colLen (c i) - σ.colLen (c j) - 1 + 1 by omega]
    rw [levels_succ]
    field_simp [beta_ne, levels_ne, bN_ne_zero]
  · rw [pair, hi, hj, add_zero, add_zero, ← pair, div_self (pair_ne _ _ _)]
end MacdonaldFlow.Strip
