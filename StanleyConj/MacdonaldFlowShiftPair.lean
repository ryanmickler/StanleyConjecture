import StanleyConj.MacdonaldFlowStripBoundary

/-!
# The shift coefficient as a product over pairs of columns

The coefficient of a shift by the set I in the difference operator D_{|I|} is a product over
unordered pairs of letters (`MacdonaldFlow.Strip.shiftCoeff_pairs`). A pair with both letters in I
contributes β, a pair with exactly one letter in I contributes one cross factor, and a pair with
no letter in I contributes one. This module evaluates the pair factor at the nodes of a diagram
after a horizontal step (`MacdonaldFlow.Strip.Step.shiftPair_eq`). It is the ratio of the pair
factors π of the boundary factor D_c (`MacdonaldFlow.Strip.boundary`) at the two diagrams, times the
arm ratio when only the right column grows. `MacdonaldFlow.Strip.Step.shiftCoeff_eq` multiplies
these factors over all pairs.

## Main results

* `MacdonaldFlow.Strip.shiftCoeff_pairs`: the shift coefficient is the product of the pair factors.
* `MacdonaldFlow.Strip.cross_left` and `MacdonaldFlow.Strip.cross_right`: the cross factor at two
  nodes whose ratio is q^b t^{d+1} or q^{−b−1} t^{−d} is b(b, d)⁻¹ or β b(b, d).
* `MacdonaldFlow.Strip.Step.shiftPair_eq`: at the nodes of the diagram after a horizontal step, the
  pair factor of columns c_i < c_j is π_ρ(c_i, c_j)/π_σ(c_i, c_j), times the arm ratio
  α_σ(c_i, c_j) if only column c_j grows.

## Notation

Write u := t⁻¹ and β := q/t. Columns are numbered from zero, and ρ′_j is the height of column
j of ρ.

* The letters are the positions 0, …, n−1, and y_l is the value of the letter l. For a selected
  value x and an unselected value y, the cross factor is cross(x, y) := (y − βx)/(y − x)
  (`MacdonaldFlow.Strip.cross`). It equals g(x/y) with g(z) := (1 − βz)/(1 − z).
* For an alphabet X, a shift vector a and a set I of letters, put y_l := u^{a_l} X_l. The shift
  coefficient (`MacdonaldFlow.shiftCoeff`) is β^{binom(|I|, 2)} ∏_{j ∈ I} ∏_{l ∉ I} cross(y_j, y_l),
  the coefficient of the shift by I in D_{|I|}.
* The node of column j of ρ is t^{ρ′_j}/q^j (`MacdonaldFlow.Strip.node`).
* b(a, l) := (1 − q^a t^{l+1})/(1 − q^{a+1} t^l) (`MacDual.bN`), and ℓ(b, d) := ∏_{r<d} b(b, r)
  and π_ρ(i, j) := β^{ρ′_j}/ℓ(j − i, ρ′_i − ρ′_j) are as in
  `StanleyConj.MacdonaldFlowStripBoundary`.
* A horizontal step from σ to ρ with letters I, for an increasing list c of columns, adds one
  cell to each column c_i with i ∈ I and changes no other column (`MacdonaldFlow.Strip.Step`).
  Then ρ/σ has at most one cell in each column, so it is a horizontal strip.
* For columns i < j, the arm ratio is
  α_σ(i, j) := b(j − i − 1, σ′_i − σ′_j − 1)/b(j − i, σ′_i − σ′_j − 1)
  (`MacdonaldFlow.Strip.armRatio`).

## Sources

The operators D_r are defined in equation (1) of the note `bdd_shifts.md`, §1, on the unpushed
branch `codex/bdd-circular-lattice` (commit `e8b6749`). The comparison of pairs of columns is §2 of
the same note. The proof is outlined in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section "The strip shift and the
cone".
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun YoungDiagram MacDual

namespace MacdonaldFlow.Strip

variable {n : ℕ} {ν lam σ ρ : YoungDiagram}

/-- For a finite set I of letters and a function f of two letters with values in a commutative
monoid,
  ∏_{i ∈ I} ∏_{j ∈ I} f(i, j) = ∏_{i ∈ I} f(i, i) · ∏_{i < j in I} f(i, j) f(j, i).
The product over I × I splits into the diagonal and the unordered pairs, and each unordered pair
contributes both orientations. -/
@[to_additive sum_square /-- For a finite set I of letters and a function f of two letters with
values in an additive commutative monoid, the sum of f(i, j) over i, j ∈ I is the sum of f(i, i)
over i ∈ I plus the sum of f(i, j) + f(j, i) over the pairs i < j in I. -/]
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

/-- binom(|I|, 2) equals the number of pairs i < j in I. -/
theorem count_pairs (I : Finset (Fin n)) :
    I.card.choose 2 = ∑ i ∈ I, ∑ _j ∈ I with i < _j, 1 := by
  have h := sum_square I (fun _ _ => (1 : ℕ))
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h ⊢
  rw [Nat.choose_two_right, Nat.mul_sub, mul_one]
  omega

/-- The cross factor cross(x, y) := (y − βx)/(y − x), with the selected value x first. -/
def cross (x y : QQt) := (y - beta * x) / (y - x)

/-- The pair factor of the letters i and j for the selected set I and the values y: β if
both letters are in I, cross(y_i, y_j) if only i is in I, cross(y_j, y_i) if only j is
in I, and 1 if neither is. -/
def shiftPair (y : Fin n → QQt) (I : Finset (Fin n)) (i j : Fin n) : QQt :=
  if i ∈ I then (if j ∈ I then beta else cross (y i) (y j))
  else if j ∈ I then cross (y j) (y i) else 1

/-- The shift coefficient at a for I (`MacdonaldFlow.shiftCoeff`) is the product over the pairs i <
j of the pair factors at the values y_l := u^{a_l} X_l. The power β^{binom(|I|, 2)} gives one β for
each pair of selected letters, and each pair with one selected letter gives the single cross factor
between them. -/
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

/-- The node t^{ρ′_j}/q^j of column j of the diagram ρ. -/
def node (ρ : YoungDiagram) (j : ℕ) := macT ^ ρ.colLen j / macQ ^ j

/-- A node is nonzero. -/
theorem node_ne (ρ : YoungDiagram) (j : ℕ) : node ρ j ≠ 0 :=
  div_ne_zero (pow_ne_zero _ macT_ne_zero) (pow_ne_zero _ macQ_ne_zero)

/-- For columns i ≤ j of ρ, the node of column i is q^{j−i} t^{ρ′_i − ρ′_j} times the node of
column j. Both exponents are natural numbers. -/
theorem node_eq {i j : ℕ} (ρ : YoungDiagram) (h : i ≤ j) :
    node ρ i = macQ ^ (j-i) * macT ^ (ρ.colLen i - ρ.colLen j) * node ρ j := by
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  rw [pow_sub₀ _ hq h, pow_sub₀ _ ht (ρ.colLen_anti i j h), node, node]
  field_simp

/-- For nonzero y, cross(q^b t^{d+1} y, y) = b(b, d)⁻¹. In
`MacdonaldFlow.Strip.Step.shiftPair_eq` this is the case where only the left column grows, and the
height difference of the two columns increases from d to d + 1. -/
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

/-- For nonzero y, cross(y, q^{b+1} t^d y) = β b(b, d). In
`MacdonaldFlow.Strip.Step.shiftPair_eq` this is the case where only the right column grows, and the
height difference decreases by one. The factor b(b, d) is related to the box factor of the
unchanged left column by `MacdonaldFlow.Strip.armRatio`. -/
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

/-- ℓ(b, d + 1) = ℓ(b, d) · b(b, d). -/
theorem levels_succ (b d : ℕ) : levels b (d+1) = levels b d * bN b d :=
  prod_range_succ _ _

/-- A horizontal step from σ to ρ with letters I for the increasing list c of columns: σ ⊆ ρ,
every column that grows is in c, and column c_i grows by one if i ∈ I and not at all
otherwise. The list c may contain columns that do not grow at this step. It is fixed for all steps
of a word. -/
structure Step (c : Fin n ↪o ℕ) (σ ρ : YoungDiagram) (I : Finset (Fin n)) : Prop where
  /-- The diagram σ is contained in ρ. -/
  le : σ ≤ ρ
  /-- Every column that is taller in ρ than in σ is in the list c. -/
  covers : Covers c σ ρ
  /-- ρ′(c_i) = σ′(c_i) + 1 if i ∈ I and ρ′(c_i) = σ′(c_i) otherwise. -/
  change : ∀ i, ρ.colLen (c i) = σ.colLen (c i) + if i ∈ I then 1 else 0

variable {I : Finset (Fin n)} {c : Fin n ↪o ℕ}

/-- The arm ratio b(j − i − 1, σ′_i − σ′_j − 1)/b(j − i, σ′_i − σ′_j − 1) for columns i < j of
σ, with truncated subtraction. It is b(a, l)/b(a + 1, l) with a = j − i − 1 and
l = σ′_i − σ′_j − 1, the leg of the cell (σ′_j, i). When column j receives a new cell in row
σ′_j and column i does not grow, these ratios for the new cells of that row telescope to the
change of the box factor of (σ′_j, i) (`MacDual.hstrip_unchanged_column`). -/
def armRatio (σ : YoungDiagram) (i j : ℕ) : QQt :=
  bN (j-i-1) (σ.colLen i - σ.colLen j - 1) / bN (j-i) (σ.colLen i - σ.colLen j - 1)

/-- Let σ to ρ be a horizontal step with letters I, and let i < j. At the nodes
t^{ρ′(c_l)}/q^{c_l} of ρ, the pair factor of i and j is π_ρ(c_i, c_j)/π_σ(c_i, c_j) if
i ∈ I or j ∉ I. If i ∉ I and j ∈ I, it is this ratio times the arm ratio α_σ(c_i, c_j). The cases
use `MacdonaldFlow.Strip.cross_left`, `MacdonaldFlow.Strip.cross_right` and
`MacdonaldFlow.Strip.levels_succ`. -/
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
