import StanleyConj.MacdonaldFlowWeights

/-!
# Cancellation at the physical nodes

*A lattice sum for every integral Macdonald pairing*,
`f8eca6e:notes/bdd_triple_kernel.md`, §§2, 3 and 5, equations (3) and (6).
We prove the finite cancellation directly, retaining the factors common to
both products until the denominators are known to be nonzero. This handles
overlapping columns. We also show that a shift beyond the available height
has a zero on the diagonal of the cleared product.
-/

noncomputable section

open Finset YoungDiagram SymFun MacCongruence UnionCorr.Windowing

namespace MacdonaldFlow

/-- The polynomial factor at one lattice box in the numerator of (6).
The shift a splits the s levels into two intervals. -/
def clearedBox (s a : ℕ) (v : QQt) : QQt :=
  (∏ p ∈ range a, (1 - u ^ p * v / beta)) * ∏ p ∈ Ico a s, (1 - u ^ p * v)

/-- The factor from levels a through h−1 of the remaining vertical strip. -/
def stripBox (h a : ℕ) (v : QQt) : QQt :=
  (∏ p ∈ Ico a h, (1 - u ^ p * v)) / ∏ p ∈ Ico a h, (1 - u ^ p * v / beta)

/-- All common linear factors below the lesser of h and s have already
cancelled in the definition of the correction. The remaining denominators
suffice to cancel the two products even when an earlier factor is zero. -/
theorem correction_mul_box {h s a : ℕ} {v : QQt} (ha : a ≤ h) (hs : a ≤ s)
    (hA : ∀ p < h, 1 - u ^ p * v / beta ≠ 0)
    (hL : ∀ p, h ≤ p → 1 - u ^ p * v ≠ 0) :
    correction h s v * clearedBox s a v = stripBox h a v := by
  let A (p : ℕ) := 1 - u ^ p * v / beta
  let L (p : ℕ) := 1 - u ^ p * v
  have hn : (∏ p ∈ range a, A p) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp => hA p ((mem_range.mp hp).trans_le ha)
  have hn' : (∏ p ∈ Ico h s, L p) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp => hL p (mem_Ico.mp hp).1
  have he : (∏ p ∈ Ico s h, L p) * (∏ p ∈ Ico a s, L p) =
      (∏ p ∈ Ico a h, L p) * ∏ p ∈ Ico h s, L p := by
    rcases le_total s h with hsh | hhs
    · rw [Ico_eq_empty_of_le hsh, prod_empty, mul_one, mul_comm, prod_Ico_consecutive L hs hsh]
    · rw [Ico_eq_empty_of_le hhs, prod_empty, one_mul, prod_Ico_consecutive L ha hhs]
  change (∏ p ∈ Ico s h, L p) / ((∏ p ∈ range h, A p) * ∏ p ∈ Ico h s, L p) *
    ((∏ p ∈ range a, A p) * ∏ p ∈ Ico a s, L p) =
      (∏ p ∈ Ico a h, L p) / ∏ p ∈ Ico a h, A p
  rw [← prod_range_mul_prod_Ico A ha, div_mul_eq_mul_div, mul_left_comm, mul_assoc,
    he]
  field_simp

variable (ν lam : YoungDiagram) (i j : Fin (growingColumns ν lam))

/-- The normalized lattice monomial has no extra β. Its two exponents
identify the only possible zero of the A factors. -/
theorem normalized_node (p : ℕ) :
    u ^ p * (Znode ν lam i * Xnode ν lam j) / beta =
      macQ ^ ((column ν lam i : ℤ) - column ν lam j) *
      macT ^ ((lam.colLen (column ν lam j) : ℤ) - ν.colLen (column ν lam i) - p) := by
  unfold beta u Znode Xnode
  rw [zpow_sub₀ macQ_ne_zero, zpow_sub₀ macT_ne_zero, zpow_sub₀ macT_ne_zero]
  simp only [zpow_natCast, pow_succ, inv_pow]
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  field_simp

/-- The height of an active column is the exact positive difference of
the two column lengths. -/
theorem column_grows : ν.colLen (column ν lam j) < lam.colLen (column ν lam j) :=
  mem_colsOf_skew.mp (orderEmbOfFin_mem _ rfl j)

/-- At levels strictly below the column height the normalized factor
cannot vanish. Equal q exponents force the two column labels to agree. -/
theorem normalized_ne (p : ℕ) (hp : p < height ν lam j) :
    1 - u ^ p * (Znode ν lam i * Xnode ν lam j) / beta ≠ 0 := by
  rw [normalized_node]
  apply sub_ne_zero.mpr
  apply Ne.symm
  apply MacPieri.qt_zpow_ne_one
  by_cases h : i = j
  · subst i
    unfold height at hp
    right
    omega
  exact Or.inl (sub_ne_zero.mpr (by exact_mod_cast (column ν lam).injective.ne h))

/-- At levels from h onwards, vanishing of a linear factor would require
the next physical column and a level strictly less than h. -/
theorem linear_ne (p : ℕ) (hp : height ν lam j ≤ p) :
    1 - u ^ p * (Znode ν lam i * Xnode ν lam j) ≠ 0 := by
  have hb : beta ≠ 0 := div_ne_zero macQ_ne_zero macT_ne_zero
  rw [← div_mul_cancel₀ (u ^ p * _) hb, normalized_node]
  unfold beta
  rw [div_eq_mul_inv, mul_mul_mul_comm]
  rw [← zpow_add_one₀ macQ_ne_zero, ← zpow_sub_one₀ macT_ne_zero]
  apply sub_ne_zero.mpr
  apply Ne.symm
  apply MacPieri.qt_zpow_ne_one
  by_cases h : column ν lam i < column ν lam j
  · have hv := ν.colLen_anti _ _ h.le
    unfold height at hp
    right
    omega
  left
  omega

/-- On the diagonal, the first unavailable normalized level is zero. -/
theorem diagonal_zero :
    1 - u ^ height ν lam j * (Znode ν lam j * Xnode ν lam j) / beta = 0 := by
  rw [normalized_node, sub_self, zpow_zero, one_mul]
  have hg := column_grows ν lam j
  unfold height
  rw [show (lam.colLen (column ν lam j) : ℤ) - ν.colLen (column ν lam j) -
    ↑(lam.colLen (column ν lam j) - ν.colLen (column ν lam j)) = 0 by omega, zpow_zero, sub_self]

/-- The terminal factor of the cleared difference word at the physical
nodes. For a shift vector a, the first aⱼ levels at source j use
the normalized box factor, and the rest up to s use the ordinary
factor. The product runs over every sink-source pair, including
the diagonal. Exceeding the source height forces a diagonal zero. -/
def clearedProduct (s : ℕ) (a : Fin (growingColumns ν lam) → ℕ) : QQt :=
  ∏ i, ∏ j, clearedBox s (a j) (Znode ν lam i * Xnode ν lam j)

/-- The terminal strip factor for a shift vector a. If aⱼ exceeds
the growth of any column j, assign zero. Otherwise each source j
contributes the levels from aⱼ up to but excluding its growth, paired
with every sink. The endpoint correction converts `clearedProduct`
to this product on all paths of a word of length at most s. -/
def stripProduct (a : Fin (growingColumns ν lam) → ℕ) : QQt :=
  if ∀ j, a j ≤ height ν lam j then
    ∏ i, ∏ j, stripBox (height ν lam j) (a j) (Znode ν lam i * Xnode ν lam j)
  else 0

/-- For each bounded shift, multiplying the cleared product by the regular
correction gives exactly the residual strip product. Overshoots vanish
before division, including when the physical skew diagram has a square. -/
theorem prefactor_mul_clearedProduct {s : ℕ} {a : Fin (growingColumns ν lam) → ℕ}
    (ha : ∀ j, a j ≤ s) :
    prefactor ν lam s * clearedProduct ν lam s a =
      endpointB ν lam / endpointA ν lam * stripProduct ν lam a := by
  unfold stripProduct
  split_ifs with h
  · rw [prefactor, clearedProduct, mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ => correction_mul_box (h j) (ha j)
      (normalized_ne ν lam i j) (linear_ne ν lam i j)
  · obtain ⟨j, hj⟩ := not_forall.mp h
    have hzero : clearedProduct ν lam s a = 0 := by
      refine prod_eq_zero (mem_univ j) ?_
      refine prod_eq_zero (mem_univ j) ?_
      unfold clearedBox
      apply mul_eq_zero_of_left
      exact prod_eq_zero (mem_range.mpr (lt_of_not_ge hj)) (diagonal_zero ν lam j)
    rw [hzero, mul_zero, mul_zero]

section Paths

variable {n : ℕ}

/-- The shift vector after selecting the subset I of letters. -/
def advance (a : Fin n → ℕ) (I : Finset (Fin n)) (j : Fin n) :=
  a j + if j ∈ I then 1 else 0

/-- Coefficient of the elementary shift on the subset I after aⱼ previous
shifts of each source letter Xⱼ. Use yⱼ = u^(aⱼ) Xⱼ in the product
over selected and unselected letters. The scalar β raised to the number
of unordered pairs in I is part of the operator normalization. -/
def shiftCoeff (X : Fin n → QQt) (a : Fin n → ℕ) (I : Finset (Fin n)) : QQt :=
  let y := fun j => u ^ a j * X j
  beta ^ I.card.choose 2 * ∏ j ∈ I, ∏ l ∈ Iᶜ, (y l - beta * y j) / (y l - y j)

/-- Evaluate a list of elementary shift degrees on a terminal function F,
starting at shift vector a. A step of degree d sums over d-element
subsets of the source alphabet. It weights each choice by `shiftCoeff`
and increments exactly the chosen coordinates. The empty list
evaluates F at the current state. The two terminal functions in
`path_cancellation` share this recursion. -/
def pathSum (X : Fin n → QQt) (F : (Fin n → ℕ) → QQt) :
    List ℕ → (Fin n → ℕ) → QQt
  | [], a => F a
  | d :: w, a =>
      ∑ I ∈ (univ : Finset (Fin n)).powersetCard d,
        shiftCoeff X a I * pathSum X F w (advance a I)

/-- A comparison of terminal weights up to level s is sufficient to compare
the two operator words, since a coordinate increases at most once per step. -/
theorem pathSum_congr (X : Fin n → QQt) (F G : (Fin n → ℕ) → QQt) (b c : QQt)
    (s : ℕ) (he : ∀ a : Fin n → ℕ, (∀ j, a j ≤ s) → b * F a = c * G a)
    (w : List ℕ) (a : Fin n → ℕ) (ha : ∀ j, a j + w.length ≤ s) :
    b * pathSum X F w a = c * pathSum X G w a := by
  induction w generalizing a with
  | nil => exact he a (by simpa using ha)
  | cons d w ih =>
    rw [pathSum, pathSum, mul_sum, mul_sum]
    refine sum_congr rfl fun I _ => ?_
    have hn (j : Fin n) : advance a I j + w.length ≤ s := by
      have h := ha j
      simp only [List.length_cons] at h
      unfold advance
      split <;> omega
    rw [mul_left_comm, ih _ hn, mul_left_comm]

/-- For a word with at most s blocks, multiplying the cleared path sum
by Eₛ gives B/A times the strip path sum. Each coordinate is shifted
at most once per block. Hence every final state is in the range of
`prefactor_mul_clearedProduct`, including states beyond a column height
where both terms vanish. The proof never divides by Eₛ. -/
theorem path_cancellation (s : ℕ) (κ : YoungDiagram) (hk : κ.length ≤ s) :
    prefactor ν lam s *
        pathSum (Xnode ν lam) (clearedProduct ν lam s) κ.rowLens 0 =
      endpointB ν lam / endpointA ν lam *
        pathSum (Xnode ν lam) (stripProduct ν lam) κ.rowLens 0 := by
  refine pathSum_congr _ _ _ _ _ s (fun _ ha => prefactor_mul_clearedProduct ν lam ha) _ _ ?_
  intro j
  simpa [length_rowLens, YoungDiagram.length] using hk

end Paths

end MacdonaldFlow
