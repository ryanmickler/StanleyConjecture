import StanleyConj.Hook21Bdd

/-!
# From a balanced cone expansion to the BDD sign

We prove the finite algebraic step of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), §6, (10). Each term indexes a cone and a lattice point
of its half-open parallelepiped. The lift has integral exponents. Its
coordinates in the cone lie in `[0,1]`, which ensures that reversing the
negative characters gives ordinary monomials. No unimodularity is needed.

We use ordinary hooks `1-h` throughout. The ambient product in this
convention is `(-1)^m ∏ (1-h)`, where `m = n-1`. Inside the cone exactly
`m` reversed labels change the sign back. The construction in
`Hook21BddPartition` and the sign counts in `Hook21BddBalance` provide
this expansion for the physical labels in `Hook21BddTarget`.
-/

open SymFun

noncomputable section

namespace UnionCorr.Zeta.HookFan

variable {ι : Type*}

/-- A label after physical substitution. Its positive hook monomial is
`q^a t^b`. A negative label has the inverse of this monomial as character. -/
structure Label where
  /-- The exponent of `q` in the positive monomial. -/
  a : ℕ
  /-- The exponent of `t` in the positive monomial. -/
  b : ℕ
  /-- Whether the label is reversed in the positive hook convention. -/
  negative : Bool

/-- The ordinary monomial attached to a label. -/
def Label.h (z : Label) : QQt := macQ ^ z.a * macT ^ z.b

/-- The signed character that occurs in the geometric series. -/
def Label.character (z : Label) : QQt := if z.negative then z.h⁻¹ else z.h

/-- Clearing a geometric denominator for a reversed label costs a factor
of `-h`. This identity also holds at the trivial character. -/
theorem Label.reverse (z : Label) :
    1 - z.h = (if z.negative then -z.h else 1) * (1 - z.character) := by
  have hz : z.h ≠ 0 := mul_ne_zero (pow_ne_zero _ macQ_ne_zero) (pow_ne_zero _ macT_ne_zero)
  unfold character
  split
  · rw [neg_mul, mul_sub, mul_one, mul_inv_cancel₀ hz, neg_sub]
  · rw [one_mul]

/-- Signed exponent of the lift from coordinates `u` in a cone with labels `F`.
The exponent function `d` selects one of the two physical coordinates. -/
def liftExponent (z : ι → Label) (F : Finset ι) (u : ι → ℚ) (d : Label → ℕ) : ℚ :=
  ∑ i ∈ F, if (z i).negative then -(u i * d (z i)) else u i * d (z i)

/-- The exponent contributed by reversing the negative labels of `F`. -/
def correction (z : ι → Label) (F : Finset ι) (d : Label → ℕ) : ℕ :=
  ∑ i ∈ F, if (z i).negative then d (z i) else 0

/-- Correction adds one copy of the hook exponent on each negative label.
The resulting coefficients of the hook exponents are `u_i` or `1-u_i`. -/
theorem corrected_nonneg {z : ι → Label} {F : Finset ι} {u : ι → ℚ}
    (hu : ∀ i ∈ F, u i ∈ Set.Icc (0 : ℚ) 1) (d : Label → ℕ) {a : ℤ}
    (ha : (a : ℚ) = liftExponent z F u d) : 0 ≤ a + (correction z F d : ℤ) := by
  suffices (0 : ℚ) ≤ (a : ℚ) + (correction z F d : ℚ) by exact_mod_cast this
  rw [ha, liftExponent, correction, Nat.cast_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i hi
  obtain ⟨hl, hr⟩ := hu i hi
  split
  · have h := mul_nonneg (sub_nonneg.mpr hr) (Nat.cast_nonneg (α := ℚ) (d (z i)))
    rw [sub_mul, one_mul, sub_eq_neg_add] at h
    exact h
  · simp only [Nat.cast_zero, add_zero]
    exact mul_nonneg hl (Nat.cast_nonneg _)

/-- The product of the positive monomials of the negative labels has
exactly the two correction exponents. -/
theorem prod_correction (z : ι → Label) (F : Finset ι) :
    (∏ i ∈ F, if (z i).negative then (z i).h else 1) =
      macQ ^ correction z F Label.a * macT ^ correction z F Label.b := by
  rw [correction, correction, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  split <;> simp [Label.h]

/-- After reversal the numerator has nonnegative integral powers of `q,t`.
Each coordinate of a positive label contributes its exponent times `u i`,
and each reversed label contributes its exponent times `1 - u i`. The interval
bounds give nonnegativity and the lift equalities give integrality. Thus the
numerator belongs to `ℕ[α,γ]` and specializes to one at `γ = 0`. -/
theorem corrected_lift {z : ι → Label} {F : Finset ι} {u : ι → ℚ} {a b : ℤ}
    (hu : ∀ i ∈ F, u i ∈ Set.Icc (0 : ℚ) 1)
    (ha : (a : ℚ) = liftExponent z F u Label.a)
    (hb : (b : ℚ) = liftExponent z F u Label.b) :
    BddNonneg ((macQ ^ a * macT ^ b) * ∏ i ∈ F, if (z i).negative then (z i).h else 1) := by
  have hq := corrected_nonneg hu _ ha
  have ht := corrected_nonneg hu _ hb
  rw [prod_correction, mul_mul_mul_comm, ← zpow_natCast macQ, ← zpow_natCast macT,
    ← zpow_add₀ macQ_ne_zero, ← zpow_add₀ macT_ne_zero]
  have hp := (BddNonneg.q.pow (a + correction z F Label.a).toNat).mul
    (BddNonneg.t.pow (b + correction z F Label.b).toNat)
  rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg hq, Int.toNat_of_nonneg ht] at hp
  exact hp

variable [Fintype ι] [DecidableEq ι]

/-- One cone term has nonnegative integral coefficients after normalization.
For a reversed character, `1-h = -h (1-h⁻¹)`. The `m` reversed labels cancel the
ambient sign `(-1)^m`. The factors `h` correct the Laurent numerator as in
`corrected_lift`. Each label outside the support leaves one normalized hook. -/
theorem cone_term {z : ι → Label} {F : Finset ι} {u : ι → ℚ} {a b : ℤ} {m : ℕ}
    (hbal : (F.filter fun i => (z i).negative).card = m)
    (hu : ∀ i ∈ F, u i ∈ Set.Icc (0 : ℚ) 1)
    (ha : (a : ℚ) = liftExponent z F u Label.a)
    (hb : (b : ℚ) = liftExponent z F u Label.b) :
    BddNonneg (((-1 : QQt) ^ m * (∏ i : ι, (1 - (z i).h)) *
      (macQ ^ a * macT ^ b / ∏ i ∈ F, (1 - (z i).character))) /
        (1 - macT) ^ (Finset.univ \ F).card) := by
  have hF : (∏ i ∈ F, (1 - (z i).h)) =
      (-1 : QQt) ^ m * (∏ i ∈ F, if (z i).negative then (z i).h else 1) *
        ∏ i ∈ F, (1 - (z i).character) := by
    simp_rw [Label.reverse]
    rw [Finset.prod_mul_distrib, Link.prod_ite_neg_left, hbal]
  by_cases hd : (∏ i ∈ F, (1 - (z i).character)) = 0
  · simpa only [hd, div_zero, mul_zero, zero_div] using BddNonneg.zero
  have hs : (-1 : QQt) ^ m * (-1) ^ m = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [← Finset.prod_sdiff (Finset.subset_univ F) (f := fun i => 1 - (z i).h), hF]
  have hc := corrected_lift hu ha hb
  have hp := BddNonneg.normalized_prod (Finset.univ \ F) (f := fun i => 1 - (z i).h)
    (fun i _ => BddNonneg.binomial (z i).a (z i).b)
  convert hc.mul hp using 1
  rw [← mul_div_assoc, ← mul_div_assoc]
  congr 1
  rw [div_eq_iff hd]
  linear_combination (macQ ^ a * macT ^ b * (∏ i ∈ F, if (z i).negative then (z i).h else 1) *
    (∏ i ∈ Finset.univ \ F, (1 - (z i).h)) * (∏ i ∈ F, (1 - (z i).character))) * hs

/-- Finite data for the rational expansion before clearing the geometric
denominators. The term index runs over cone and lattice point pairs.
Coordinates may be rational and the lifted exponents must be integral. -/
structure ConeSum (m : ℕ) {I : Type*} (z : I → Label) (H : QQt) where
  /-- Indices of cone and lattice point pairs. -/
  J : Type
  /-- The expansion has finitely many terms. -/
  [terms : Fintype J]
  /-- The labels spanning the cone in each term. -/
  F : J → Finset I
  /-- A full cone has as many rays as the dimension of the interior path. -/
  full : ∀ j, (F j).card = 2 * m
  /-- Half of the basis characters are negative. -/
  balance : ∀ j, ((F j).filter fun i => (z i).negative).card = m
  /-- Coordinates of the lattice point in the chosen basis. -/
  u : J → I → ℚ
  /-- Both half-open interval conventions imply these weak bounds. -/
  bounds : ∀ j, ∀ i ∈ F j, u j i ∈ Set.Icc (0 : ℚ) 1
  /-- Integral exponent of `q` before reversal. -/
  a : J → ℤ
  /-- Integral exponent of `t` before reversal. -/
  b : J → ℤ
  /-- The first exponent is linear on this cone. -/
  liftQ : ∀ j, (a j : ℚ) = liftExponent z (F j) (u j) Label.a
  /-- The second exponent is linear on this cone. -/
  liftT : ∀ j, (b j : ℚ) = liftExponent z (F j) (u j) Label.b
  /-- The series is a finite sum of rational functions. Each denominator
  uses the signed characters of one cone. -/
  identity : H = ∑ j : J, macQ ^ a j * macT ^ b j / ∏ i ∈ F j, (1 - (z i).character)

/-- A finite balanced expansion proves nonnegativity of the full normalized
window in `α,γ`. Each support uses `2m` labels, leaving `(m+1)²+1` normalized
binomials per term. At `γ = 0` each becomes a linear Jack factor and the
corrected numerator becomes one. The proof keeps every power of `γ` by
applying `cone_term` before summing. -/
theorem ConeSum.nonneg {m : ℕ} {z : ι → Label} {H : QQt} (E : ConeSum m z H)
    (hcount : Fintype.card ι = (m + 1) ^ 2 + 1 + 2 * m) :
    BddNonneg (((-1 : QQt) ^ m * (∏ i : ι, (1 - (z i).h)) * H) /
      (1 - macT) ^ ((m + 1) ^ 2 + 1)) := by
  let _ := E.terms
  rw [E.identity, Finset.mul_sum, Finset.sum_div]
  apply BddNonneg.sum
  intro j _
  have h := cone_term (E.balance j) (E.bounds j) (E.liftQ j) (E.liftT j)
  rwa [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    hcount, E.full, Nat.add_sub_cancel] at h

end UnionCorr.Zeta.HookFan
