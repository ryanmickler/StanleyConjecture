import StanleyConj.MacdonaldFlowHookCharacter

/-!
# Euler products with zero factors

For a multiset M of weights, the Euler product e(M) := ∏ (1 − q^a u^b) is taken
over the plane exponents (a, b) of the weights in M, with u := t⁻¹
(`MacdonaldFlow.Cone.planeEuler`). A weight with a = b = 0 gives the factor 0.
Such weights occur among the direct slots: the weight m_{ijp} := u^p Z_i X_j
of the direct slot with sink i, source j and level p, where Z_i and X_j are
the physical nodes, equals 1 when the columns i and j = i + 1 share p + 1
rows. This module records a product of elements of
ℚ(q, t) additively as a pair: the number of zero factors, and the product of
the nonzero factors as a unit. The pairs can be added and subtracted for
virtual characters and are evaluated only after cancellation. The module is
used to prove the endpoint identity (8) in `MacdonaldFlowEndpointIdentity`.

## Notation

* The records form the group ℤ × ℚ(q, t)ˣ
  (`MacdonaldFlow.Cone.Character.EulerData`), with the group of units
  written additively.
* The record of x in ℚ(q, t) (`MacdonaldFlow.Cone.Character.record`) is
  (1, 0) if x = 0 and (0, x) otherwise. The value of a pair (k, v)
  (`MacdonaldFlow.Cone.Character.value`) is v if k = 0 and 0 otherwise.
* The record of the binomial 1 − q^a u^b is written
  `MacdonaldFlow.Cone.Character.bin a b`. The Euler record of a multiset M
  of weights (`MacdonaldFlow.Cone.Character.euler`) is the sum of these
  records over the weights in M, counted with multiplicity.
* β := q/t = qu.

## Main results

* `MacdonaldFlow.Cone.Character.value_add`: the value of the sum of two pairs
  with nonnegative counts of zero factors is the product of their values.
* `MacdonaldFlow.Cone.Character.bin_sub_dual`: for (a, b) ≠ (0, 0), the
  record of 1 − q^a u^b minus that of 1 − q^{−a} u^{−b} is the record of
  −q^a u^b, from 1 − x = (−x)(1 − x⁻¹).
* `MacdonaldFlow.Cone.Character.value_euler`: the value of the Euler record of
  M is e(M), also when M contains a weight with a = b = 0.

## Sources

`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4, "The exact
endpoint identity", paragraphs "Binomials as characters" and "Recovering the
unit".
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun Geo

namespace MacdonaldFlow.Cone.Character


/-- Pairs consisting of an integer count of zero factors and a unit of ℚ(q, t),
with the units written additively. Negative counts arise only from differences. -/
abbrev EulerData := ℤ × Additive QQtˣ

/-- The record of x in ℚ(q, t): (1, 0) if x = 0, and (0, x) otherwise. -/
def record (x : QQt) : EulerData :=
  if h : x = 0 then (1, 0) else (0, Additive.ofMul (Units.mk0 x h))

/-- The value of a pair (k, v): the unit v if k = 0, and 0 otherwise. -/
def value (a : EulerData) : QQt :=
  if a.1 = 0 then a.2.toMul.val else 0

/-- The count of zero factors in the record of x is 0 or 1, so it is nonnegative. -/
theorem record_nonneg (x : QQt) : 0 ≤ (record x).1 := by
  unfold record
  split <;> simp

/-- The value of the record of x is x. -/
theorem value_record (x : QQt) : value (record x) = x := by
  unfold record
  split <;> simp_all [value]

/-- If two pairs have nonnegative counts of zero factors, the value of their sum is
the product of their values. -/
theorem value_add {a b : EulerData} (ha : 0 ≤ a.1) (hb : 0 ≤ b.1) :
    value (a + b) = value a * value b := by
  by_cases h : a.1 = 0
  · by_cases k : b.1 = 0
    · simp [value, h, k]
    · simp [value, h, k]
  · have hn : a.1 + b.1 ≠ 0 := by omega
    simp [value, h, hn]

/-- The record of 1 is zero. -/
@[simp] theorem record_one : record 1 = 0 := by
  simp [record, Prod.ext_iff]

/-- If xy ≠ 0, the record of xy is the sum of the records of x and y. -/
theorem record_mul {x y : QQt} (h : x * y ≠ 0) :
    record (x * y) = record x + record y := by
  have hx := left_ne_zero_of_mul h
  have hy := right_ne_zero_of_mul h
  simp [record, h, hx, hy]

/-- If x/y ≠ 0, the record of x/y is the record of x minus the record of y. -/
theorem record_div {x y : QQt} (h : x / y ≠ 0) :
    record (x / y) = record x - record y := by
  obtain ⟨hx, hy⟩ := div_ne_zero_iff.mp h
  rw [eq_sub_iff_add_eq, ← record_mul (by rwa [div_mul_cancel₀ x hy]), div_mul_cancel₀ x hy]

/-- If x ≠ 0, the record of x^n is n times the record of x, for n a natural
number. -/
theorem record_pow {x : QQt} (hx : x ≠ 0) (n : ℕ) : record (x ^ n) = n • record x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, record_mul (mul_ne_zero (pow_ne_zero _ hx) hx), ih, succ_nsmul]

/-- If x ≠ 0, the record of x^n is n times the record of x, for n an integer. -/
theorem record_zpow {x : QQt} (hx : x ≠ 0) (n : ℤ) : record (x ^ n) = n • record x := by
  cases n with
  | ofNat n => simpa using record_pow hx n
  | negSucc n =>
    rw [zpow_negSucc, ← one_div, record_div (div_ne_zero one_ne_zero (pow_ne_zero _ hx)),
      record_pow hx, record_one, zero_sub]
    simp

/-- If a finite product is nonzero, its record is the sum of the records of the
factors. -/
theorem record_prod {ι : Type*} {s : Finset ι} {f : ι → QQt} (h : ∏ i ∈ s, f i ≠ 0) :
    record (∏ i ∈ s, f i) = ∑ i ∈ s, record (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha] at h ⊢
    rw [record_mul h, sum_insert ha, ih (right_ne_zero_of_mul h)]

/-- Twice the record of −1 is zero. -/
theorem sign_add_sign : record (-1) + record (-1) = 0 := by
  rw [← record_mul (by simp), neg_mul_neg, one_mul, record_one]

/-- The record of the binomial 1 − q^a u^b, with u = t⁻¹. -/
def bin (a b : ℤ) : EulerData := record (1 - macQ ^ a * u ^ b)

/-- u = t⁻¹ is nonzero. -/
theorem u_ne_zero : u ≠ 0 := inv_ne_zero macT_ne_zero

/-- For (a, b) ≠ (0, 0), the record of 1 − q^a u^b minus the record of
1 − q^{−a} u^{−b} is the record of −1 plus a times the record of q plus b times the
record of u. This is the identity 1 − x = (−x)(1 − x⁻¹) for x = q^a u^b ≠ 1. -/
theorem bin_sub_dual (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    bin a b - bin (-a) (-b) = record (-1) + a • record macQ + b • record u := by
  have hn : 1 - macQ ^ a * u ^ b ≠ 0 :=
    sub_ne_zero.mpr (macQ_zpow_mul_ne_one a b h).symm
  have hm := mul_ne_zero (zpow_ne_zero a macQ_ne_zero) (zpow_ne_zero b u_ne_zero)
  have he : 1 - macQ ^ a * u ^ b =
      (-1 * (macQ ^ a * u ^ b)) * (1 - macQ ^ (-a) * u ^ (-b)) := by
    rw [zpow_neg, zpow_neg, ← mul_inv]
    generalize macQ ^ a * u ^ b = x at hm ⊢
    field_simp
    ring
  unfold bin
  rw [he] at hn ⊢
  rw [record_mul hn, add_sub_cancel_right, record_mul (left_ne_zero_of_mul hn),
    record_mul hm, record_zpow macQ_ne_zero, record_zpow u_ne_zero, add_assoc]

/-- The sum, over the weights of a multiset M counted with multiplicity, of the
records of 1 − q^a u^b, where (a, b) are the plane exponents of the weight. -/
def euler (M : Multiset Weight) : EulerData :=
  (M.map fun w => bin (w .e1) (w .e2)).sum

/-- The Euler record of a sum of multisets is the sum of their Euler records. -/
theorem euler_add (M N : Multiset Weight) : euler (M+N) = euler M + euler N := by
  simp [euler]

/-- The count of zero factors in the Euler record of M is nonnegative. -/
theorem euler_nonneg (M : Multiset Weight) : 0 ≤ (euler M).1 := by
  induction M using Multiset.induction_on with
  | empty => simp [euler]
  | cons a M ih =>
    rw [show euler (a ::ₘ M) = bin (a .e1) (a .e2) + euler M by simp [euler]]
    exact add_nonneg (record_nonneg _) ih

/-- The value of the Euler record of M is the Euler product
e(M) = ∏ (1 − q^a u^b). This holds also when some weight of M has a = b = 0 and
e(M) = 0. -/
theorem value_euler (M : Multiset Weight) : value (euler M) = planeEuler M := by
  induction M using Multiset.induction_on with
  | empty => simp [value, euler, planeEuler]
  | cons a M ih =>
    rw [show euler (a ::ₘ M) = bin (a .e1) (a .e2) + euler M by simp [euler],
      bin, value_add (record_nonneg _) (euler_nonneg _), ih, value_record]
    simp [planeEuler, u]

/-- The record of β = q/t is the record of q plus the record of u. -/
theorem record_beta : record beta = record macQ + record u := by
  rw [beta, div_eq_mul_inv]
  exact record_mul (mul_ne_zero macQ_ne_zero u_ne_zero)

/-- The record of u = t⁻¹ is minus the record of t. -/
theorem record_u : record u = -record macT := by
  rw [u, ← one_div, record_div (div_ne_zero one_ne_zero macT_ne_zero), record_one, zero_sub]

/-- For a finite set s and weights w_i, the Euler record of the multiset of the
w_i is the sum over i in s of the records of 1 − q^a u^b for w_i.
Equal weights w_i = w_j with i ≠ j are counted separately. -/
theorem euler_map {ι : Type*} (s : Finset ι) (w : ι → Weight) :
    euler (s.val.map w) = ∑ i ∈ s, bin (w i .e1) (w i .e2) := by
  rw [euler, Multiset.map_map, sum_eq_multiset_sum]
  rfl
end MacdonaldFlow.Cone.Character
