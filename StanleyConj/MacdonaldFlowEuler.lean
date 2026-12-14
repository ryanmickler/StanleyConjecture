import StanleyConj.MacdonaldFlowHookCharacter

/-!
# Euler factors at the physical torus

In `879bab1:notes/macdonald_flow_tangent_cone.md`, §4, some direct slots
can have trivial weight. We count vanishing factors separately from the
product of the nonzero factors. This lets us apply the same additive character
identity to both data and specialize after cancellation.
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun Geo

namespace MacdonaldFlow.Cone.Character


/-- Signed count of zeros and product of units, in additive notation.
Negative counts are used only for differences of characters. -/
abbrev EulerData := ℤ × Additive QQtˣ

/-- The contribution of one scalar to the two parts of an Euler product. -/
def record (x : QQt) : EulerData :=
  if h : x = 0 then (1, 0) else (0, Additive.ofMul (Units.mk0 x h))

/-- Recover a product after all the virtual differences have been eliminated. -/
def value (a : EulerData) : QQt :=
  if a.1 = 0 then a.2.toMul.val else 0

/-- An actual factor contributes a nonnegative number of zeros. -/
theorem record_nonneg (x : QQt) : 0 ≤ (record x).1 := by
  unfold record
  split <;> simp

/-- Recovering the product of a single factor gives the original scalar. -/
theorem value_record (x : QQt) : value (record x) = x := by
  unfold record
  split <;> simp_all [value]

/-- Products with nonnegative zero counts can be specialized separately. -/
theorem value_add {a b : EulerData} (ha : 0 ≤ a.1) (hb : 0 ≤ b.1) :
    value (a + b) = value a * value b := by
  by_cases h : a.1 = 0
  · by_cases k : b.1 = 0
    · simp [value, h, k]
    · simp [value, h, k]
  · have hn : a.1 + b.1 ≠ 0 := by omega
    simp [value, h, hn]

/-- A factor of one has zero contribution. -/
@[simp] theorem record_one : record 1 = 0 := by
  simp [record, Prod.ext_iff]

/-- The data of two factors is additive if their product is nonzero. -/
theorem record_mul {x y : QQt} (h : x * y ≠ 0) :
    record (x * y) = record x + record y := by
  have hx := left_ne_zero_of_mul h
  have hy := right_ne_zero_of_mul h
  simp [record, h, hx, hy]

/-- Division subtracts the two unit contributions. -/
theorem record_div {x y : QQt} (h : x / y ≠ 0) :
    record (x / y) = record x - record y := by
  obtain ⟨hx, hy⟩ := div_ne_zero_iff.mp h
  rw [eq_sub_iff_add_eq, ← record_mul (by rwa [div_mul_cancel₀ x hy]), div_mul_cancel₀ x hy]

/-- Powers of nonzero factors multiply the additive contribution by the exponent. -/
theorem record_pow {x : QQt} (hx : x ≠ 0) (n : ℕ) : record (x ^ n) = n • record x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, record_mul (mul_ne_zero (pow_ne_zero _ hx) hx), ih, succ_nsmul]

/-- The same formula for possibly negative exponents. -/
theorem record_zpow {x : QQt} (hx : x ≠ 0) (n : ℤ) : record (x ^ n) = n • record x := by
  cases n with
  | ofNat n => simpa using record_pow hx n
  | negSucc n =>
    rw [zpow_negSucc, ← one_div, record_div (div_ne_zero one_ne_zero (pow_ne_zero _ hx)),
      record_pow hx, record_one, zero_sub]
    simp

/-- The contribution of a nonzero product is the sum over its factors. -/
theorem record_prod {ι : Type*} {s : Finset ι} {f : ι → QQt} (h : ∏ i ∈ s, f i ≠ 0) :
    record (∏ i ∈ s, f i) = ∑ i ∈ s, record (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha] at h ⊢
    rw [record_mul h, sum_insert ha, ih (right_ne_zero_of_mul h)]

/-- Both signs from a pair of reversed hooks cancel. -/
theorem sign_add_sign : record (-1) + record (-1) = 0 := by
  rw [← record_mul (by simp), neg_mul_neg, one_mul, record_one]

/-- The contribution of a plane binomial with exponents of q and u. -/
def bin (a b : ℤ) : EulerData := record (1 - macQ ^ a * u ^ b)

/-- The shift parameter u is invertible. -/
theorem u_ne_zero : u ≠ 0 := inv_ne_zero macT_ne_zero

/-- Inverting a nontrivial binomial introduces its determinant and one sign. -/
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

/-- Record all coordinate Euler factors with their multiplicities. -/
def euler (M : Multiset Weight) : EulerData :=
  (M.map fun w => bin (w .e1) (w .e2)).sum

/-- The Euler data respects direct sums. -/
theorem euler_add (M N : Multiset Weight) : euler (M+N) = euler M + euler N := by
  simp [euler]

/-- The count of zero factors in an ambient representation is nonnegative. -/
theorem euler_nonneg (M : Multiset Weight) : 0 ≤ (euler M).1 := by
  induction M using Multiset.induction_on with
  | empty => simp [euler]
  | cons a M ih =>
    rw [show euler (a ::ₘ M) = bin (a .e1) (a .e2) + euler M by simp [euler]]
    exact add_nonneg (record_nonneg _) ih

/-- A multiset of coordinates specializes to its actual Euler product,
including the case of a zero factor. -/
theorem value_euler (M : Multiset Weight) : value (euler M) = planeEuler M := by
  induction M using Multiset.induction_on with
  | empty => simp [value, euler, planeEuler]
  | cons a M ih =>
    rw [show euler (a ::ₘ M) = bin (a .e1) (a .e2) + euler M by simp [euler],
      bin, value_add (record_nonneg _) (euler_nonneg _), ih, value_record]
    simp [planeEuler, u]

/-- The exponent of the endpoint shift β in additive notation. -/
theorem record_beta : record beta = record macQ + record u := by
  rw [beta, div_eq_mul_inv]
  exact record_mul (mul_ne_zero macQ_ne_zero u_ne_zero)

/-- Inverting t changes the sign of its additive contribution. -/
theorem record_u : record u = -record macT := by
  rw [u, ← one_div, record_div (div_ne_zero one_ne_zero macT_ne_zero), record_one, zero_sub]

/-- A mapped finite set contributes the sum over the indexing set, so
coincident weights retain their original multiplicities. -/
theorem euler_map {ι : Type*} (s : Finset ι) (w : ι → Weight) :
    euler (s.val.map w) = ∑ i ∈ s, bin (w i .e1) (w i .e2) := by
  rw [euler, Multiset.map_map, sum_eq_multiset_sum]
  rfl
end MacdonaldFlow.Cone.Character
