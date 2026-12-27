import StanleyConj.HookRibbonUniversal
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Mixed differences in any number of characters

Let `x` be a family of characters. A mixed difference expansion of order `d` is a sum
of ordinary monomials in the `x i` times products of exactly `d` differences `x i - 1`.
The factors may repeat. We use this condition in a commutative ring, including the
fraction field of a polynomial ring where the Macdonald coefficient is computed.

`Mixed.polynomial` gives the coefficients in the unshifted characters as a polynomial
over `ℕ` in two copies of the variables, homogeneous of degree `d` in the second copy.
`Mixed.translated` then gives a polynomial over `ℕ` in the differences alone with no
terms of total degree less than `d`. Both statements allow the original characters
to be dependent. `UniversalActiveExpansion.mixed` applies this to a hook active factor
at any admissible values which are monomials in the characters.
-/

noncomputable section

namespace SymFun.HookRibbon

open MvPolynomial

namespace Characters

variable {σ R : Type*} [CommRing R]

/-- A mixed difference expansion in `x`. Multiplication adds the orders.
The zero sum has every order. -/
inductive Mixed (x : σ → R) : ℕ → R → Prop where
  /-- The empty sum has any prescribed order. -/
  | zero (d : ℕ) : Mixed x d 0
  /-- The empty product has order zero. -/
  | one : Mixed x 0 1
  /-- A character can occur in a coefficient. -/
  | var (i : σ) : Mixed x 0 (x i)
  /-- Each difference contributes one to the order. -/
  | sub (i : σ) : Mixed x 1 (x i - 1)
  /-- Add expansions of equal order. -/
  | add {d : ℕ} {y z : R} : Mixed x d y → Mixed x d z → Mixed x d (y + z)
  /-- Multiply expansions and add their orders. -/
  | mul {d e : ℕ} {y z : R} : Mixed x d y → Mixed x e z → Mixed x (d + e) (y * z)

variable {x : σ → R} {d e : ℕ} {y z : R}

/-- The first copy indexes coefficients and the second copy indexes differences. -/
def differenceDegree : σ ⊕ σ → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

/-- An order-`d` expansion has coefficients in `ℕ[x]`. The second set of variables
records the exponents of the differences, whose sum in each term is exactly `d`. -/
theorem Mixed.polynomial (h : Mixed x d y) :
    ∃ P : MvPolynomial (σ ⊕ σ) ℕ, P.IsWeightedHomogeneous differenceDegree d ∧
      aeval (Sum.elim x (fun i => x i - 1)) P = y := by
  induction h with
  | zero d => exact ⟨0, isWeightedHomogeneous_zero _ _ _, map_zero _⟩
  | one => exact ⟨1, isWeightedHomogeneous_one _ _, map_one _⟩
  | var i => exact ⟨X (.inl i), isWeightedHomogeneous_X ℕ differenceDegree (.inl i), aeval_X _ _⟩
  | sub i => exact ⟨X (.inr i), isWeightedHomogeneous_X ℕ differenceDegree (.inr i), aeval_X _ _⟩
  | add _ _ ih ik =>
    obtain ⟨P, hp, rfl⟩ := ih
    obtain ⟨Q, hq, rfl⟩ := ik
    exact ⟨P + Q, hp.add hq, map_add _ _ _⟩
  | mul _ _ ih ik =>
    obtain ⟨P, hp, rfl⟩ := ih
    obtain ⟨Q, hq, rfl⟩ := ik
    exact ⟨P * Q, hp.mul hq, map_mul _ _ _⟩

/-- After translation `x i = 1 + Z i` the polynomial has natural coefficients and
all monomials have total degree at least `d`. -/
theorem Mixed.translated (h : Mixed x d y) :
    ∃ P : MvPolynomial σ ℕ, (∀ m ∈ P.support, d ≤ Finsupp.degree m) ∧
      aeval (fun i => x i - 1) P = y := by
  classical
  induction h with
  | zero d => exact ⟨0, by simp, map_zero _⟩
  | one => exact ⟨1, fun _ _ => Nat.zero_le _, map_one _⟩
  | var i => exact ⟨1 + X i, fun _ _ => Nat.zero_le _, by simp⟩
  | sub i =>
    refine ⟨X i, ?_, aeval_X _ _⟩
    intro m hm
    simp only [support_X, Finset.mem_singleton] at hm
    simp [hm]
  | add _ _ ih ik =>
    obtain ⟨P, hp, rfl⟩ := ih
    obtain ⟨Q, hq, rfl⟩ := ik
    refine ⟨P + Q, ?_, map_add _ _ _⟩
    intro m hm
    exact (Finset.mem_union.mp (support_add hm)).elim (hp m) (hq m)
  | mul _ _ ih ik =>
    obtain ⟨P, hp, rfl⟩ := ih
    obtain ⟨Q, hq, rfl⟩ := ik
    refine ⟨P * Q, ?_, map_mul _ _ _⟩
    intro m hm
    obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp (support_mul P Q hm)
    rw [map_add]
    exact Nat.add_le_add (hp i hi) (hq j hj)

/-- An ordinary monomial in the specified characters, including 1. -/
def IsMonomial (x : σ → R) (y : R) : Prop :=
  ∃ m : σ →₀ ℕ, y = m.prod (fun i n => x i ^ n)

/-- Every character is an ordinary monomial. -/
theorem IsMonomial.var (x : σ → R) (i : σ) : IsMonomial x (x i) :=
  ⟨Finsupp.single i 1, by simp⟩

/-- The order-zero and order-one expansions for a product follow from
`yz - 1 = (y - 1) z + (z - 1)`. -/
theorem mixed_mul_sub_one (hy : Mixed x 0 y ∧ Mixed x 1 (y - 1))
    (hz : Mixed x 0 z ∧ Mixed x 1 (z - 1)) :
    Mixed x 0 (y * z) ∧ Mixed x 1 (y * z - 1) := by
  refine ⟨hy.1.mul hz.1, ?_⟩
  rw [show y * z - 1 = (y - 1) * z + (z - 1) by ring]
  exact (hy.2.mul hz.1).add hz.2

/-- A product of powers expands in order zero, and subtracting 1 gives order one. -/
theorem mixed_prod_pow {ι : Type*} (s : Finset ι) (f : ι → R) (m : ι → ℕ)
    (h : ∀ i, Mixed x 0 (f i) ∧ Mixed x 1 (f i - 1)) :
    Mixed x 0 (∏ i ∈ s, f i ^ m i) ∧ Mixed x 1 ((∏ i ∈ s, f i ^ m i) - 1) := by
  classical
  have base : Mixed x 0 1 ∧ Mixed x 1 (1 - 1) :=
    ⟨.one, by rw [sub_self]; exact .zero _⟩
  induction s using Finset.induction_on with
  | empty => simpa using base
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    apply mixed_mul_sub_one _ ih
    induction m i with
    | zero => simpa using base
    | succ n hn => rw [pow_succ]; exact mixed_mul_sub_one hn (h i)

/-- Subtracting 1 from any monomial with nonnegative integer exponents gives
a mixed expansion of order one. The monomial itself has order zero. -/
theorem IsMonomial.mixed (h : IsMonomial x y) : Mixed x 0 y ∧ Mixed x 1 (y - 1) := by
  obtain ⟨m, rfl⟩ := h
  exact mixed_prod_pow m.support x m fun i => ⟨.var i, .sub i⟩

end Characters

open Characters

variable {σ : Type*} {F : Type} [Field F] {p a d : ℕ} {x : σ → F} {g : HookVar p → F}

/-- A monomial in the hook variables specializes to a coefficient of order zero,
and subtracting one gives a factor of order one. -/
theorem mixed_mono (hg : ∀ v, Characters.IsMonomial x (g v)) (m : HookVar p →₀ ℕ) :
    Mixed x 0 (mono g m) ∧ Mixed x 1 (mono g m - 1) := by
  rw [mono_eq_prod]
  exact mixed_prod_pow _ _ _ fun i => (hg i).mixed

/-- Orienting every binomial as `m - 1` gives the common sign `(-1)^d`
for a product of `d` binomials `1 - m`. -/
theorem mixed_binomials {ι : Type*} (f : ι → F) (hf : ∀ i, Mixed x 1 (f i - 1))
    (s : Multiset ι) :
    Mixed x s.card ((-1) ^ s.card * (s.map fun i => 1 - f i).prod) := by
  induction s using Multiset.induction_on with
  | empty => simpa using (Mixed.one (x := x))
  | cons i s ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ,
      show (-1 : F) ^ s.card * -1 * ((1 - f i) * (s.map fun j => 1 - f j).prod) =
        ((-1) ^ s.card * (s.map fun j => 1 - f j).prod) * (f i - 1) by ring]
    exact ih.mul (hf i)

/-- Substitution of monomials in any number of characters preserves the prescribed
number of differences in a hook sum. -/
theorem HookData.mixed {M : Multiset ((HookVar p →₀ ℕ) × Multiset (HookVar p →₀ ℕ))}
    (hM : HookData d M) (hg : ∀ v, Characters.IsMonomial x (g v)) :
    Mixed x d ((-1) ^ d * hookSum g M) := by
  induction M using Multiset.induction_on with
  | empty => simp [hookSum]; exact .zero _
  | cons e M ih =>
    have he := (hM e (Multiset.mem_cons_self _ _)).1
    have hm := ih fun y hy => hM y (Multiset.mem_cons_of_mem hy)
    rw [hookSum, Multiset.map_cons, Multiset.sum_cons, mul_add, mul_left_comm]
    apply Mixed.add _ hm
    have hb := mixed_binomials (mono g) (fun i => (mixed_mono hg i).2) e.2
    rw [he] at hb
    simpa only [zero_add] using (mixed_mono hg e.1).1.mul hb

/-- For a universal expansion, the active factor with its orientation sign has
a mixed difference expansion of order `p² + 1`. The substituted spans and gaps may
involve any collection of symmetry variables with nonnegative exponents. -/
theorem UniversalActiveExpansion.mixed (h : UniversalActiveExpansion p a)
    (ha : Admissible g) (hg : ∀ v, Characters.IsMonomial x (g v)) :
    Mixed x (p ^ 2 + 1) ((-1) ^ (p ^ 2 + 1) *
      activeFactor p a (g .q / g .t) (nodeXU g) (nodeYU g)) := by
  obtain ⟨M, hm, hv⟩ := h
  rw [hv F g ha]
  exact hm.mixed hg

/-- Append all linear equations to a hook active factor. If the number of linear
equations plus `p² + 1` is `2N`, the two signs cancel. This is the product with the
linear factors written as `1 - v` for oriented characters `v`. -/
theorem UniversalActiveExpansion.mixed_with_linear (h : UniversalActiveExpansion p a)
    (ha : Admissible g) (hg : ∀ v, Characters.IsMonomial x (g v))
    {E : Type*} [Fintype E] (v : E → F) (hv : ∀ i, Characters.IsMonomial x (v i))
    {N : ℕ} (hc : Fintype.card E + (p ^ 2 + 1) = 2 * N) :
    Mixed x (2 * N) ((∏ i, (1 - v i)) *
      activeFactor p a (g .q / g .t) (nodeXU g) (nodeYU g)) := by
  have hE := mixed_binomials v (fun i => (hv i).mixed.2) (Finset.univ : Finset E).val
  rw [Finset.card_val, Finset.card_univ] at hE
  have hh := hE.mul (h.mixed ha hg)
  rw [mul_mul_mul_comm, ← pow_add, hc, Even.neg_one_pow (even_two_mul N), one_mul] at hh
  exact hh

end SymFun.HookRibbon
