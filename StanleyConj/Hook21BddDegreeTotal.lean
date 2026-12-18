import StanleyConj.Hook21BddEqualDegree
import StanleyConj.Hook21BddTotal

/-!
# The rational value of the matched series

This proves the summation in §3, “A coefficientwise comparison”, of
our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026). We extend the coefficients
of an ordinary power series by zero at negative indices. Each geometric
sequence is summed by a single binomial difference. We use this to
sum the matched series and identify the exact Macdonald residue.
No evaluation of an arbitrary formal series at one is used.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Degree

open Finset PowerSeries

variable {K : Type*} [Field K] {n : ℕ}

/-- Coefficients of an ordinary power series extended to all integer degrees. -/
def array (f : PowerSeries K) (d : ℤ) : K := if d < 0 then 0 else coeff d.toNat f

/-- A series has rational value `a` at one when its coefficients have
rational sum `a` in the finite-difference sense. -/
def AtOne (f : PowerSeries K) (a : K) : Prop := HasTotal (array f) a

namespace AtOne

variable {f g : PowerSeries K} {a b : K}

/-- A constant power series has just its constant term to sum. -/
theorem constant (a : K) : AtOne (C a) a := by
  refine HasTotal.single 0 ?_ ?_
  · intro d hd
    simp only [array, coeff_C]
    split_ifs <;> first | omega | rfl
  · simp [array]

/-- Coefficientwise addition gives additivity of rational values. -/
theorem add (hf : AtOne f a) (hg : AtOne g b) : AtOne (f + g) (a + b) := by
  have he : array (f + g) = fun d => array f d + array g d := by
    funext d
    simp only [array, map_add]
    split <;> simp
  rw [AtOne, he]
  exact HasTotal.add hf hg

/-- Scaling a series by a constant scales its rational value. -/
theorem scale (hf : AtOne f a) (c : K) : AtOne (C c * f) (c * a) := by
  have he : array (C c * f) = fun d => c * array f d := by
    funext d
    simp only [array, coeff_C_mul]
    split <;> simp
  rw [AtOne, he]
  exact HasTotal.scale hf c

/-- Rational values may be summed over a finite set. -/
theorem sum {I : Type*} (s : Finset I) {F : I → PowerSeries K} {A : I → K}
    (h : ∀ i ∈ s, AtOne (F i) (A i)) : AtOne (∑ i ∈ s, F i) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant (0 : K)
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The first difference of a geometric sequence with ratio `x` is the
unit mass at zero. -/
theorem geometric_value {x : K} (hx : 1 - x ≠ 0) :
    AtOne (geometric x) (1 / (1 - x)) := by
  apply HasTotal.clear 1 x hx
  refine HasTotal.single 0 ?_ ?_
  · intro d hd
    simp only [difference, array, geometric, coeff_rescale, coeff_mk, Pi.one_apply, mul_one]
    split_ifs <;> first | omega | (rw [mul_zero, sub_zero]) | skip
    rw [show d.toNat = (d - 1).toNat + 1 by omega, pow_succ, mul_comm, sub_self]
  · simp [difference, array, geometric, coeff_rescale, hx]

/-- Rescaling a geometric series multiplies its ratio by the scale. -/
private theorem rescale_geometric (x t : K) : rescale t (geometric x) = geometric (x * t) := by
  ext d
  simp only [geometric, coeff_rescale, coeff_mk, Pi.one_apply, mul_one, mul_pow, mul_comm]

/-- A rescaled side of the path has the expected product as its rational
value whenever none of its factors have a pole at one. -/
theorem side_value {x : Fin n → K} (hi : Function.Injective x) (hx : ∀ i, x i ≠ 0)
    (β t : K) (ht : ∀ i, 1 - x i * t ≠ 0) :
    AtOne (rescale t (side β x)) (∏ i, (β - x i * t) / (1 - x i * t)) := by
  have hs (i) : t ≠ (x i)⁻¹ := by
    intro he
    apply ht i
    rw [he, mul_inv_cancel₀ (hx i), sub_self]
  rw [partial_fractions hi hx β t hs, side_partial hi hx]
  have he (v : K) : rescale t (C v) = C v := by
    ext k
    rw [coeff_rescale, coeff_C]
    split
    · subst k; simp
    · rw [mul_zero]
  simp only [map_add, map_one, map_mul, he, map_sum, rescale_geometric]
  apply add (by simpa using constant (1 : K))
  refine scale (sum _ fun i _ => ?_) _
  simpa only [mul_one_div] using (geometric_value (ht i)).scale (kernelCoeff β x i)

end AtOne

/-- Changing the column variables by a common nonzero factor does not
change their kernel coefficients. -/
theorem kernelCoeff_div {β : K} (hβ : β ≠ 0) (y : Fin n → K) (j : Fin n) :
    kernelCoeff β (fun i => y i / β) j = kernelCoeff β y j := by
  apply prod_congr rfl
  intro i _
  dsimp only
  rw [← mul_div_assoc, ← sub_div, ← sub_div, div_div_div_cancel_right₀ hβ]

/-- Multiplying a row factor by `β` clears the change of normalization
between the kernel sum and the side series. -/
private theorem side_kernel {β : K} (hβ : β ≠ 0) (x y : Fin n → K) :
    (∑ j, kernelCoeff β y j * ∏ i, (β - x i * y j) / (1 - x i * y j)) =
      β ^ n * kernelSum β (fun j => y j / β) x := by
  rw [kernelSum, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [kernelCoeff_div hβ, mul_left_comm, ← Fin.prod_const n β, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [mul_div_cancel₀ _ hβ, mul_comm (y j) (x i), ← mul_div_assoc]
  congr 1
  field_simp

/-- The matched series has rational value
`β^n (1 - (1-β) β^(n-1) gMacF)`. This is the equal-degree identity
in the written comparison with the constant term of (7). -/
theorem matched_value {m : ℕ} {β : K} {x y : Fin (m + 1) → K}
    (hβ : β ≠ 0) (hi : Function.Injective x) (hj : Function.Injective y)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0) (hxy : ∀ i j, 1 - x i * y j ≠ 0) :
    AtOne (matched β x y)
      (β ^ (m + 1) * (1 - (1 - β) * (β ^ m * gMacF (m + 1) x y β⁻¹))) := by
  have ht := AtOne.sum univ (fun j _ =>
    (AtOne.side_value hi hx β (y j) (fun i => hxy i j)).scale (kernelCoeff β y j))
  rw [side_kernel hβ, kernelSum_gMacF hβ hy] at ht
  rw [matched_eq hj hy]
  convert (AtOne.constant (β ^ (m + 1))).add (ht.scale (β - 1)) using 1
  ring

end UnionCorr.Zeta.HookFan.Degree
