import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Finite differences and rational sums of lattice arrays

In the path argument of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), §§3 and 6, a sum over an infinite lattice represents a rational
function. The weights are included in the array. A finite sequence of
binomial differences leaves a finitely supported numerator. Dividing its
sum by the values of those binomials determines the rational sum. All
differences must have nonzero value at the chosen parameters.

This implements the comparison by finite operations, with no assertion
of convergence of a series at the physical characters.
-/

noncomputable section

open Function

namespace UnionCorr.Zeta.HookFan

variable {G K : Type*} [AddCommGroup G] [Field K]

/-- A translate by `v` with weight `c`, subtracted from the original
array. This implements multiplication by the binomial `1-c X^v`. -/
def difference (v : G) (c : K) (f : G → K) (x : G) : K := f x - c * f (x - v)

/-- An array has rational sum `a` if finite binomial differences reduce
it to a finitely supported array with the corresponding numerator sum. -/
inductive HasTotal : (G → K) → K → Prop
  /-- A finite sum represents its usual value. -/
  | finite {f : G → K} {a : K} (hf : HasFiniteSupport f) (ha : ∑ᶠ x, f x = a) : HasTotal f a
  /-- A binomial with nonzero value may be cleared. -/
  | clear {f : G → K} {a : K} (v : G) (c : K) (hc : 1 - c ≠ 0)
      (h : HasTotal (difference v c f) ((1 - c) * a)) : HasTotal f a

namespace HasTotal

variable {f g : G → K} {a b : K}

/-- A difference of a finitely supported array has finite support. -/
private theorem finite_difference (h : HasFiniteSupport f) (v : G) (c : K) :
    HasFiniteSupport (difference v c f) :=
  h.sub (HasFiniteSupport.mul_right (fun _ => c)
    (h.preimage (Equiv.subRight v).injective.injOn))

/-- Taking a binomial difference multiplies a finite sum by `1-c`. -/
private theorem sum_difference (h : HasFiniteSupport f) (v : G) (c : K) :
    (∑ᶠ x, difference v c f x) = (1 - c) * ∑ᶠ x, f x := by
  have ht : HasFiniteSupport (fun x => f (x - v)) := h.preimage (Equiv.subRight v).injective.injOn
  have hs : (∑ᶠ x, f (x - v)) = ∑ᶠ x, f x := finsum_comp_equiv (Equiv.subRight v)
  unfold difference
  have hct : HasFiniteSupport (fun x => c * f (x - v)) :=
    HasFiniteSupport.mul_right (fun _ => c) ht
  rw [finsum_sub_distrib h hct, ← mul_finsum, hs]
  ring

/-- Difference operators commute since their translations commute. -/
theorem difference_comm (v w : G) (c d : K) (f : G → K) :
    difference v c (difference w d f) = difference w d (difference v c f) := by
  funext x
  simp only [difference, sub_right_comm x v w]
  ring

/-- A further difference multiplies the rational sum by its binomial.
The new binomial itself need not be invertible. -/
theorem diff (h : HasTotal f a) (v : G) (c : K) :
    HasTotal (difference v c f) ((1 - c) * a) := by
  induction h with
  | finite hf ha =>
    exact .finite (finite_difference hf v c) (by rw [sum_difference hf, ha])
  | clear w d hd _ ih =>
    apply clear w d hd
    rw [difference_comm, mul_left_comm]
    exact ih

/-- Any rational sum of a finite array agrees with its ordinary sum. -/
theorem of_finite (h : HasTotal f a) (hf : HasFiniteSupport f) : (∑ᶠ x, f x) = a := by
  induction h with
  | finite _ ha => exact ha
  | clear v c hc _ ih =>
    apply mul_left_cancel₀ hc
    rw [← sum_difference hf]
    exact ih (finite_difference hf v c)

/-- The rational sum does not depend on the differences used to compute it. -/
theorem unique (h : HasTotal f a) (k : HasTotal f b) : a = b := by
  induction h generalizing b with
  | finite hf ha => exact ha.symm.trans (k.of_finite hf)
  | clear v c hc _ ih => exact mul_left_cancel₀ hc (ih (k.diff v c))

/-- A constant factor can be taken outside a rational sum. -/
theorem scale (h : HasTotal f a) (c : K) : HasTotal (fun x => c * f x) (c * a) := by
  induction h with
  | finite hf ha =>
    exact .finite (HasFiniteSupport.mul_right (fun _ => c) hf) (by rw [← mul_finsum, ha])
  | @clear f a v d hd _ ih =>
    apply clear v d hd
    have he : difference v d (fun x => c * f x) = fun x => c * difference v d f x := by
      funext x
      unfold difference
      ring
    rw [he, mul_left_comm]
    exact ih

/-- Difference distributes over addition of arrays. -/
private theorem difference_add (v : G) (c : K) (f g : G → K) :
    difference v c (fun x => f x + g x) = fun x => difference v c f x + difference v c g x := by
  funext x
  simp only [difference, mul_add]
  ring

/-- One of the two arrays in this preliminary additivity step is finite. -/
private theorem add_finite (h : HasTotal f a) (hg : HasFiniteSupport g) :
    HasTotal (fun x => f x + g x) (a + ∑ᶠ x, g x) := by
  induction h generalizing g with
  | finite hf ha => exact .finite (hf.add hg) (by rw [finsum_add_distrib hf hg, ha])
  | clear v c hc _ ih =>
    apply clear v c hc
    rw [difference_add, mul_add, ← sum_difference hg]
    exact ih (finite_difference hg v c)

/-- Two rational sums can be added by clearing both sets of denominators. -/
theorem add (h : HasTotal f a) (k : HasTotal g b) :
    HasTotal (fun x => f x + g x) (a + b) := by
  induction k generalizing f a with
  | finite hg hb => rw [← hb]; exact h.add_finite hg
  | clear v c hc _ ih =>
    apply clear v c hc
    rw [difference_add, mul_add]
    exact ih (h.diff v c)

/-- A difference of two rational sums is the sum of the difference. -/
theorem sub (h : HasTotal f a) (k : HasTotal g b) :
    HasTotal (fun x => f x - g x) (a - b) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (k.scale (-1))

/-- The zero array has rational sum zero. -/
theorem zero : HasTotal (fun _ : G => (0 : K)) 0 :=
  .finite hasFiniteSupport_zero (by simp)

/-- An array supported at one point has rational sum equal to its value there. -/
theorem single (x : G) (hx : ∀ y, y ≠ x → f y = 0) (he : f x = a) : HasTotal f a := by
  refine .finite ((Set.finite_singleton x).subset ?_) ((finsum_eq_single f x hx).trans he)
  intro y hy
  exact show y = x from by_contra fun h => hy (hx y h)

/-- A finite collection of rational sums may be summed term by term. -/
theorem sum {I : Type*} (s : Finset I) {F : I → G → K} {A : I → K}
    (h : ∀ i ∈ s, HasTotal (F i) (A i)) :
    HasTotal (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (G := G) (K := K))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end HasTotal

end UnionCorr.Zeta.HookFan
