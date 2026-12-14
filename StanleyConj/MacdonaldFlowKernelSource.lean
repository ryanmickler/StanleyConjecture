import StanleyConj.MacdonaldFlowWeights
import StanleyConj.KernelSymmetry
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The constant term at one intermediate vertex

In `fd31fdf:notes/bdd_kernel_flows.md`, §2, the first constant term
in a block either leaves the source alphabet unchanged or selects one
letter. We prove the partial fractions on every subset of the alphabet
using the Lagrange identity in `KernelSymmetry`. Clearing each factor
in the fraction field of a power series ring then gives the coefficient
identity for all nonnegative throughputs.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]

/-- The coefficient of a chosen letter before the factor 1−z.
The set S is the current alphabet. -/
def residue (z : K) (x : ι → K) (S : Finset ι) (i : ι) : K :=
  ∏ j ∈ S.erase i, (x i - z * x j) / (x i - x j)

/-- Add the argument y as an interpolation node. Its term is the
product of all boundary factors at y. -/
theorem lagrange (z : K) {x : ι → K} (hx : Function.Injective x) (S : Finset ι)
    (y : K) (hy : ∀ i ∈ S, y ≠ x i) :
    (∏ i ∈ S, (y - z * x i) / (y - x i)) +
      ∑ i ∈ S, (1-z) * x i / (x i - y) * residue z x S i = 1 := by
  let v : Option ι → K := fun a => a.elim y x
  have hv : Set.InjOn v (↑(insertNone S) : Set (Option ι)) := by
    rintro (_|i) hi (_|j) hj he
    · rfl
    · exact (hy j (by simpa using hj) he).elim
    · exact (hy i (by simpa using hi) he.symm).elim
    · exact congrArg some (hx he)
  have he := Lagrange.sum_prod_sub_div_prod_sub_eq_one hv S (fun i => z * x i) (by simp)
  rw [sum_insertNone] at he
  refine Eq.trans ?_ he
  congr 1
  · have hh : (insertNone S).erase none = S.image some := by
      ext i
      cases i <;> simp
    rw [hh, prod_image (fun _ _ _ _ e => Option.some.inj e), prod_div_distrib]
    rfl
  · refine sum_congr rfl fun i hi => ?_
    have hh : (insertNone S).erase (some i) = insertNone (S.erase i) := by
      ext j
      cases j <;> simp
    rw [hh, prod_insertNone, ← mul_prod_erase S (fun j => v (some i) - z * x j) hi,
      mul_div_mul_comm, ← prod_div_distrib]
    change _ = (x i - z*x i) / (x i-y) * residue z x S i
    rw [sub_mul, one_mul]

/-- The residues on any subalphabet sum to the numerator of its
z-integer. This is the interpolation identity at y = 0. -/
theorem residue_sum (z : K) {x : ι → K} (hx : Function.Injective x)
    (hn : ∀ i, x i ≠ 0) (S : Finset ι) :
    (1-z) * ∑ i ∈ S, residue z x S i = 1 - z ^ S.card := by
  have he := lagrange z hx S 0 (fun i _ => (hn i).symm)
  have hd (i : ι) : (0 - z*x i) / (0 - x i) = z := by
    rw [zero_sub, zero_sub, neg_div_neg_eq, mul_div_cancel_right₀ _ (hn i)]
  simp only [hd, prod_const, sub_zero, mul_div_cancel_right₀ _ (hn _), ← mul_sum] at he
  exact eq_sub_of_add_eq (by rw [add_comm]; exact he)

/-- Boundary partial fractions for any subalphabet. -/
theorem partial_fractions (z : K) {x : ι → K} (hx : Function.Injective x)
    (hn : ∀ i, x i ≠ 0) (S : Finset ι) {y : K} (hy : ∀ i ∈ S, y ≠ x i) :
    (∏ i ∈ S, (y - z * x i) / (y - x i)) = z ^ S.card +
      (1-z) * ∑ i ∈ S, residue z x S i * (y / (y - x i)) := by
  have he := lagrange z hx S y hy
  have hs := residue_sum z hx hn S
  rw [eq_sub_iff_add_eq.mpr he]
  rw [show z ^ S.card = 1 - (1-z) * ∑ i ∈ S, residue z x S i by rw [hs, sub_sub_cancel],
    mul_sum, mul_sum]
  rw [show ∀ a b c : K, a - b + c = a - (b - c) from fun a b c => by ring, sub_right_inj, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have ht := sub_ne_zero.mpr (hy i hi)
  rw [← neg_sub y (x i), div_neg]
  field_simp
  ring

open PowerSeries

/-- Geometric series at the source letter x. -/
def geometric (x : K) : PowerSeries K := rescale x (mk 1)

/-- The geometric series has the expected linear inverse. -/
theorem geometric_mul (x : K) : geometric x * (1 - C x * X) = 1 := by
  simpa only [geometric, map_mul, map_sub, map_one, rescale_X] using
    congrArg (rescale x) (mk_one_mul_one_sub_eq_one (S := K))

/-- The series Ω(xT) in T for a boundary edge. -/
def omegaSeries (z x : K) : PowerSeries K := C z + C (1-z) * geometric x

/-- Positive throughput gives the boundary weight times the source
monomial, and an unused edge has constant term one. -/
theorem omega_coeff (z x : K) (d : ℕ) :
    coeff d (omegaSeries z x) = (if d = 0 then 1 else 1-z) * x ^ d := by
  simp only [omegaSeries, map_add, coeff_C, coeff_C_mul, geometric, coeff_rescale,
    coeff_mk, Pi.one_apply]
  cases d <;> simp

/-- Clearing the power series denominator gives the linear numerator. -/
theorem omega_mul (z x : K) :
    omegaSeries z x * (1 - C x * X) = 1 - C (z*x) * X := by
  rw [omegaSeries, add_mul, mul_assoc, geometric_mul, map_sub, map_one, map_mul]
  ring

/-- The type A series cancels a source factor at the selected letter. -/
theorem omega_inverse {z : K} (hz : z ≠ 0) (x : K) :
    omegaSeries z x * omegaSeries z⁻¹ (z*x) = 1 := by
  apply mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (geometric_mul (z*x)))
  rw [mul_assoc, omega_mul, inv_mul_cancel_left₀ hz, omega_mul, one_mul]

/-- The source series for a currently available set of letters. -/
def source (z : K) (x : ι → K) (S : Finset ι) := ∏ i ∈ S, omegaSeries z (x i)

/-- The partial fraction identity in the power series ring, with no
choice of convergence domain. Use the reciprocal series variable as
the additional Lagrange node. -/
theorem source_eq (z : K) {x : ι → K} (hx : Function.Injective x)
    (hn : ∀ i, x i ≠ 0) (S : Finset ι) :
    source z x S = C (z ^ S.card) +
      C (1-z) * ∑ i ∈ S, C (residue z x S i) * geometric (x i) := by
  let F := FractionRing (PowerSeries K)
  let m : PowerSeries K →+* F := algebraMap _ _
  let a : K →+* F := m.comp C
  let y := (m X)⁻¹
  have hm : Function.Injective m := IsFractionRing.injective _ _
  have ht : m X ≠ 0 := (map_ne_zero_iff m hm).mpr X_ne_zero
  have h1 (b : K) : m (geometric b) * (1 - a b * m X) = 1 := by
    simpa only [map_mul, map_sub, map_one, a, RingHom.comp_apply] using
      congrArg m (geometric_mul b)
  have hd (b : K) : 1 - a b * m X ≠ 0 := right_ne_zero_of_mul_eq_one (h1 b)
  have he (b : K) : y - a b = (1 - a b * m X) / m X := by
    unfold y
    rw [sub_div, one_div, mul_div_cancel_right₀ _ ht]
  have hg (b : K) : m (geometric b) = y / (y - a b) := by
    rw [he, div_div_eq_mul_div, show y * m X = 1 from inv_mul_cancel₀ ht]
    exact (eq_div_iff (hd b)).mpr (h1 b)
  have hf (b : K) : m (omegaSeries z b) = (y - a z * a b) / (y - a b) := by
    rw [← map_mul, he, he, div_div_div_cancel_right₀ ht]
    apply (eq_div_iff (hd b)).mpr
    simpa only [map_mul, map_sub, map_one, a, RingHom.comp_apply] using
      congrArg m (omega_mul z b)
  have hr (i : ι) : m (C (residue z x S i)) = residue (a z) (a ∘ x) S i := by
    change a _ = _
    simp only [residue, map_prod, map_div₀, map_sub, map_mul, Function.comp_apply]
  have hy (i : ι) (_ : i ∈ S) : y ≠ (a ∘ x) i := sub_ne_zero.mp (by
    rw [Function.comp_apply, he]
    exact div_ne_zero (hd _) ht)
  have hp := partial_fractions (a z) (a.injective.comp hx)
    (fun i => (map_ne_zero_iff a a.injective).mpr (hn i)) S hy
  apply hm
  rw [source, map_prod, map_add, map_mul, map_sum]
  simp only [hf, map_mul, hr, hg]
  rw [show m (C (z^S.card)) = (a z)^S.card from map_pow a _ _,
    show m (C (1-z)) = 1 - a z by change a (1-z) = _; rw [map_sub, map_one]]
  exact hp

/-- The degree-d coefficient of the incoming product for a set S of
distinct nonzero source letters. Extracting coefficients from
`source_eq` gives a contribution z^|S| at the zero node when d = 0,
and a residue times the d-th power of each available letter. The
convention 0^0 = 1 includes idle positions. `rowValue_sum` applies
this coefficient formula to the outgoing edges of one vertex. -/
theorem source_coeff (z : K) {x : ι → K} (hx : Function.Injective x)
    (hn : ∀ i, x i ≠ 0) (S : Finset ι) (d : ℕ) :
    coeff d (source z x S) = z ^ S.card * (0:K)^d +
      ∑ i ∈ S, ((1-z) * residue z x S i) * (x i)^d := by
  rw [source_eq z hx hn S, map_add, coeff_C, coeff_C_mul, map_sum, mul_sum]
  simp only [coeff_C_mul, geometric, coeff_rescale, coeff_mk, Pi.one_apply, mul_one, mul_assoc]
  cases d <;> simp

/-- A selected source is removed from the available alphabet for
later vertices in its block by the type A edge. -/
theorem source_erase {z : K} (hz : z ≠ 0) (x : ι → K) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    source z x S * omegaSeries z⁻¹ (z*x i) = source z x (S.erase i) := by
  rw [source, ← mul_prod_erase S _ hi, mul_right_comm, omega_inverse hz, one_mul]
  rfl

/-- For z ≠ 0 and i ∈ S, multiply the source product by the series
that cancels its i-th factor and then by the factor with new letter b.
The result replaces xᵢ by b on the same index set. In the graph,
the two internal edge types implement this substitution between blocks.
Within one block only `source_erase` occurs, so a selected letter
cannot be selected twice in that block. -/
theorem source_shift {z : K} (hz : z ≠ 0) (x : ι → K) {S : Finset ι} {i : ι}
    (hi : i ∈ S) (b : K) :
    source z x S * omegaSeries z⁻¹ (z*x i) * omegaSeries z b =
      source z (Function.update x i b) S := by
  rw [source_erase hz x hi, source, source, ← mul_prod_erase S _ hi, Function.update_self, mul_comm]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
end MacdonaldFlow.Kernel
