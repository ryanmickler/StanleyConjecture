import StanleyConj.MacdonaldFlowWeights
import StanleyConj.KernelSymmetry
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Partial fractions of the source product at one intermediate vertex

The modules `MacdonaldFlowKernel*`, in the namespace
`MacdonaldFlow.Kernel`, prove `MacdonaldFlow.clearedWordIdentity`. For
a word κ, the signed edge and block sum over the integral points of the
projected flow polytope equals the shift sum of κ
(`MacdonaldFlow.shiftSum`), the expansion of a product of Macdonald
difference operators, applied to the cleared product
(`MacdonaldFlow.clearedProduct`). The proof has four steps, numbered as
in `notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. Step 1 shows that one block of intermediate
vertices acts on the source letters as one elementary shift. This
module proves the partial fraction expansion used at each single vertex
of a block.

## Notation

Let K be a field, z an element of K and x : ι → K an alphabet of
letters indexed by ι. For a finite set S of indices put

    Ω_z(v) := (1 − z v)/(1 − v),
    ρ_S(i) := ∏_{j ∈ S, j ≠ i} (xᵢ − z xⱼ)/(xᵢ − xⱼ)   (`residue`).

The series of Ω_z(xT) in the power series ring K⟦T⟧ is `omegaSeries`.
Its coefficient of T^b is 1 for b = 0 and (1 − z) x^b for b > 0. In the
flow graph this is the series of a boundary edge with letter x, and the
exponent b is the flow on the edge. The *source product* over S is
∏_{i ∈ S} Ω_z(xᵢ T) (`source`). At an intermediate vertex it is the
product of the series of the boundary edges arriving from the sources
in S, and the exponent of T is the throughput of the vertex. Later
modules take z := t/q in the field ℚ(q,t).

## Main results

* `MacdonaldFlow.Kernel.partial_fractions`: for pairwise distinct
  nonzero letters and y different from every xᵢ with i ∈ S,
    ∏_{i ∈ S} (y − z xᵢ)/(y − xᵢ) = z^|S| + (1 − z) ∑_{i ∈ S} ρ_S(i) y/(y − xᵢ).
* `MacdonaldFlow.Kernel.source_eq`: the same expansion of the source
  product in K⟦T⟧, with y = T⁻¹.
* `MacdonaldFlow.Kernel.source_coeff`: the coefficient of T^d in the
  source product is z^|S| 0^d + ∑_{i ∈ S} (1 − z) ρ_S(i) xᵢ^d. Thus a
  vertex either uses the zero node, which contributes only at
  throughput zero, or selects one letter xᵢ.
* `MacdonaldFlow.Kernel.source_erase` and
  `MacdonaldFlow.Kernel.source_shift`: multiplying by the series of a
  type A edge removes a selected letter from the source product, and
  multiplying in addition by the series of a type B edge replaces it by
  another letter.

## Sources

The partial fraction identity for A_X(y) := ∏ⱼ Ω(Xⱼ/y) and its use in
the proof of (3) are in the note `bdd_kernel_flows.md`, §2, on the
unpushed branch `codex/bdd-circular-lattice` (commit `fd31fdf`). The
proof here uses the Lagrange interpolation identity in
`StanleyConj.KernelSymmetry`. The Lean outline is step 1 of
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]

/-- The residue ρ_S(i) := ∏_{j ∈ S, j ≠ i} (xᵢ − z xⱼ)/(xᵢ − xⱼ) of the
letter xᵢ in the alphabet indexed by S. In `partial_fractions` it is
the coefficient of (1 − z) y/(y − xᵢ). For distinct nonzero letters it
equals ∏_{j ∈ S, j ≠ i} Ω_z(xⱼ/xᵢ), with Ω_z(v) := (1 − z v)/(1 − v). -/
def residue (z : K) (x : ι → K) (S : Finset ι) (i : ι) : K :=
  ∏ j ∈ S.erase i, (x i - z * x j) / (x i - x j)

/-- For an injective alphabet x, a finite set S and an element y different
from every xᵢ with i ∈ S,

    ∏_{i ∈ S} (y − z xᵢ)/(y − xᵢ) + ∑_{i ∈ S} (1 − z) xᵢ/(xᵢ − y) ρ_S(i) = 1.

This is `Lagrange.sum_prod_sub_div_prod_sub_eq_one` for the nodes y and
xᵢ (i ∈ S) and the values z xᵢ. The first product is the term of the
node y. -/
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

/-- For an injective alphabet of nonzero letters and a finite set S,
(1 − z) ∑_{i ∈ S} ρ_S(i) = 1 − z^|S|. This is `lagrange` at y = 0. -/
theorem residue_sum (z : K) {x : ι → K} (hx : Function.Injective x)
    (hn : ∀ i, x i ≠ 0) (S : Finset ι) :
    (1-z) * ∑ i ∈ S, residue z x S i = 1 - z ^ S.card := by
  have he := lagrange z hx S 0 (fun i _ => (hn i).symm)
  have hd (i : ι) : (0 - z*x i) / (0 - x i) = z := by
    rw [zero_sub, zero_sub, neg_div_neg_eq, mul_div_cancel_right₀ _ (hn i)]
  simp only [hd, prod_const, sub_zero, mul_div_cancel_right₀ _ (hn _), ← mul_sum] at he
  exact eq_sub_of_add_eq (by rw [add_comm]; exact he)

/-- Partial fraction expansion of the source product. For an injective
alphabet of nonzero letters, a finite set S and y different from every
xᵢ with i ∈ S,

    ∏_{i ∈ S} (y − z xᵢ)/(y − xᵢ) = z^|S| + (1 − z) ∑_{i ∈ S} ρ_S(i) y/(y − xᵢ).

It follows from `lagrange` and `residue_sum`. -/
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

/-- The geometric series ∑_{k ≥ 0} x^k T^k = 1/(1 − xT) in K⟦T⟧. -/
def geometric (x : K) : PowerSeries K := rescale x (mk 1)

/-- The geometric series at x times 1 − xT equals 1. -/
theorem geometric_mul (x : K) : geometric x * (1 - C x * X) = 1 := by
  simpa only [geometric, map_mul, map_sub, map_one, rescale_X] using
    congrArg (rescale x) (mk_one_mul_one_sub_eq_one (S := K))

/-- The power series of Ω_z(xT) = (1 − z x T)/(1 − x T), defined as
z + (1 − z)/(1 − xT). It is the series of a boundary edge with letter x. -/
def omegaSeries (z x : K) : PowerSeries K := C z + C (1-z) * geometric x

/-- The coefficient of T^d in Ω_z(xT) is 1 for d = 0 and (1 − z) x^d for
d > 0. Thus an unused edge has weight 1, and an edge with flow d > 0
has weight 1 − z times x^d. -/
theorem omega_coeff (z x : K) (d : ℕ) :
    coeff d (omegaSeries z x) = (if d = 0 then 1 else 1-z) * x ^ d := by
  simp only [omegaSeries, map_add, coeff_C, coeff_C_mul, geometric, coeff_rescale,
    coeff_mk, Pi.one_apply]
  cases d <;> simp

/-- Ω_z(xT) (1 − xT) = 1 − z x T in K⟦T⟧. -/
theorem omega_mul (z x : K) :
    omegaSeries z x * (1 - C x * X) = 1 - C (z*x) * X := by
  rw [omegaSeries, add_mul, mul_assoc, geometric_mul, map_sub, map_one, map_mul]
  ring

/-- For z ≠ 0 the series Ω_z(xT) and Ω_{z⁻¹}(z x T) = (1 − xT)/(1 − z x T)
are inverse to each other. The second series is the series of a type A
edge after the substitution T ↦ xT. -/
theorem omega_inverse {z : K} (hz : z ≠ 0) (x : K) :
    omegaSeries z x * omegaSeries z⁻¹ (z*x) = 1 := by
  apply mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (geometric_mul (z*x)))
  rw [mul_assoc, omega_mul, inv_mul_cancel_left₀ hz, omega_mul, one_mul]

/-- The source product ∏_{i ∈ S} Ω_z(xᵢ T) over the letters indexed by the
finite set S. At an intermediate vertex it is the product of the series
of the boundary edges from the sources in S. -/
def source (z : K) (x : ι → K) (S : Finset ι) := ∏ i ∈ S, omegaSeries z (x i)

/-- Partial fraction expansion of the source product in K⟦T⟧. For an
injective alphabet of nonzero letters and a finite set S,

    ∏_{i ∈ S} Ω_z(xᵢ T) = z^|S| + (1 − z) ∑_{i ∈ S} ρ_S(i)/(1 − xᵢ T).

The proof maps K⟦T⟧ into its fraction field and applies
`partial_fractions` at y = T⁻¹. No domain of convergence is chosen. -/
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

/-- Coefficient form of `source_eq`. For an injective alphabet of nonzero
letters and a finite set S, the coefficient of T^d in the source
product is

    z^|S| 0^d + ∑_{i ∈ S} (1 − z) ρ_S(i) xᵢ^d,   with 0⁰ = 1.

At an intermediate vertex of throughput d, the first term is the
contribution of the zero node, which occurs only for d = 0, and the
term of i selects the letter xᵢ. `rowValue_sum` applies this formula at
the throughput of one vertex. -/
theorem source_coeff (z : K) {x : ι → K} (hx : Function.Injective x)
    (hn : ∀ i, x i ≠ 0) (S : Finset ι) (d : ℕ) :
    coeff d (source z x S) = z ^ S.card * (0:K)^d +
      ∑ i ∈ S, ((1-z) * residue z x S i) * (x i)^d := by
  rw [source_eq z hx hn S, map_add, coeff_C, coeff_C_mul, map_sum, mul_sum]
  simp only [coeff_C_mul, geometric, coeff_rescale, coeff_mk, Pi.one_apply, mul_one, mul_assoc]
  cases d <;> simp

/-- For z ≠ 0 and i ∈ S, multiplying the source product over S by
Ω_{z⁻¹}(z xᵢ T) gives the source product over S ∖ {i}. In the graph,
this is the type A edge from a vertex that selected xᵢ to a later vertex
of the same block. The letter xᵢ is removed from the alphabet of the
later vertex. -/
theorem source_erase {z : K} (hz : z ≠ 0) (x : ι → K) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    source z x S * omegaSeries z⁻¹ (z*x i) = source z x (S.erase i) := by
  rw [source, ← mul_prod_erase S _ hi, mul_right_comm, omega_inverse hz, one_mul]
  rfl

/-- For z ≠ 0 and i ∈ S, multiplying the source product over S by
Ω_{z⁻¹}(z xᵢ T) and by Ω_z(bT) gives the source product over S with xᵢ
replaced by b. In the graph, the type A and type B edges from a vertex
that selected xᵢ to a vertex of a later block give this substitution
with b = u xᵢ (`emit_series`). Within one block only `source_erase`
occurs, so a letter is selected at most once in a block. -/
theorem source_shift {z : K} (hz : z ≠ 0) (x : ι → K) {S : Finset ι} {i : ι}
    (hi : i ∈ S) (b : K) :
    source z x S * omegaSeries z⁻¹ (z*x i) * omegaSeries z b =
      source z (Function.update x i b) S := by
  rw [source_erase hz x hi, source, source, ← mul_prod_erase S _ hi, Function.update_self, mul_comm]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
end MacdonaldFlow.Kernel
