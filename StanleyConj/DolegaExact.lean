import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Exactness below the last degree

This file proves the algebra of §5 of `notes/macdonald_cumulants/schur_positivity.md`. Let a complex
of modules start in degree zero, with terms M i and differentials δ i. Suppose that a sequence of d
elements is weakly regular on the terms through degree d, and that a power of each element kills
each cohomology class below degree d. Then the complex is exact below degree d. In the application
the sequence consists of the d shift variables and the terms are flat.

The proof reduces modulo one element of the sequence at a time, as in the proof of Theorem 7.1 of
*Schur positivity of LLT and Macdonald cumulants*, Hexagon 2612.09825v1, contributed by A. Hu, p.
11, https://hexagonmath.org/pdf/2612.09825v1#page=11. The power that kills a class may depend on the
class. The note proves the same statement with depth.
-/

namespace Dolega.Exact

open RingTheory.Sequence
open scoped Pointwise

noncomputable section

variable {R : Type*} [CommRing R]
  {M : ℕ → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  (δ : ∀ i, M i →ₗ[R] M (i + 1))

/-- The submodule of coboundaries, zero in degree zero. -/
def boundaries : ∀ i, Submodule R (M i)
  | 0 => ⊥
  | i + 1 => LinearMap.range (δ i)

/-- Consecutive differentials compose to zero. -/
def IsComplex : Prop := ∀ i z, δ (i + 1) (δ i z) = 0

/-- Each cocycle becomes a coboundary after multiplication by a power of `x`. -/
def PowerTorsion (i : ℕ) (x : R) : Prop :=
  ∀ z, δ i z = 0 → ∃ n : ℕ, x ^ n • z ∈ boundaries δ i

/-- In a complex every coboundary is a cocycle, including in degree zero. -/
theorem boundaries_le_ker (hδ : IsComplex δ) (i : ℕ) :
    boundaries δ i ≤ LinearMap.ker (δ i) := by
  cases i with
  | zero => exact bot_le
  | succ i =>
    rintro _ ⟨z, rfl⟩
    exact hδ i z

/-- The differential on the termwise quotient by `x`. -/
def reduce (x : R) (i : ℕ) :
    QuotSMulTop x (M i) →ₗ[R] QuotSMulTop x (M (i + 1)) :=
  QuotSMulTop.map x (δ i)

/-- Reduction modulo one scalar preserves the complex identity. -/
theorem reduce_isComplex (hδ : IsComplex δ) (x : R) :
    IsComplex (M := fun i => QuotSMulTop x (M i)) (reduce δ x) := by
  intro i z
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  simp only [reduce, QuotSMulTop.map_apply_mk, hδ i z, Submodule.Quotient.mk_zero]

/-- A coboundary modulo `x` lifts to a coboundary up to an `x`-multiple. -/
theorem mk_mem_boundaries_reduce_iff (x : R) (i : ℕ) (z : M i) :
    Submodule.Quotient.mk z ∈ boundaries (M := fun j => QuotSMulTop x (M j)) (reduce δ x) i ↔
      ∃ u, z - x • u ∈ boundaries δ i := by
  cases i with
  | zero =>
    simp only [boundaries, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and, sub_eq_zero]
    simp only [eq_comm]
  | succ i =>
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      simp only [reduce, QuotSMulTop.map_apply_mk] at hv
      obtain ⟨u, _, hu⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
        ((Submodule.Quotient.eq _).mp hv.symm)
      exact ⟨u, v, by rw [hu, sub_sub_cancel]⟩
    · rintro ⟨u, v, hv⟩
      refine ⟨Submodule.Quotient.mk v, Eq.symm ?_⟩
      simp only [reduce, QuotSMulTop.map_apply_mk]
      apply (Submodule.Quotient.eq _).mpr
      rw [hv, sub_sub_cancel]
      exact Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.mem_top)

/-- If `x` acts injectively two degrees later, power torsion for `y` in
two successive degrees gives power torsion in the first degree modulo `x`.
For a lifted cocycle `z` with `δ z = x • w`, first kill the class of `w`
and then the class of the corrected lift. -/
theorem powerTorsion_reduce (hδ : IsComplex δ) {x y : R} {i : ℕ}
    (hx : IsSMulRegular (M (i + 2)) x)
    (hi : PowerTorsion δ i y) (hs : PowerTorsion δ (i + 1) y) :
    PowerTorsion (M := fun j => QuotSMulTop x (M j)) (reduce δ x) i y := by
  intro z hz
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  simp only [reduce, QuotSMulTop.map_apply_mk, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_smul_pointwise_iff_exists] at hz
  obtain ⟨w, _, hw⟩ := hz
  have hw' : δ (i + 1) w = 0 := by
    apply hx
    change x • δ (i + 1) w = x • (0 : M (i + 2))
    rw [← map_smul, hw, hδ, smul_zero]
  obtain ⟨m, u, hu⟩ := hs w hw'
  have hc : δ i (y ^ m • z - x • u) = 0 := by
    rw [map_sub, map_smul, map_smul, hu, ← hw, smul_comm, sub_self]
  obtain ⟨n, hn⟩ := hi _ hc
  refine ⟨n + m, ?_⟩
  rw [← Submodule.Quotient.mk_smul, mk_mem_boundaries_reduce_iff]
  refine ⟨y ^ n • u, ?_⟩
  rwa [pow_add, mul_smul, smul_comm x, ← smul_sub]

/-- Exactness in degree `i` modulo `x` lets us cancel `x` on classes in
degree `i+1`. A primitive of `x • z` differs from an `x`-multiple by
a coboundary, so division gives a primitive of `z`. -/
theorem cancel_smul_boundary (hδ : IsComplex δ) {x : R} {i : ℕ}
    (hx : IsSMulRegular (M (i + 1)) x)
    (he : LinearMap.ker (reduce δ x i) =
      boundaries (M := fun j => QuotSMulTop x (M j)) (reduce δ x) i)
    (z : M (i + 1)) (hz : x • z ∈ boundaries δ (i + 1)) :
    z ∈ boundaries δ (i + 1) := by
  obtain ⟨v, hv⟩ := hz
  have hv' : Submodule.Quotient.mk v ∈ LinearMap.ker (reduce δ x i) := by
    rw [LinearMap.mem_ker, reduce, QuotSMulTop.map_apply_mk, hv, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  rw [he, mk_mem_boundaries_reduce_iff] at hv'
  obtain ⟨u, hu⟩ := hv'
  have h := LinearMap.mem_ker.mp (boundaries_le_ker δ hδ i hu)
  rw [map_sub, hv, map_smul, sub_eq_zero] at h
  exact ⟨u, hx h.symm⟩

/-- If a list of length `d` is weakly regular on the terms through degree `d`
and each element acts locally nilpotently on cohomology below `d`, then the
complex is exact below `d`. No conditions on cohomology at or above `d` enter. -/
theorem exact_of_isWeaklyRegular (hδ : IsComplex δ) (xs : List R)
    (hreg : ∀ i ≤ xs.length, IsWeaklyRegular (M i) xs)
    (ht : ∀ i < xs.length, ∀ x ∈ xs, PowerTorsion δ i x) :
    ∀ i < xs.length, LinearMap.ker (δ i) = boundaries δ i := by
  induction xs generalizing M with
  | nil => simp
  | cons x xs ih =>
    have hr (i) (hi : i ≤ xs.length + 1) :=
      (isWeaklyRegular_cons_iff (M i) x xs).mp (hreg i hi)
    have he := ih (M := fun i => QuotSMulTop x (M i)) (reduce δ x) (reduce_isComplex δ hδ x)
      (fun i hi => (hr i (by omega)).2) (by
        intro i hi y hy
        exact powerTorsion_reduce δ hδ (hr (i+2) (by omega)).1
          (ht i (by simpa using hi.le) y (List.mem_cons_of_mem _ hy))
          (ht (i+1) (by simpa using hi) y (List.mem_cons_of_mem _ hy)))
    intro i hi
    simp only [List.length_cons] at hi
    have cancel : ∀ z : M i, x • z ∈ boundaries δ i → z ∈ boundaries δ i := by
      cases i with
      | zero =>
        intro z hz
        exact (hr 0 (Nat.zero_le _)).1 (show x • z = x • (0 : M 0) by
          rw [smul_zero]; exact hz)
      | succ j => exact cancel_smul_boundary δ hδ (hr _ hi.le).1 (he j (by omega))
    refine le_antisymm ?_ (boundaries_le_ker δ hδ i)
    intro z hz
    obtain ⟨n, hn⟩ := ht i hi x List.mem_cons_self z hz
    induction n with
    | zero => simpa using hn
    | succ n ih' =>
      rw [pow_succ', mul_smul] at hn
      exact ih' (cancel _ hn)

/-- A weakly regular sequence on the ring suffices when the terms through
degree `xs.length` are flat. In particular one may use arbitrary free modules. -/
theorem exact_of_flat (hδ : IsComplex δ) (xs : List R) (hr : IsWeaklyRegular R xs)
    (hf : ∀ i ≤ xs.length, Module.Flat R (M i))
    (ht : ∀ i < xs.length, ∀ x ∈ xs, PowerTorsion δ i x) :
    ∀ i < xs.length, LinearMap.ker (δ i) = boundaries δ i := by
  refine exact_of_isWeaklyRegular δ hδ xs (fun i hi => ?_) ht
  let := hf i hi
  exact ((TensorProduct.lid R (M i)).isWeaklyRegular_congr xs).mp
    (hr.isWeaklyRegular_rTensor (M₂ := M i))

section Polynomial

open MvPolynomial

variable {K σ : Type*} [CommRing K]

/-- Multiplication by a new variable is injective modulo the ideal of any
set of other variables. In each monomial the old exponents are unchanged. -/
theorem regular_X_mod_variables (s : Set σ) (j : σ) (hj : j ∉ s) :
    IsSMulRegular (MvPolynomial σ K ⧸ Ideal.span (X (R := K) '' s)) (X j : MvPolynomial σ K) := by
  classical
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro p hp
  rw [smul_eq_mul, mem_ideal_span_X_image] at hp
  rw [mem_ideal_span_X_image]
  intro m hm
  obtain ⟨i, hi, hm'⟩ := hp (Finsupp.single j 1 + m) (by
    rwa [mem_support_iff, coeff_X_mul, ← mem_support_iff])
  have hji : j ≠ i := fun e => hj (e.symm ▸ hi)
  exact ⟨i, hi, by simpa [Finsupp.single_eq_of_ne hji.symm] using hm'⟩

/-- Distinct polynomial variables form a weakly regular sequence over any
commutative coefficient ring. -/
theorem isWeaklyRegular_variables (l : List σ) (hl : l.Nodup) :
    IsWeaklyRegular (MvPolynomial σ K) (l.map (X (R := K))) := by
  constructor
  intro i hi
  have hi' : i < l.length := by simpa using hi
  have h : l[i] ∉ l.take i := by
    intro h
    obtain ⟨j, hj, he⟩ := List.mem_take_iff_getElem.mp h
    have := hl.getElem_inj.mp he
    omega
  have e : Ideal.ofList ((l.take i).map (X (R := K))) =
      Ideal.span (X '' {j | j ∈ l.take i}) :=
    congrArg Ideal.span (Set.ext fun _ => List.mem_map)
  rw [List.getElem_map, ← List.map_take, Ideal.smul_eq_mul, Ideal.mul_top, e]
  exact regular_X_mod_variables _ _ h

variable {C : ℕ → Type*} [∀ i, AddCommGroup (C i)]
  [∀ i, Module (MvPolynomial σ K) (C i)]
  (d : ∀ i, C i →ₗ[MvPolynomial σ K] C (i + 1))

/-- The exactness of §5, in the form of the proof of Theorem 7.1, p. 11, of Hexagon 2612.09825v1.
Let the terms through degree d be flat over the polynomial ring in d variables, and let some power
of each variable kill each cohomology class below degree d. Then the complex is exact below degree
d. -/
theorem exact_of_variable_powers [Fintype σ] (hd : IsComplex d)
    (hf : ∀ i ≤ Fintype.card σ, Module.Flat (MvPolynomial σ K) (C i))
    (ht : ∀ i < Fintype.card σ, ∀ j, PowerTorsion d i (X j)) :
    ∀ i < Fintype.card σ, LinearMap.ker (d i) = boundaries d i := by
  let l := (Finset.univ : Finset σ).toList
  have hl : (l.map (X (R := K))).length = Fintype.card σ := by simp [l]
  rw [← hl] at hf ht ⊢
  refine exact_of_flat d hd _ (isWeaklyRegular_variables l (Finset.nodup_toList _)) hf ?_
  intro i hi x hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  exact ht i hi j

end Polynomial
end
end Dolega.Exact
