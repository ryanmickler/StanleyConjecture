import StanleyConj.DolegaMobius
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Complex.Basic

/-!
# The Euler characteristic of the relative partition complex

This file computes the Euler characteristic of the complex (5) of
`notes/macdonald_cumulants/schur_positivity.md`, §6, in one bidegree and for one Schur label. It
uses only the dimensions of the terms and exactness below the last degree. The result is that the
dimension of the last cokernel, up to a sign, is the sum of the endpoint dimensions weighted by the
signed factorials of `StanleyConj.DolegaMobius`. Compare (7.3), p. 11, of *Schur positivity of LLT
and Macdonald cumulants*, Hexagon 2612.09825v1, contributed by A. Hu,
https://hexagonmath.org/pdf/2612.09825v1#page=11.
-/

namespace Dolega
noncomputable section
open Classical Finset Module

section Euler
variable {K : Type*} [Field K] {C : ℕ → Type*}
  [∀ i, AddCommGroup (C i)] [∀ i, Module K (C i)]
  (δ : ∀ i, C i →ₗ[K] C (i + 1))

/-- Incoming boundaries, with zero incoming map at the initial vertex. -/
def boundaries : ∀ i, Submodule K (C i)
  | 0 => ⊥
  | i + 1 => LinearMap.range (δ i)

/-- Exactness in degrees strictly below d, including injectivity of the
first differential when d is positive. -/
def ExactBelow (d : ℕ) : Prop :=
  ∀ i, i < d → LinearMap.ker (δ i) = boundaries δ i

/-- The usual injectivity and consecutive exactness conditions suffice
for exactness below d. Neither condition is required when d is zero. -/
theorem exactBelow_of_exact {d : ℕ}
    (h₀ : 0 < d → Function.Injective (δ 0))
    (h : ∀ i, i + 1 < d → Function.Exact (δ i) (δ (i + 1))) :
    ExactBelow δ d := by
  rintro (_ | i) hi
  · exact LinearMap.ker_eq_bot.mpr (h₀ hi)
  · exact (h i hi).linearMap_ker_eq

variable [∀ i, FiniteDimensional K (C i)]

/-- The alternating sum up to d is the signed dimension of the last
cokernel. The last differential itself is never used. -/
theorem euler_eq_top {d : ℕ} (h : ExactBelow δ d) :
    ∑ i ∈ range (d + 1), (-1 : ℤ) ^ i * finrank K (C i) =
      (-1 : ℤ) ^ d * finrank K (C d ⧸ boundaries δ d) := by
  induction d with
  | zero =>
    have ht := (boundaries δ 0).finrank_quotient_add_finrank
    rw [show finrank K (boundaries δ 0) = 0 from finrank_bot K (C 0), add_zero] at ht
    simp [ht]
  | succ d ih =>
    have he := (δ d).finrank_range_add_finrank_ker
    rw [h d (Nat.lt_succ_self d)] at he
    have hr : finrank K (C d ⧸ boundaries δ d) = finrank K (boundaries δ (d + 1)) :=
      Nat.add_right_cancel ((boundaries δ d).finrank_quotient_add_finrank.trans he.symm)
    rw [sum_range_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), hr,
      ← (boundaries δ (d + 1)).finrank_quotient_add_finrank, Nat.cast_add, pow_succ]
    ring

end Euler

variable {ι : Type} [Fintype ι]

/-- The multiplicity space in (5) with endpoint spaces V. The number of
chains is finite, so the product here is the finite direct sum. -/
abbrev ChainTerm (V : Setoid ι → Type*) (k : ℕ) := ∀ π, Chain π k → V π

/-- Dimension of the contribution of all endpoints in degree k. -/
theorem finrank_chainTerm (K : Type*) [Field K] (V : Setoid ι → Type*)
    [∀ π, AddCommGroup (V π)] [∀ π, Module K (V π)] [∀ π, FiniteDimensional K (V π)]
    (k : ℕ) :
    finrank K (ChainTerm V k) = ∑ π, Fintype.card (Chain π k) * finrank K (V π) := by
  unfold ChainTerm
  rw [finrank_pi_fintype]
  refine sum_congr rfl fun π _ => ?_
  rw [finrank_pi_fintype]
  simp

variable [Nonempty ι]

/-- The Euler sum of (5) with any prescribed endpoint dimensions reduces
to a single sum over set partitions with Dołęga's coefficients. -/
theorem weighted_chain_sum (m : Setoid ι → ℕ) :
    ∑ k ∈ range (Fintype.card ι),
        (-1 : ℤ) ^ k * ↑(∑ π, Fintype.card (Chain π k) * m π) =
      ∑ π, weight (blocks π) * (m π : ℤ) := by
  simp only [Nat.cast_sum, Nat.cast_mul, mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro π _
  rw [← sum_mul, alternating_chain_count]
  rfl

/-- The multiplicity of one irreducible in a single bidegree of the last
cokernel, up to the Euler sign, equals the weighted sum of its endpoint
multiplicities. An arbitrary model C of the relative chains suffices if
its dimensions agree with (5) and it is exact below the last degree. -/
theorem weighted_sum_eq_top {K : Type*} [Field K] {C : ℕ → Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Module K (C i)] [∀ i, FiniteDimensional K (C i)]
    (δ : ∀ i, C i →ₗ[K] C (i + 1)) (m : Setoid ι → ℕ)
    (hdim : ∀ k, k < Fintype.card ι →
      finrank K (C k) = ∑ π, Fintype.card (Chain π k) * m π)
    (he : ExactBelow δ (Fintype.card ι - 1)) :
    ∑ π, weight (blocks π) * (m π : ℤ) =
      (-1 : ℤ) ^ (Fintype.card ι - 1) *
        finrank K (C (Fintype.card ι - 1) ⧸ boundaries δ (Fintype.card ι - 1)) := by
  rw [← weighted_chain_sum, ← euler_eq_top δ he, Nat.sub_add_cancel Fintype.card_pos]
  exact sum_congr rfl fun k hk => by rw [hdim k (mem_range.mp hk)]

end
end Dolega
