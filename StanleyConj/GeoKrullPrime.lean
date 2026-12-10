import StanleyConj.GeoKrullProofs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Proof of `isPrime_extSum`

`isPrime_extSum`: for primes `P₊` of `ℂ[𝕍⁺]` and `P₋` of `ℂ[𝕍⁻]`, `extSum P₊ P₋` is prime.

The general result is `KrullAux.isDomain_quotient_tensor`: over an algebraically closed field `k`,
`k[x_1, …, x_n]/P ⊗_k B` is a domain for a prime `P` and a `k`-algebra `B` that is a domain. The
proof is the textbook one. Expand an element of the tensor product in a `k`-basis `(b_j)` of `B`,
`z = Σ_j z_j ⊗ b_j`. Evaluating at a point `x` of the zero set of `P` sends `z` to
`Σ_j z_j(x) b_j ∈ B`. If `z w = 0`, then for each point `x` all `z_i(x)` or all `w_j(x)` vanish,
since `B` is a domain. So every `z_i w_j` vanishes on the zero set of `P` and lies in `P` by the
Nullstellensatz (Mathlib's `MvPolynomial.IsPrime.vanishingIdeal_zeroLocus`). Hence `z = 0` or
`w = 0`.

**Sources.** Stacks Project (version of 14 July 2026), Chapter 10 (Commutative Algebra): the
domain statement follows, for `k` algebraically closed, from Lemma 10.47.2 (tag 00I7, `R ⊗_k S`
has a unique minimal prime for `k` separably closed) and Lemma 10.45.6 (tag 00I4, `R ⊗_k S` is
reduced for reduced `R`, `S` over a perfect field). The proof here is direct, from the
Nullstellensatz (Stacks Theorem 10.34.1, tag 00FV).

This file is separate from `GeoKrullProofs.lean` because it needs the instance `IsAlgClosed ℂ`
(`Complex.isAlgClosed`, `Mathlib.Analysis.Complex.Polynomial.Basic`), as `GeoZeroLocus.lean` does.

The section variables include `[DecidableEq σ]`, unused here, so the linter for unused section
variables is switched off.
-/

set_option linter.unusedSectionVars false

open MvPolynomial TensorProduct

namespace Geo

namespace KrullAux

variable {k ι B : Type*} [Field k] [CommRing B] [Algebra k B]

/-- Evaluation `k[x_1, …, x_n]/P → k` at a point `x` of the zero set of `P`. -/
noncomputable def evalQuot (P : Ideal (MvPolynomial ι k)) (x : ι → k)
    (hx : x ∈ zeroLocus k P) : (MvPolynomial ι k ⧸ P) →ₐ[k] k :=
  Ideal.Quotient.liftₐ P (aeval x) fun p hp => hx p hp

theorem evalQuot_mk (P : Ideal (MvPolynomial ι k)) (x : ι → k) (hx : x ∈ zeroLocus k P)
    (f : MvPolynomial ι k) : evalQuot P x hx (Ideal.Quotient.mk P f) = aeval x f :=
  rfl

/-- Evaluation at `x` in the first factor, `k[x]/P ⊗_k B → B`, `a ⊗ m ↦ a(x) m`. -/
noncomputable def evalTensor (P : Ideal (MvPolynomial ι k)) (x : ι → k)
    (hx : x ∈ zeroLocus k P) : (MvPolynomial ι k ⧸ P) ⊗[k] B →ₐ[k] B :=
  Algebra.TensorProduct.lift ((Algebra.ofId k B).comp (evalQuot P x hx)) (AlgHom.id k B)
    fun _ _ => Commute.all _ _

theorem evalTensor_tmul (P : Ideal (MvPolynomial ι k)) (x : ι → k) (hx : x ∈ zeroLocus k P)
    (a : MvPolynomial ι k ⧸ P) (m : B) :
    evalTensor P x hx (a ⊗ₜ m) = evalQuot P x hx a • m := by
  simp [evalTensor, Algebra.smul_def]

/-- For a `k`-basis `b` of `B`, the coordinates of `evalTensor P x hx z` in `b` are the values at
`x` of the coordinates of `z` in the induced basis of `k[x]/P ⊗_k B` over `k[x]/P`
(Mathlib's `Algebra.TensorProduct.basis`, `Algebra.TensorProduct.basis_repr_tmul`). -/
theorem repr_evalTensor {κ : Type*} (b : Module.Basis κ k B) (P : Ideal (MvPolynomial ι k))
    (x : ι → k) (hx : x ∈ zeroLocus k P) (z : (MvPolynomial ι k ⧸ P) ⊗[k] B) :
    b.repr (evalTensor P x hx z) = Finsupp.mapRange (evalQuot P x hx) (map_zero _)
      ((Algebra.TensorProduct.basis (MvPolynomial ι k ⧸ P) b).repr z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw =>
    rw [map_add, map_add, hz, hw, map_add, Finsupp.mapRange_add (map_add _)]
  | tmul a m =>
    rw [evalTensor_tmul, map_smul, Algebra.TensorProduct.basis_repr_tmul]
    ext i
    simp

/-- Nullstellensatz for a prime `P` of `k[x_1, …, x_n]`, `k` algebraically closed: an element of
`k[x]/P` vanishing at every point of the zero set of `P` is `0` (Mathlib's
`MvPolynomial.IsPrime.vanishingIdeal_zeroLocus`). -/
theorem eq_zero_of_evalQuot [IsAlgClosed k] [Finite ι] (P : Ideal (MvPolynomial ι k))
    [P.IsPrime] (a : MvPolynomial ι k ⧸ P)
    (h : ∀ x (hx : x ∈ zeroLocus k P), evalQuot P x hx a = 0) : a = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have : f ∈ vanishingIdeal k (zeroLocus k P) := (mem_vanishingIdeal_iff).2 fun x hx => h x hx
  rwa [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at this

/-- Over an algebraically closed field `k`, `k[x_1, …, x_n]/P ⊗_k B` is a domain for a prime `P`
and a `k`-algebra `B` that is a domain. This follows from Stacks Project, Lemmas 10.47.2 and
10.45.6 (tags 00I7, 00I4). If `z w = 0`, every product of a coordinate of `z` and a
coordinate of `w` in the basis `Algebra.TensorProduct.basis` vanishes at every point of the zero
set of `P` (`repr_evalTensor`, `B` a domain), hence is `0` (`eq_zero_of_evalQuot`). -/
theorem isDomain_quotient_tensor [IsAlgClosed k] [Finite ι] [IsDomain B]
    (P : Ideal (MvPolynomial ι k)) [P.IsPrime] : IsDomain ((MvPolynomial ι k ⧸ P) ⊗[k] B) := by
  let b := Module.Free.chooseBasis k B
  let β := Algebra.TensorProduct.basis (MvPolynomial ι k ⧸ P) b
  have hnz : NoZeroDivisors ((MvPolynomial ι k ⧸ P) ⊗[k] B) := by
    refine ⟨fun {z w} hzw => ?_⟩
    have key : ∀ i j, β.repr z i * β.repr w j = 0 := by
      intro i j
      refine eq_zero_of_evalQuot P _ fun x hx => ?_
      have h0 : evalTensor P x hx z * evalTensor P x hx w = 0 := by
        rw [← map_mul, hzw, map_zero]
      rw [map_mul]
      rcases mul_eq_zero.mp h0 with h | h
      · have := congrArg (fun v => b.repr v i) h
        simp only [repr_evalTensor, map_zero, Finsupp.zero_apply, Finsupp.mapRange_apply] at this
        rw [this, zero_mul]
      · have := congrArg (fun v => b.repr v j) h
        simp only [repr_evalTensor, map_zero, Finsupp.zero_apply, Finsupp.mapRange_apply] at this
        rw [this, mul_zero]
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ : ∃ i, β.repr z i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne.1 (β.repr.injective (by ext i; simp [hcon i]))
    obtain ⟨j, hj⟩ : ∃ j, β.repr w j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne.2 (β.repr.injective (by ext j; simp [hcon j]))
    exact mul_ne_zero hi hj (key i j)
  have : Nontrivial (MvPolynomial ι k ⧸ P) :=
    Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top inferInstance)
  have : Nonempty (Module.Free.ChooseBasisIndex k B) := b.index_nonempty
  obtain ⟨i⟩ := this
  have : Nontrivial ((MvPolynomial ι k ⧸ P) ⊗[k] B) := ⟨⟨β i, 0, β.ne_zero i⟩⟩
  exact NoZeroDivisors.to_isDomain ((MvPolynomial ι k ⧸ P) ⊗[k] B)

end KrullAux

variable {σ G : Type*} [Fintype σ] [DecidableEq σ]

/-- **For primes `P₊` of `ℂ[𝕍⁺]` and `P₋` of `ℂ[𝕍⁻]`, `extSum P₊ P₋` is prime.**
`ℂ[σ]/extSum P₊ P₋ ≅ ℂ[𝕍⁺]/P₊ ⊗_ℂ ℂ[𝕍⁻]/P₋` (`extSumEquiv`,
`GeoKrullProofs.lean`), which is a domain by `KrullAux.isDomain_quotient_tensor` with `k = ℂ`
(`Complex.isAlgClosed`). An ideal is prime when its quotient is a domain
(Mathlib's `Ideal.Quotient.isDomain_iff_prime`). -/
theorem isPrime_extSum (pos : σ → Bool) (Pp : Ideal (MvPolynomial (PlusC pos) ℂ))
    (Pm : Ideal (MvPolynomial (MinusC pos) ℂ)) (hp : Pp.IsPrime) (hm : Pm.IsPrime) :
    (extSum pos Pp Pm).IsPrime := by
  have := KrullAux.isDomain_quotient_tensor (k := ℂ) (B := MvPolynomial (MinusC pos) ℂ ⧸ Pm) Pp
  exact (Ideal.Quotient.isDomain_iff_prime _).mp
    (MulEquiv.isDomain _ (extSumEquiv pos Pp Pm).toMulEquiv)

end Geo
