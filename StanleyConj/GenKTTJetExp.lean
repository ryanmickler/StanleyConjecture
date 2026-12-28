import StanleyConj.SmoothHornDerivation
import Mathlib.Data.Nat.Choose.Sum

/-!
# The exponential of a polynomial vector field on finite jets

Let D be differentiation along a polynomial vector field `H`, let `z` be a point and let `m` be an
order. Assume that for each polynomial `f` the iterates D^n f lie in the `m`-th power of the ideal
of `z` for all large n. The cutoff can depend on `f`. The sum of the terms s^n/n! · D^n f is then
finite in the jet algebra of order `m` at `z`. We prove that it defines an algebra homomorphism from
the polynomial ring to this jet algebra, first with s as a polynomial variable (`jetExpPoly`) and
then for each complex number s (`jetExp`). Multiplicativity is the iterated Leibniz rule, compared
coefficient by coefficient.

The homomorphism has the role of pullback of functions along the time-s flow of `H` near `z`, taken
modulo the `m`-th power of the ideal of `z`. No analytic flow is constructed. The field need not
preserve the ideal of `z`.

The Lean proof of Geometric KTT applies this along the collision path ("Transport of the scheme
cone" in `notes/geometric_ktt/geometric_ktt.md`). The written argument in Section 2 of
`notes/geometric_ktt/horn_separation.md` and Section 3 of `notes/geometric_ktt/gktt_weights.md` uses
a local analytic flow instead.
-/

noncomputable section
namespace UnionCorr.KTT

open StanleySmooth.Horn MvPolynomial
open Finset

variable {σ : Type} [Fintype σ] (z : σ → ℂ) (m : ℕ) (H : σ → MvPolynomial σ ℂ)

/-- Every iterate of differentiation along a polynomial field is additive. -/
theorem along_iterate_add (f g : MvPolynomial σ ℂ) (n : ℕ) :
    (Flow.along H)^[n] (f + g) = (Flow.along H)^[n] f + (Flow.along H)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, Flow.along_add]

/-- Iterated Leibniz rule for a polynomial vector field. The two derivative
orders on each term sum to the order of the derivative on the product. -/
theorem along_iterate_mul (f g : MvPolynomial σ ℂ) (n : ℕ) :
    (Flow.along H)^[n] (f * g) =
      ∑ ij ∈ HasAntidiagonal.antidiagonal n,
        n.choose ij.1 • ((Flow.along H)^[ij.1] f * (Flow.along H)^[ij.2] g) := by
  let D := AddMonoidHom.mk' (Flow.along H) (Flow.along_add H)
  have hd (p) : D p = Flow.along H p := rfl
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← hd, map_sum,
      sum_antidiagonal_choose_succ_nsmul
        (fun i j => (Flow.along H)^[i] f * (Flow.along H)^[j] g) n,
      add_comm, ← sum_add_distrib]
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    have he : i + j = n := HasAntidiagonal.mem_antidiagonal.mp hij
    rw [map_nsmul]
    simp only [hd, Flow.along_mul, smul_add, Function.iterate_succ_apply',
      Nat.choose_symm_of_eq_add he.symm]

/-- The binomial multiplicity cancels the factorial normalization over ℂ.
This calculation takes place before passing to any jet algebra. -/
private theorem factorial_choose {i j n : ℕ} (he : i + j = n) :
    (n.factorial : ℂ)⁻¹ * (n.choose i : ℂ) =
      (i.factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹ := by
  rw [Nat.cast_choose ℂ (show i ≤ n by omega), show n - i = j by omega,
    ← mul_div_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    one_div, mul_inv]

local notation "J" => (MvPolynomial σ ℂ ⧸ WGA.ptIdeal z ^ m)

variable (h : ∀ f : MvPolynomial σ ℂ, ∃ N : ℕ, ∀ n ≥ N,
  (Flow.along H)^[n] f ∈ WGA.ptIdeal z ^ m)

/-- Taylor polynomial with an arbitrary exclusive cutoff. -/
private def taylor (f : MvPolynomial σ ℂ) (N : ℕ) : Polynomial J :=
  ∑ i ∈ range N, Polynomial.monomial i
    ((i.factorial : ℂ)⁻¹ • Ideal.Quotient.mk (WGA.ptIdeal z ^ m) ((Flow.along H)^[i] f))

/-- Beyond a valid cutoff the omitted coefficients are zero in the quotient.
The formula therefore holds at every order. -/
private theorem taylor_coeff (f : MvPolynomial σ ℂ) {N : ℕ}
    (hN : ∀ i ≥ N, (Flow.along H)^[i] f ∈ WGA.ptIdeal z ^ m) (n : ℕ) :
    (taylor z m H f N).coeff n =
      (n.factorial : ℂ)⁻¹ • Ideal.Quotient.mk (WGA.ptIdeal z ^ m) ((Flow.along H)^[n] f) := by
  simp only [taylor, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [sum_eq_single n]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hn
    rw [mem_range] at hn
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr (hN n (le_of_not_gt hn))]

/-- Constants have only a zeroth Taylor coefficient, for every valid cutoff. -/
private theorem taylor_constant (c : ℂ) {N : ℕ}
    (hN : ∀ i ≥ N, (Flow.along H)^[i] (C c) ∈ WGA.ptIdeal z ^ m) :
    taylor z m H (C c) N = algebraMap ℂ (Polynomial J) c := by
  apply Polynomial.ext
  intro n
  rw [taylor_coeff z m H _ hN, Polynomial.algebraMap_apply, Polynomial.coeff_C]
  cases n with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Function.iterate_zero_apply,
      ite_true]
    exact (Ideal.Quotient.mkₐ ℂ (WGA.ptIdeal z ^ m)).commutes c
  | succ n =>
    have hz : Flow.along H 0 = 0 := by simpa using Flow.along_C H 0
    rw [Function.iterate_succ_apply, Flow.along_C, Function.iterate_fixed hz, map_zero, smul_zero]
    simp

/-- The exponential with time as a polynomial variable. It is the algebra homomorphism that sends
`f` to the polynomial in time whose `n`-th coefficient is the class of the `n`-th iterated
derivative of `f` along `H`, divided by `n!`, in the jet algebra of order `m` at `z`. The hypothesis
`h` gives a cutoff for each `f`, so that the polynomial is finite. -/
def jetExpPoly : MvPolynomial σ ℂ →ₐ[ℂ] Polynomial J where
  toFun f := taylor z m H f (h f).choose
  map_zero' := by
    have hc : ∀ i ≥ (h 0).choose, (Flow.along H)^[i] (C 0) ∈ WGA.ptIdeal z ^ m := by
      rw [map_zero]
      exact (h 0).choose_spec
    simpa only [map_zero] using taylor_constant z m H 0 hc
  map_one' := by
    have hc : ∀ i ≥ (h 1).choose, (Flow.along H)^[i] (C 1) ∈ WGA.ptIdeal z ^ m := by
      rw [map_one]
      exact (h 1).choose_spec
    simpa only [map_one] using taylor_constant z m H 1 hc
  commutes' c := taylor_constant z m H c (h (C c)).choose_spec
  map_add' f g := by
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_add, taylor_coeff z m H _ (h (f + g)).choose_spec,
      taylor_coeff z m H _ (h f).choose_spec, taylor_coeff z m H _ (h g).choose_spec,
      along_iterate_add, map_add, smul_add]
  map_mul' f g := by
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_mul, taylor_coeff z m H _ (h (f * g)).choose_spec,
      along_iterate_mul, map_sum, Finset.smul_sum]
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    have he : i + j = n := HasAntidiagonal.mem_antidiagonal.mp hij
    rw [taylor_coeff z m H _ (h f).choose_spec, taylor_coeff z m H _ (h g).choose_spec,
      map_nsmul, map_mul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      factorial_choose he, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- For every `n`, the `n`-th coefficient of `jetExpPoly` at `f` is the class of the `n`-th iterated
derivative of `f` divided by `n!`. This also holds beyond the cutoff used in the definition, where
the class is zero. -/
theorem jetExpPoly_coeff (f : MvPolynomial σ ℂ) (n : ℕ) :
    (jetExpPoly z m H h f).coeff n =
      (n.factorial : ℂ)⁻¹ • Ideal.Quotient.mk (WGA.ptIdeal z ^ m) ((Flow.along H)^[n] f) :=
  taylor_coeff z m H f (h f).choose_spec n

/-- The time-`s` exponential, obtained by evaluating `jetExpPoly` at time `s`. It is an algebra
homomorphism from the whole polynomial ring to the jet algebra of order `m` at `z`. When it descends
to the jet algebra at another point is a separate question, treated in `GenKTTJetDescend`. -/
def jetExp (s : ℂ) : MvPolynomial σ ℂ →ₐ[ℂ] J :=
  ((Polynomial.aeval (R := J) (algebraMap ℂ J s)).restrictScalars ℂ).comp (jetExpPoly z m H h)

/-- If all iterated derivatives of `f` of order at least `N` vanish in the jet algebra, then the
time-`s` exponential of `f` is the sum of its Taylor terms of order less than `N`. -/
theorem jetExp_eq_sum (s : ℂ) (f : MvPolynomial σ ℂ) {N : ℕ}
    (hN : ∀ i ≥ N, (Flow.along H)^[i] f ∈ WGA.ptIdeal z ^ m) :
    jetExp z m H h s f = ∑ i ∈ range N, (s ^ i / (i.factorial : ℂ)) •
      Ideal.Quotient.mk (WGA.ptIdeal z ^ m) ((Flow.along H)^[i] f) := by
  have he : jetExpPoly z m H h f = taylor z m H f N := by
    apply Polynomial.ext
    intro n
    rw [jetExpPoly_coeff, taylor_coeff z m H f hN]
  rw [jetExp, AlgHom.comp_apply, AlgHom.restrictScalars_apply, he, taylor, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Polynomial.aeval_monomial, Algebra.algebraMap_self_apply, ← map_pow, mul_comm,
    ← Algebra.smul_def, smul_smul, div_eq_mul_inv]

/-- For every `f` there is a cutoff `N`, independent of the time `s`, such that for every `n ≥ N`
the exponential of `f` is the sum of its Taylor terms of order less than `n`. -/
theorem jetExp_eq_sum_eventually (f : MvPolynomial σ ℂ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℂ,
      jetExp z m H h s f = ∑ i ∈ range n, (s ^ i / (i.factorial : ℂ)) •
        Ideal.Quotient.mk (WGA.ptIdeal z ^ m) ((Flow.along H)^[i] f) := by
  obtain ⟨N, hN⟩ := h f
  exact ⟨N, fun _ hn s => jetExp_eq_sum z m H h s f fun i hi => hN i (hn.trans hi)⟩

/-- The time-zero exponential is the quotient map to the jet algebra. -/
@[simp] theorem jetExp_zero (f : MvPolynomial σ ℂ) :
    jetExp z m H h 0 f = Ideal.Quotient.mk (WGA.ptIdeal z ^ m) f := by
  obtain ⟨N, hN⟩ := jetExp_eq_sum_eventually z m H h f
  rw [hN (N + 1) (Nat.le_succ N) 0, Finset.sum_range_succ']
  simp

end UnionCorr.KTT
