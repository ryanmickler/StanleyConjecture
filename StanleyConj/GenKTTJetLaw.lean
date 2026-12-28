import StanleyConj.GenKTTJetExp
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Addition of times for the exponential on finite jets

Let `z` and `p` be two points where the exponential of the field `H` (`GenKTTJetExp`) is defined to
order `m`. Suppose that the time-`s` exponential at `z` factors through the jet algebra at `p` by a
homomorphism `L`. We prove that `L` takes the time-`t` exponential at `p` to the time-`(s + t)`
exponential at `z`. For the proof we apply `L` to the coefficients of the exponential at `p` as a
polynomial in time. The result is the corresponding polynomial at `z`, translated by `s`.

`GenKTTJetEquiv` uses this law to show that the exponentials for opposite times are inverse to each
other.
-/

noncomputable section
namespace UnionCorr.KTT

open StanleySmooth.Horn

variable {σ : Type} [Fintype σ] (z p : σ → ℂ) (m : ℕ) (H : σ → MvPolynomial σ ℂ)
  (hz : ∀ f : MvPolynomial σ ℂ, ∃ N : ℕ, ∀ n ≥ N, (Flow.along H)^[n] f ∈ WGA.ptIdeal z ^ m)
  (hp : ∀ f : MvPolynomial σ ℂ, ∃ N : ℕ, ∀ n ≥ N, (Flow.along H)^[n] f ∈ WGA.ptIdeal p ^ m)

local notation "Jz" => (MvPolynomial σ ℂ ⧸ WGA.ptIdeal z ^ m)
local notation "Jp" => (MvPolynomial σ ℂ ⧸ WGA.ptIdeal p ^ m)

/-- The `k`-th Hasse derivative in time of the exponential of `f` is the exponential of the `k`-th
iterated derivative of `f` along `H`, divided by `k!`. This also holds for `m = 0`, where the jet
algebra is zero. -/
theorem jetExpPoly_hasseDeriv (f : MvPolynomial σ ℂ) (k : ℕ) :
    Polynomial.hasseDeriv k (jetExpPoly z m H hz f) =
      (k.factorial : ℂ)⁻¹ • jetExpPoly z m H hz ((Flow.along H)^[k] f) := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.hasseDeriv_coeff, jetExpPoly_coeff, Polynomial.coeff_smul,
    jetExpPoly_coeff, Function.iterate_add_apply, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
  have h : ((n + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Nat.cast_choose ℂ (Nat.le_add_left k n), Nat.add_sub_cancel,
    mul_comm _ ((n + k).factorial : ℂ)⁻¹, ← mul_div_assoc, inv_mul_cancel₀ h, one_div, mul_inv]

/-- The time-`s` exponential of `f` is the value of the polynomial `jetExpPoly` of `f` at the image
of `s` in the jet algebra. -/
theorem jetExp_eq_eval (s : ℂ) (f : MvPolynomial σ ℂ) :
    jetExp z m H hz s f = Polynomial.eval (algebraMap ℂ Jz s) (jetExpPoly z m H hz f) := by
  rw [jetExp, AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval]

/-- Let `L` be a homomorphism from the jet algebra at `p` to the jet algebra at `z`. Suppose that it
sends the class of each polynomial to its time-`s` exponential at `z`. Applying `L` to the
coefficients of the exponential of `f` at `p`, as a polynomial in time, gives the exponential of `f`
at `z` translated by `s`. -/
theorem jetExpPoly_map (s : ℂ) (L : Jp →ₐ[ℂ] Jz)
    (hL : ∀ f, L (Ideal.Quotient.mk (WGA.ptIdeal p ^ m) f) = jetExp z m H hz s f)
    (f : MvPolynomial σ ℂ) :
    (jetExpPoly p m H hp f).map (L : Jp →+* Jz) =
      Polynomial.taylor (algebraMap ℂ Jz s) (jetExpPoly z m H hz f) := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map, AlgHom.coe_toRingHom, jetExpPoly_coeff, map_smul, hL,
    Polynomial.taylor_coeff, jetExpPoly_hasseDeriv, Polynomial.eval_smul, jetExp_eq_eval]

/-- **Addition of times.** Let `L` be a homomorphism from the jet algebra at `p` to the jet algebra
at `z` that sends the class of each polynomial to its time-`s` exponential at `z`. Then `L` sends
the time-`t` exponential of `f` at `p` to its time-`(s + t)` exponential at `z`. The iterated
derivatives of each polynomial must eventually vanish in both jet algebras. -/
theorem jetExp_add (s t : ℂ) (L : Jp →ₐ[ℂ] Jz)
    (hL : ∀ f, L (Ideal.Quotient.mk (WGA.ptIdeal p ^ m) f) = jetExp z m H hz s f)
    (f : MvPolynomial σ ℂ) :
    L (jetExp p m H hp t f) = jetExp z m H hz (s + t) f := by
  rw [jetExp_eq_eval, jetExp_eq_eval]
  calc
    _ = Polynomial.eval (algebraMap ℂ Jz t)
        ((jetExpPoly p m H hp f).map (L : Jp →+* Jz)) := by
      rw [Polynomial.eval_map, ← L.commutes t]
      exact (Polynomial.eval₂_at_apply (L : Jp →+* Jz) (algebraMap ℂ Jp t)).symm
    _ = _ := by rw [jetExpPoly_map z p m H hz hp s L hL, Polynomial.taylor_eval, map_add, add_comm]

end UnionCorr.KTT
