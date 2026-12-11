import StanleyConj.MacSkewDualityMain
import StanleyConj.MacAtZero
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Polynomiality of the integral Macdonald pairing

The proof uses `macJ_isLaurent` and `macJ_isDualLaurent` from the library's treatment of R.
Mickler, *Congruences of shifted Jack Littlewood–Richardson coefficients*,
[arXiv:2606.17822v3](https://arxiv.org/html/2606.17822v3), Lemma 8 and Proposition 6. We
deduce polynomiality of the three-point pairing by combining the Laurent bound with regularity
at the origin.

For the classical argument, I. G. Macdonald, [*Symmetric Functions and Hall
Polynomials*](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf), 2nd ed. (1995), VI
(8.9)–(8.11), p. 354, and §8, Example 11(b), p. 367, reduces integrality to that of the Kostka
coefficients. S. Sahi, [*Interpolation, Integrality, and a Generalization of Macdonald’s
Polynomials*](https://ow3.math.rutgers.edu/~sahi/Reprints/96imrn-interpolation.pdf), IMRN
1996, Theorem 1.2, p. 458, proves Kostka integrality. The Lean proof here is independent of
that theorem.
-/

open MvPolynomial SymFun MacCongruence

noncomputable section

namespace MacZero

local notation "j" => algebraMap Pol QQt
local notation "u" => (X 0 * X 1 : Pol)

/-- Every Laurent polynomial in `q,t` can be written as an ordinary polynomial divided by
`(qt)^n` for some `n`. -/
private theorem exists_clear_laurent {x : QQt} (hx : x ∈ laurentQt) :
    ∃ (n : ℕ) (p : Pol), x * j (u ^ n) = j p := by
  unfold laurentQt at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, X 0, by simp [macQ]⟩
    · refine ⟨1, X 1, ?_⟩
      rw [pow_one, map_mul, ← macQ, ← macT, ← mul_assoc, inv_mul_cancel₀ macQ_ne_zero, one_mul]
    · exact ⟨0, X 1, by simp [macT]⟩
    · refine ⟨1, X 0, ?_⟩
      rw [pow_one, map_mul, ← macQ, ← macT, mul_comm macQ macT, ← mul_assoc,
        inv_mul_cancel₀ macT_ne_zero, one_mul]
  | algebraMap r =>
    refine ⟨0, C r, ?_⟩
    rw [pow_zero, map_one, mul_one]
    rw [← RingHom.comp_apply]
    simp only [eq_ratCast]
  | add x y _ _ hx hy =>
    obtain ⟨a, p, hp⟩ := hx
    obtain ⟨b, r, hr⟩ := hy
    refine ⟨a + b, p * u ^ b + r * u ^ a, ?_⟩
    rw [pow_add, map_add, map_mul, map_mul, map_mul, ← hp, ← hr]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, p, hp⟩ := hx
    obtain ⟨b, r, hr⟩ := hy
    refine ⟨a + b, p * r, ?_⟩
    rw [pow_add, map_mul, map_mul, ← hp, ← hr]
    ring

/-- A Laurent polynomial regular at the simultaneous zero of both variables is
an ordinary polynomial, since neither variable divides a regular denominator. -/
theorem polynomial_of_laurent_of_regular {x : QQt} (hx : x ∈ laurentQt)
    (hr : MacZero.IsReg x) : ∃ p : Pol, j p = x := by
  obtain ⟨n, a, ha⟩ := exists_clear_laurent hx
  obtain ⟨c, b, r, h0, hb, _⟩ := hr
  have h : a * r = b * u ^ n := by
    apply MacZero.algebraMap_pol_injective
    rw [map_mul, map_mul, ← ha, ← hb]
    ring
  have hrel (i : Fin 2) : IsRelPrime (X i : Pol) r := by
    apply (MvPolynomial.X_prime (R := ℚ) (i := i)).irreducible.isRelPrime_iff_not_dvd.mpr
    rintro ⟨s, hs⟩
    apply h0
    rw [hs, map_mul, constantCoeff_X, zero_mul]
  have hp : IsRelPrime (u ^ n) r := ((hrel 0).mul_left (hrel 1)).pow_left
  have hd : u ^ n ∣ a * r := h ▸ dvd_mul_left _ _
  obtain ⟨p, hp'⟩ := hp.dvd_of_dvd_mul_right hd
  have hu : j (u ^ n) ≠ 0 := by
    rw [map_pow, map_mul, ← macQ, ← macT]
    exact pow_ne_zero _ (mul_ne_zero macQ_ne_zero macT_ne_zero)
  refine ⟨p, mul_right_cancel₀ hu ?_⟩
  rw [ha, hp', map_mul, mul_comm]

end MacZero

namespace SymFun

/-- For any Macdonald family and all partitions `μ, ν, λ`, the integral-form pairing
`⟨J_μ J_ν, J_λ⟩` belongs to `ℚ[q,t]`. We pair a product in the Laurent lattice with an element
of its scalar-product dual, then use regularity at `(0,0)` to remove the Laurent denominator.
`macPair_integral` strengthens this to `ℤ[q,t]`. -/
theorem macPair_is_polynomial {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (μ ν lam : YoungDiagram) :
    ∃ p : MvPolynomial (Fin 2) ℚ, algebraMap _ QQt p = macPair macQ macT P μ ν lam := by
  apply MacZero.polynomial_of_laurent_of_regular _ (MacZero.hasRes_macPair hP μ ν lam).isReg
  have hdual := macJ_isDualLaurent macdonald1995_vi_eq_6_19_norm_formula_holds hP lam
  unfold macPair macForm
  rw [diagForm_comm]
  exact isDualLaurentSF_iff.mp hdual _ ((macJ_isLaurent hP μ).mul (macJ_isLaurent hP ν))

end SymFun
