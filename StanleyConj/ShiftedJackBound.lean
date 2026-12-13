import StanleyConj.ShiftedJackInterpolation

/-!
# The polynomial bound from the interpolation proof

Intersect the integer Laurent lattice with the rational polynomial lattice after
rescaling. The rational bound of Alexandersson–Féray is an explicit hypothesis.
The independent proof by characters needs no rational bound.
-/

open SymFun Polynomial

noncomputable section

namespace ShiftedJack

local notation "K" => RatFunc ℚ
local notation "α" => jackAlpha
local notation "ι" => algebraMap (Polynomial ℚ) K

/-- If an integer Laurent polynomial is polynomial over the rationals, then it is
polynomial over the integers. At each step remove one zero constant coefficient. -/
theorem integer_of_laurent_of_polynomial {x : K} (hl : x ∈ laurent)
    (hq : ∃ q : Polynomial ℚ, ι q = x) : x ∈ integerPolys := by
  obtain ⟨k, hk⟩ := hl
  obtain ⟨q, rfl⟩ := hq
  induction k generalizing q with
  | zero => simpa using hk
  | succ k ih =>
    have hh : α ^ k * ι (X * q) ∈ integerPolys := by
      rw [map_mul, RatFunc.algebraMap_X, ← mul_assoc, ← pow_succ]
      exact hk
    obtain ⟨p, hp⟩ := ih (X * q) hh
    change aeval α p = ι (X * q) at hp
    have hm : p.map (algebraMap ℤ ℚ) = X * q := by
      apply RatFunc.algebraMap_injective ℚ
      rw [← RatFunc.aeval_X_left_eq_algebraMap,
        aeval_map_algebraMap]
      exact hp
    have hd : p.divX.map (algebraMap ℤ ℚ) = q := by
      ext i
      rw [coeff_map, coeff_divX, ← coeff_map, hm, coeff_X_mul]
    refine ⟨p.divX, ?_⟩
    change aeval α p.divX = ι q
    rw [← hd, ← RatFunc.aeval_X_left_eq_algebraMap, aeval_map_algebraMap]

/-- The interpolation proof gives the integer exponent bound on assuming the rational
bound of Alexandersson–Féray, *A positivity conjecture on the structure constants of shifted
Jack functions*, [arXiv:1912.05203v1](https://arxiv.org/pdf/1912.05203v1#page=4),
Proposition 2, p. 4. That bound applies for nonempty inputs. Only the rational
polynomial witness is needed here. -/
theorem pairing_polynomial_of_interpolation {P : YoungDiagram → SymFun K} (hP : IsJackP α P)
    (hs : HasShiftPolynomial P) (hb : HasBarOperator) (μ ν lam : YoungDiagram)
    (hq : ∃ q : Polynomial ℚ, ι q =
      α ^ ((μ.size : ℤ) + ν.size - lam.size - 2) * pairing P μ ν lam) :
    α ^ ((μ.size : ℤ) + ν.size - lam.size - 2) * pairing P μ ν lam ∈ integerPolys := by
  refine integer_of_laurent_of_polynomial (laurent.mul_mem ?_
    (pairing_laurent_of_interpolation hP hs hb μ ν lam)) hq
  generalize (μ.size : ℤ) + ν.size - lam.size - 2 = e
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg e
  · rw [zpow_natCast]
    exact laurent.pow_mem (integerPolys_le_laurent alpha_mem) m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact laurent.pow_mem inv_alpha_mem m

end ShiftedJack
