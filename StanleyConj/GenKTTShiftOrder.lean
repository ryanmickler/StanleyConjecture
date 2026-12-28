import StanleyConj.SmoothHornRectangles

/-!
# First-order shifts of the selected output rows

This is the order calculation for moving output columns in *Geometric KTT (GKTT) and
Hamiltonian separation* (`notes/geometric_ktt/horn_separation.md`,
27 December 2026, §3, equation (4)). We use the selected rectangles of the proof of
Lemma 2 in §1 of `notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026).

The output shifts have pairwise zero products, including their squares. Subtract the
product of the shifted output row polynomials from the input polynomial. Each shift
annihilates this difference. Monicity of the shifted denominator gives the same
annihilation for the quotient, so the unshifted order bound applies to the difference.
-/

open Polynomial Finset

namespace UnionCorr.KTT

open StanleySmooth.Horn

variable {R A : Type*} [CommRing R] [CommRing A] {k : ℕ}

/-- If multiplication by `t` identifies two factors at each index, it also identifies
their products. This uses only one copy of `t`, even if `t` is nilpotent. -/
private theorem mul_prod_congr {α S : Type*} [CommMonoid S] (s : Finset α)
    {f g : α → S} {t : S} (h : ∀ i, t * f i = t * g i) :
    t * ∏ i ∈ s, f i = t * ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, ← mul_assoc, h i, mul_right_comm, ih,
      mul_right_comm, mul_assoc]

/-- A scalar annihilating all the shifts identifies the product of the shifted row
polynomials with the monomial of the total width. -/
private theorem mul_shifted_rows (b : Fin k → ℕ) (c : Fin k → R) (r : R)
    (hr : ∀ j, r * c j = 0) :
    C r * (∏ j, (X - C (c j)) ^ (b j + 1)) =
      C r * X ^ (∑ j, (b j + 1)) := by
  rw [← prod_pow_eq_pow_sum]
  apply mul_prod_congr
  intro j
  have h : C r * (X - C (c j)) = C r * X := by
    rw [mul_sub, ← _root_.map_mul, hr, _root_.map_zero, sub_zero]
  simpa only [prod_const, card_range] using
    mul_prod_congr (range (b j + 1)) (f := fun _ => X - C (c j)) (g := fun _ => X) (fun _ => h)

/-- If every shift annihilates a polynomial divisible by the shifted denominator,
the unshifted denominator also divides it. The shifted denominator is monic, so
each shift annihilates the quotient even over a ring with zero divisors. -/
private theorem denominator_dvd_of_shift (x d : Fin k → A) {a : A[X]}
    (ha : ∀ i, C (d i) * a = 0) (hd : denominator (fun j => x j + d j) ∣ a) :
    denominator x ∣ a := by
  obtain ⟨q, hq⟩ := hd
  have hz (i : Fin k) : C (d i) * q = 0 := by
    apply (denominator_monic (fun j => x j + d j)).mul_right_eq_zero_iff.mp
    rw [mul_left_comm, ← hq, ha]
  refine ⟨q, hq.trans ?_⟩
  rw [mul_comm _ q, mul_comm _ q, denominator, denominator]
  apply mul_prod_congr
  intro i
  rw [_root_.map_add, ← sub_sub, mul_sub, mul_comm q (C (d i)), hz, sub_zero]

/-- In the selected rectangles suppose the top abscissa powers times `u` detect
scalars. Let the shifts `c i` have pairwise zero products and suppose each `c i`
annihilates the difference of `p` and the monomial of the total width. If the
shifted denominator divides the specialized numerator, then `p` agrees with the
product of the shifted row polynomials modulo `X` to the total width. -/
theorem shifted_order (ι : R →+* A) (x : Fin k → A) (b : Fin k → ℕ)
    (hx : ∀ j, x j ^ (b j + 1) = 0) (u : A)
    (hu : ∀ a, (∏ j, x j ^ b j) * u * ι a = 0 → a = 0)
    (c : Fin k → R) (hc : ∀ i j, c i * c j = 0)
    (p : R[X]) (hp : ∀ i, c i • p = c i • (X ^ (∑ j, (b j + 1)) : R[X]))
    (hd : denominator (fun j => x j + ι (c j)) ∣ C u * Polynomial.map ι p) :
    X ^ (∑ j, (b j + 1)) ∣ p - ∏ j, (X - C (c j)) ^ (b j + 1) := by
  let D := ∏ j, (X - C (c j)) ^ (b j + 1)
  have hD : denominator (fun j => x j + ι (c j)) ∣ Polynomial.map ι D := by
    simp only [denominator, D, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
      map_X, map_C]
    apply prod_dvd_prod_of_dvd
    intro j _
    rw [dvd_iff_isRoot, IsRoot.def, eval_pow, eval_sub, eval_X, eval_C, add_sub_cancel_right]
    exact hx j
  have hz (i : Fin k) : C (c i) * (p - D) = 0 := by
    have hi := hp i
    rw [smul_eq_C_mul, smul_eq_C_mul] at hi
    rw [mul_sub, hi, sub_eq_zero]
    exact (mul_shifted_rows b c (c i) (hc i)).symm
  apply selected_order ι x b hx u hu (p - D)
  apply denominator_dvd_of_shift x (fun j => ι (c j))
  · intro i
    rw [mul_left_comm, ← map_C, ← Polynomial.map_mul, hz, Polynomial.map_zero, mul_zero]
  · rw [Polynomial.map_sub, mul_sub]
    exact dvd_sub hd (dvd_mul_of_dvd_right hD _)

end UnionCorr.KTT
