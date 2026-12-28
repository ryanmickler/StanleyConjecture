import StanleyConj.GenKTTColumnTests

/-!
# Specializing the shifted Horn resolvent

For equation (4) of `notes/geometric_ktt/horn_separation.md` the output columns move as well as the
input columns. We work over the dual numbers, with infinitesimal `ε`. An output row of width `w`
whose column speeds add to `h w` is translated by `ε h(w) / w`, that is by `ε` times the average
speed of its columns.

This module compares the product of the input row polynomials with the product of the shifted
factors of the selected output rows. By tightness both have degree the total selected width, and
both reduce to the same power of `X` when `ε` is set to zero. Equality of their next coefficients
is the identity for (4).
-/

noncomputable section
namespace UnionCorr.KTT

open StanleySmooth.Horn Polynomial

variable {k : ℕ}

/-- The ring map from the dual numbers to `ℂ` that sends `ε` to zero. -/
abbrev reduceDual : DualNumber ℂ →+* ℂ := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom

/-- Consider a chart point `ε z` over the dual numbers, and suppose that the
relation of row `i` is `y^i` times a polynomial `f` in the abscissa. When `ε` is
set to zero, `f` becomes `X^w`, where `w` is the width of the row. -/
theorem reduceDual_row {ρ : YoungDiagram} {z : ChartVar ρ → ℂ} {i : ℕ}
    {f : Polynomial (DualNumber ℂ)}
    (h : rowRelation ρ (fun q => TrivSqZeroExt.inr (z q) : ChartVar ρ → DualNumber ℂ) i =
      monomial i f) : f.map reduceDual = X ^ ρ.rowLen i := by
  have hz : reduceDual ∘ (fun q => TrivSqZeroExt.inr (z q) : ChartVar ρ → DualNumber ℂ) =
      shiftX ρ (0 : ℂ) := by rw [shiftX_zero]; rfl
  have he := congrArg (Polynomial.map (mapRingHom reduceDual)) h
  rw [map_rowRelation, hz, rowRelation_shiftX _ _ (by simp), map_zero, sub_zero,
    map_monomial, coe_mapRingHom] at he
  simpa using (congrArg (fun p => p.coeff i) he).symm

/-- Two polynomials over the dual numbers that agree when `ε` is set to zero
have the same product with every multiple of `ε`. -/
theorem inr_mul_of_reduceDual {p q : Polynomial (DualNumber ℂ)}
    (h : p.map reduceDual = q.map reduceDual) (v : ℂ) :
    C (TrivSqZeroExt.inr v) * p = C (TrivSqZeroExt.inr v) * q := by
  apply Polynomial.ext
  intro i
  rw [coeff_C_mul, coeff_C_mul]
  have hi := congrArg (fun f => f.coeff i) h
  simp only [coeff_map] at hi
  change (p.coeff i).fst = (q.coeff i).fst at hi
  apply TrivSqZeroExt.ext <;> simp [hi]

/-- The horizontal translation of an output row of width `d+1`: `ε` times the
average `h (d+1) / (d+1)` of the speeds of its columns. -/
def rowShift (h : ℕ → ℂ) (d : ℕ) : DualNumber ℂ :=
  TrivSqZeroExt.inr (h (d+1) / ((d : ℂ)+1))

/-- The next coefficient of the shifted factor `(X - rowShift h d)^(d+1)` is
`-ε h(d+1)`, minus the sum of the column speeds of the row. -/
theorem nextCoeff_rowShift (h : ℕ → ℂ) (d : ℕ) :
    ((X - C (rowShift h d)) ^ (d+1)).nextCoeff =
      -TrivSqZeroExt.inr (h (d+1)) := by
  rw [(monic_X_sub_C _).nextCoeff_pow, nextCoeff_X_sub_C, smul_neg, rowShift,
    ← TrivSqZeroExt.inr_smul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    mul_div_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero d : (d : ℂ)+1 ≠ 0)]

/-- Equality modulo `X^n` forces equality of the next coefficients
when both degrees are `n`. This includes degree zero. -/
theorem nextCoeff_of_sub_dvd {R : Type*} [CommRing R] {p q : Polynomial R}
    {n : ℕ} (hp : p.natDegree = n) (hq : q.natDegree = n) (hd : X ^ n ∣ p - q) :
    p.nextCoeff = q.nextCoeff := by
  rw [nextCoeff, nextCoeff, hp, hq]
  split
  · rfl
  · have he := X_pow_dvd_iff.mp hd (n-1) (by omega)
    rwa [coeff_sub, sub_eq_zero] at he

/-- Let `F j` and `G j` be monic polynomials over the dual numbers whose
degrees add to the total width `n = ∑ (b j + 1)` of the selected output rows.
Suppose that `X^n` divides the difference between the product of all `F j` and
`G j` and the product of the shifted factors of the output rows. Then the next
coefficients of the `F j` and `G j` add to `∑ -ε h(b j + 1)`. -/
theorem sum_nextCoeff_shifted (F G : Fin k → Polynomial (DualNumber ℂ))
    (hf : ∀ j, (F j).Monic) (hg : ∀ j, (G j).Monic)
    (b : Fin k → ℕ) (h : ℕ → ℂ)
    (he : ∑ j, (b j + 1) = (∑ j, (F j).natDegree) + ∑ j, (G j).natDegree)
    (hd : X ^ (∑ j, (b j + 1)) ∣
      (∏ j, F j) * (∏ j, G j) - ∏ j, (X - C (rowShift h (b j))) ^ (b j + 1)) :
    (∑ j, (F j).nextCoeff) + (∑ j, (G j).nextCoeff) =
      ∑ j, -TrivSqZeroExt.inr (h (b j + 1)) := by
  have hF := monic_prod_of_monic Finset.univ F (fun i _ => hf i)
  have hG := monic_prod_of_monic Finset.univ G (fun i _ => hg i)
  have hD (i : Fin k) : ((X - C (rowShift h (b i))) ^ (b i+1)).Monic :=
    (monic_X_sub_C _).pow _
  have eq := nextCoeff_of_sub_dvd (by
    rw [hF.natDegree_mul hG, natDegree_prod_of_monic _ F (fun i _ => hf i),
      natDegree_prod_of_monic _ G (fun i _ => hg i), he]) (by
    rw [natDegree_prod_of_monic _ _ (fun i _ => hD i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one]) hd
  rw [hF.nextCoeff_mul hG, Monic.nextCoeff_prod _ F (fun i _ => hf i),
    Monic.nextCoeff_prod _ G (fun i _ => hg i), Monic.nextCoeff_prod _ _ (fun i _ => hD i)] at eq
  simpa only [nextCoeff_rowShift] using eq

/-- Suppose that each `F j` and `G j` reduces to a power of `X` when `ε` is set
to zero, and that their degrees add to `n`. Then every multiple of `ε` has the
same product with the product of all `F j` and `G j` as with `X^n`. -/
theorem smul_input_rows (F G : Fin k → Polynomial (DualNumber ℂ))
    (hf : ∀ j, (F j).map reduceDual = X ^ (F j).natDegree)
    (hg : ∀ j, (G j).map reduceDual = X ^ (G j).natDegree)
    {n : ℕ} (he : n = (∑ j, (F j).natDegree) + ∑ j, (G j).natDegree)
    (v : ℂ) : (TrivSqZeroExt.inr v : DualNumber ℂ) • ((∏ j, F j) * ∏ j, G j) =
      (TrivSqZeroExt.inr v : DualNumber ℂ) • (X ^ n : Polynomial (DualNumber ℂ)) := by
  rw [smul_eq_C_mul, smul_eq_C_mul]
  apply inr_mul_of_reduceDual
  simp only [Polynomial.map_mul, Polynomial.map_prod, hf, hg, Polynomial.map_pow, map_X,
    Finset.prod_pow_eq_pow_sum, he, pow_add]

open MvPolynomial in
/-- The ordinate in the output rectangle ending at zero-based row
`r j` is nilpotent of order at most `r j + 1`. -/
theorem project_Y_pow {R : Type*} [CommRing R] (b r : Fin k → ℕ) (j : Fin k) :
    project R b r (MvPolynomial.C (MvPolynomial.X j)) ^ (r j + 1) = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, ← map_pow]
  intro d e _ he
  have h : Finsupp.single j (r j + 1) ≠ e := by
    intro he'
    have hle := he j
    rw [← he', Finsupp.single_eq_same] at hle
    omega
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_C]
  split
  · rw [MvPolynomial.coeff_monomial, ite_eq_right h]
  · rw [MvPolynomial.coeff_zero]

end UnionCorr.KTT
