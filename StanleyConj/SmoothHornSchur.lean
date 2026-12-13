import StanleyConj.SmoothHornOrder
import StanleyConj.SchurFacts

/-!
# The coefficient of the selected rows in the Horn resolvent

We calculate the ordinate coefficient in §1, Lemma 2 of
`notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026). The row indices are decreasing
and zero-based. We use the proved Jacobi–Trudi and bialternant identities in
`StanleyConj.SchurFacts`. The factor `vdConst` records the library's convention
for the sign of the Vandermonde.
-/

noncomputable section

open MvPolynomial Finset SymFun SchurFacts

namespace UnionCorr.StanleySmooth.Horn

variable {k : ℕ}

/-- Zero-based row indices in decreasing order for the subset corresponding
to a partition `ρ` of length at most `k`. -/
def rows (k : ℕ) (ρ : YoungDiagram) (j : Fin k) : ℕ :=
  ρ.rowLen j + (k - 1 - j)

/-- Exponent of the ordered monomial for a subset of rows. -/
def rowExponent (k : ℕ) (ρ : YoungDiagram) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (rows k ρ)

/-- The term of the Vandermonde indexed by `σ` shifts the target exponents
to the complete homogeneous indices in the corresponding Jacobi–Trudi term.
A negative index gives zero on both sides. -/
theorem coeff_shift (ρ : YoungDiagram) (σ : Equiv.Perm (Fin k)) (f : SymFun ℚ) :
    coeff (rowExponent k ρ)
      (monomial (Finsupp.equivFunOnFinite.symm fun i => k - 1 - (σ i : ℕ)) 1 *
        toPoly k f) =
      hallForm (∏ i : Fin k, hInt ((ρ.rowLen i : ℤ) - i + ((σ i : ℕ) : ℤ))) f := by
  let a := Finsupp.equivFunOnFinite.symm (fun i => k - 1 - (σ i : ℕ))
  let b := rowExponent k ρ
  have hb (i : Fin k) : b i = ρ.rowLen i + (k - 1 - i) := rfl
  have ha (i : Fin k) : a i = k - 1 - (σ i : ℕ) := rfl
  rw [coeff_monomial_mul']
  by_cases h : a ≤ b
  · rw [if_pos h, one_mul]
    have hv : (∏ i : Fin k, (hInt ((ρ.rowLen i : ℤ) - i + ((σ i : ℕ) : ℤ)) : SymFun ℚ)) =
        ∏ i : Fin k, hFun ((b - a) i) := by
      refine prod_congr rfl fun i _ => ?_
      have hi := h i
      rw [ha, hb] at hi
      have := i.isLt
      have := (σ i).isLt
      rw [Finsupp.tsub_apply, hb, ha, hInt, if_neg (by omega)]
      congr 1
      omega
    rw [hv, hallForm_prod_hFun]
    congr 1
    exact Finsupp.ext fun i => rfl
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, a i ≤ b i from h)
    rw [ha, hb] at hi
    have := i.isLt
    have := (σ i).isLt
    rw [prod_eq_zero (mem_univ i) (hInt_of_neg (by omega)), hallForm_zero_left]

/-- The coefficient of the shifted diagram monomial in the product of the
basic alternant and a symmetric function is its Schur coefficient. -/
theorem coeff_alt_mul (ρ : YoungDiagram) (hρ : ρ.length ≤ k) (f : SymFun ℚ) :
    coeff (rowExponent k ρ) (alt k (fun j => k - 1 - j) * toPoly k f) =
      hallForm (schur ρ) f := by
  rw [alt_eq_sum, sum_mul, coeff_sum, schur_eq_sum ρ hρ, hallForm_sum_smul_left]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun σ => ?_
  rw [smul_mul_assoc, coeff_smul, smul_eq_mul, coeff_shift ρ σ.symm]
  simp [Equiv.Perm.inv_def]

/-- The ordinate factor of the numerator after the selected input relations
are factored into a polynomial of the abscissa and a power of the ordinate. -/
def schurNumerator (k : ℕ) (α β : YoungDiagram) : MvPolynomial (Fin k) ℚ :=
  C (vdConst k)⁻¹ *
    (alt k (fun j => k - 1 - j) * toPoly k (schur α * schur β : SymFun ℚ))

/-- Multiplying the ordinate factor by the Vandermonde recovers the two
alternants, by Macdonald I (3.1) in the normalization of `SchurFacts`. -/
theorem vandermonde_mul_schurNumerator (α β : YoungDiagram)
    (hα : α.length ≤ k) (hβ : β.length ≤ k) :
    vandermondeProd k ℚ * schurNumerator k α β =
      alt k (rows k α) * alt k (rows k β) := by
  unfold rows
  rw [schurNumerator, vandermondeProd_eq_alt, map_mul,
    macdonald1995_i_eq_3_1_bialternant α hα, macdonald1995_i_eq_3_1_bialternant β hβ]
  have hc : (C (vdConst k) : MvPolynomial (Fin k) ℚ) * C (vdConst k)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ vdConst_ne_zero, map_one]
  linear_combination
    (alt k (fun j => k - 1 - j)) ^ 2 * toPoly k (schur α : SymFun ℚ) *
      toPoly k (schur β : SymFun ℚ) * hc

/-- The coefficient which detects the selected output rows is the index
Littlewood–Richardson coefficient times the inverse Vandermonde sign. -/
theorem coeff_schurNumerator (α β γ : YoungDiagram) (hγ : γ.length ≤ k) :
    coeff (rowExponent k γ) (schurNumerator k α β) = (vdConst k)⁻¹ * lrCoeff α β γ := by
  rw [schurNumerator, coeff_C_mul, coeff_alt_mul γ hγ, hallForm_comm, lrCoeff_eq_hallForm]

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The difference of distinct variables is regular over any coefficient ring.
Translate the first variable by the second to reduce to regularity of a variable. -/
theorem regular_difference {i j : Fin k} (h : i ≠ j) :
    IsLeftRegular (X i - X j : MvPolynomial (Fin k) R) := by
  let T (a : MvPolynomial (Fin k) R) :=
    eval₂Hom C (fun s => if s = i then X i + a else X s)
  have hi : (T (-X j)).comp (T (X j)) = RingHom.id (MvPolynomial (Fin k) R) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [T]
    · intro s
      by_cases hs : s = i
      · simp [T, hs, h.symm]
      · simp [T, hs]
  intro p q hpq
  have ht := congrArg (T (X j)) hpq
  simp [T, h.symm] at ht
  have he : T (X j) p = T (X j) q := ht
  have hl : Function.LeftInverse (T (-X j)) (T (X j)) :=
    fun r => DFunLike.congr_fun hi r
  exact hl.injective he

/-- The Vandermonde can be cancelled over an arbitrary base, in particular
after mapping chart coefficients to the dual numbers. -/
theorem regular_vandermonde :
    IsLeftRegular (vandermondeProd k R) :=
  IsLeftRegular.prod fun _ _ => IsLeftRegular.prod fun _ hj =>
    regular_difference (mem_Ioi.mp hj).ne

/-- Mapping coefficients leaves the Vandermonde unchanged. -/
theorem map_vandermonde (φ : R →+* S) :
    MvPolynomial.map φ (vandermondeProd k R) = vandermondeProd k S := by
  simp [vandermondeProd]

/-- If each input relation becomes a single power of its ordinate, the
determinant factors into the product of row coefficients and an alternant. -/
theorem map_alternant_of_rows (φ : R →+* S) (ι : ℚ →+* S)
    (f : Fin k → Polynomial R) (d : Fin k → ℕ) (p : Fin k → S)
    (h : ∀ i, Polynomial.map φ (f i) = Polynomial.monomial (d i) (p i)) :
    MvPolynomial.map φ (alternant f) =
      C (∏ i, p i) * MvPolynomial.map ι (alt k d) := by
  rw [alternant, RingHom.map_det, alt, RingHom.map_det, map_prod, ← Matrix.det_mul_row]
  congr 1
  refine Matrix.ext fun j i => ?_
  change (MvPolynomial.map φ)
      ((f i).eval₂ C (X j)) = C (p i) * MvPolynomial.map ι (X j ^ d i)
  have hc : (MvPolynomial.map (σ := Fin k) φ).comp C = C.comp φ := by
    ext r
    simp
  rw [Polynomial.hom_eval₂, hc, map_X, ← Polynomial.eval₂_map,
    h i, Polynomial.eval₂_monomial, map_pow, map_X]

/-- Specializing the chart numerator to homogeneous relations separates the
row coefficients and the Schur polynomial calculation. This identity holds
before substituting the ordinate classes in the finite output algebra. -/
theorem map_numerator_of_rows (φ : R →+* S) (ι : ℚ →+* S)
    (α β : YoungDiagram) (hα : α.length ≤ k) (hβ : β.length ≤ k)
    (f g : Fin k → Polynomial R) (p q : Fin k → S)
    (hf : ∀ i, Polynomial.map φ (f i) = Polynomial.monomial (rows k α i) (p i))
    (hg : ∀ i, Polynomial.map φ (g i) = Polynomial.monomial (rows k β i) (q i))
    (B : MvPolynomial (Fin k) R)
    (hB : vandermondeProd k R * B = alternant f * alternant g) :
    MvPolynomial.map φ B =
      C ((∏ i, p i) * ∏ i, q i) * MvPolynomial.map ι (schurNumerator k α β) := by
  apply regular_vandermonde
  dsimp only
  have he := congrArg (MvPolynomial.map φ) hB
  rw [map_mul, map_vandermonde, map_mul, map_alternant_of_rows φ ι f _ _ hf,
    map_alternant_of_rows φ ι g _ _ hg] at he
  have hv := congrArg (MvPolynomial.map ι) (vandermonde_mul_schurNumerator α β hα hβ)
  rw [map_mul, map_vandermonde, map_mul] at hv
  rw [he, mul_left_comm (vandermondeProd k S), hv, map_mul]
  ring

end UnionCorr.StanleySmooth.Horn
