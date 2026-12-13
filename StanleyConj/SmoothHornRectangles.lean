import StanleyConj.SmoothHornSchur

/-!
# Projection to the last boxes of the selected output rows

The applications of §1, Lemma 2 in `notes/stanley_8_5/smoothness_and_8_5.md`
(11 December 2026) fix the monomial output. Keep in each slot the rectangle from
the origin to the chosen row's last box. This quotient retains the selected
coefficient and kills every higher power of the corresponding abscissa.
-/

noncomputable section

open MvPolynomial Finset

namespace UnionCorr.StanleySmooth.Horn

variable {k : ℕ} {R S : Type*} [CommRing R] [CommRing S]

/-- Polynomials in the abscissas of the ordered slots, with coefficients
polynomial in their ordinates. -/
abbrev Slots (k : ℕ) (R : Type*) [CommRing R] :=
  MvPolynomial (Fin k) (MvPolynomial (Fin k) R)

/-- Constant polynomials in both sets of slot variables. -/
def scalars (k : ℕ) (R : Type*) [CommRing R] : R →+* Slots k R := C.comp C

/-- The kernel of projection onto the tensor of the rectangles ending at
the boxes in columns `b j` and rows `r j`. Both indices start at zero. -/
def rectangles (R : Type*) [CommRing R] (b r : Fin k → ℕ) : Ideal (Slots k R) where
  carrier := {p | ∀ d e : Fin k →₀ ℕ, (∀ j, d j ≤ b j) → (∀ j, e j ≤ r j) →
    coeff e (coeff d p) = 0}
  zero_mem' := by
    intro d e _ _
    simp
  add_mem' := by
    intro p q hp hq d e hd he
    rw [coeff_add, coeff_add, hp d e hd he, hq d e hd he, add_zero]
  smul_mem' := by
    intro p q hq d e hd he
    rw [smul_eq_mul, coeff_mul, coeff_sum]
    refine sum_eq_zero fun u hu => ?_
    rw [coeff_mul]
    refine sum_eq_zero fun v hv => ?_
    have hu' : u.2 ≤ d := (le_add_self (a := u.2) (b := u.1)).trans_eq (Finset.HasAntidiagonal.mem_antidiagonal.mp hu)
    have hv' : v.2 ≤ e := (le_add_self (a := v.2) (b := v.1)).trans_eq (Finset.HasAntidiagonal.mem_antidiagonal.mp hv)
    rw [hq u.2 v.2 (fun j => (hu' j).trans (hd j)) (fun j => (hv' j).trans (he j)), mul_zero]

/-- Projection to the rectangular output algebras. -/
abbrev project (R : Type*) [CommRing R] (b r : Fin k → ℕ) :=
  Ideal.Quotient.mk (rectangles R b r)

/-- In slot `j` the power of the abscissa at the width of the rectangle
is zero. -/
theorem project_X_pow (b r : Fin k → ℕ) (j : Fin k) :
    project R b r (X j) ^ (b j + 1) = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  intro d e hd _
  have h : Finsupp.single j (b j + 1) ≠ d := by
    intro hd'
    have hle := hd j
    rw [← hd', Finsupp.single_eq_same] at hle
    omega
  rw [X_pow_eq_monomial, coeff_monomial, if_neg h, coeff_zero]

/-- The coefficient of the tensor of last boxes in the product of the top
abscissa powers and a polynomial in the ordinates is the selected ordinate
coefficient. -/
theorem coeff_last_boxes (b : Fin k → ℕ) (e : Fin k →₀ ℕ)
    (u : MvPolynomial (Fin k) R) (a : R) :
    coeff e (coeff (Finsupp.equivFunOnFinite.symm b)
      ((∏ j, (X j : Slots k R) ^ b j) * C u * scalars k R a)) = a * coeff e u := by
  have hm : (∏ j, (X j : Slots k R) ^ b j) =
      monomial (Finsupp.equivFunOnFinite.symm b) 1 := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  rw [hm, mul_comm _ (scalars k R a), scalars, RingHom.comp_apply,
    mul_comm _ (C u), coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]

/-- A nonzero index Littlewood–Richardson coefficient gives an injective
scalar multiple of the tensor of last boxes over every rational algebra. -/
theorem project_detects (ι : ℚ →+* R) (b : Fin k → ℕ)
    (α β γ : YoungDiagram) (hγ : γ.length ≤ k) (hlr : lrCoeff α β γ ≠ 0)
    (a : R) (h : let π := project R b (rows k γ)
                 (∏ j, π (X j) ^ b j) * π (C (MvPolynomial.map ι (schurNumerator k α β))) *
                   π (scalars k R a) = 0) :
    a = 0 := by
  dsimp only at h
  simp only [← map_pow, ← map_prod, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h
  have he := h (Finsupp.equivFunOnFinite.symm b) (rowExponent k γ)
    (fun _ => le_rfl) (fun _ => le_rfl)
  rw [coeff_last_boxes, coeff_map, coeff_schurNumerator α β γ hγ] at he
  have hc : IsUnit (ι ((SchurFacts.vdConst k)⁻¹ * lrCoeff α β γ)) :=
    (isUnit_iff_ne_zero.mpr (mul_ne_zero (inv_ne_zero SchurFacts.vdConst_ne_zero) hlr)).map ι
  exact hc.mul_left_eq_zero.mp he

/-- The Horn inequality and the tight translation equation on a monomial
output follow once the denominator divides the specialized numerator in the
selected rectangles. The input sums `m` and `n` count the selected boxes. -/
theorem rectangle_constraint [Nontrivial R] (ι : ℚ →+* R) (b : Fin k → ℕ)
    (α β γ : YoungDiagram) (hγ : γ.length ≤ k) (hlr : lrCoeff α β γ ≠ 0)
    (a c m n : ℕ) (ε : R) (hε : Function.Injective (fun t : ℕ => t • ε))
    (hd : let π := project R b (rows k γ)
          denominator (fun j => π (X j)) ∣
            Polynomial.C (π (C (MvPolynomial.map ι (schurNumerator k α β)))) *
            Polynomial.map (π.comp (scalars k R)) (translated (c • ε) (-(a • ε)) m n)) :
    (∑ j, (b j + 1)) ≤ m + n ∧ ((∑ j, (b j + 1)) = m + n → c * m = a * n) := by
  let π := project R b (rows k γ)
  refine relative_translation_constraint (π.comp (scalars k R)) (fun j => π (X j)) b
    (project_X_pow (R := R) b (rows k γ)) (π (C (MvPolynomial.map ι (schurNumerator k α β))))
    ?_ a c m n ε hε ?_
  · intro z hz
    rw [RingHom.comp_apply] at hz
    exact project_detects ι b α β γ hγ hlr z hz
  · dsimp only at hd
    exact hd

/-- Coefficient change on both sets of slot variables. -/
def mapSlots (k : ℕ) (φ : R →+* S) : Slots k R →+* Slots k S :=
  MvPolynomial.map (MvPolynomial.map φ)

/-- Coefficient change commutes with the inclusion of scalars in the slots. -/
theorem mapSlots_scalars (φ : R →+* S) :
    (mapSlots k φ).comp (scalars k R) = (scalars k S).comp φ := by
  ext a
  simp [mapSlots, scalars]

/-- If the ordinate factor already has scalar coefficients, evaluating it in
the projected slots treats the spectral parameter as a constant extension. -/
theorem specialize_scalar (b r : Fin k → ℕ) (u : MvPolynomial (Fin k) R) :
    specialize (Polynomial.mapRingHom ((project R b r).comp (scalars k R)))
      (fun j => project R b r (C (X j))) (MvPolynomial.map Polynomial.C u) =
      Polynomial.C (project R b r (C u)) := by
  let π := project R b r
  let ψ := specialize (Polynomial.mapRingHom (π.comp (scalars k R)))
      (fun j => π (C (X j)))
  have he : ψ.comp (MvPolynomial.map Polynomial.C) =
      Polynomial.C.comp (π.comp C) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [ψ, specialize, scalars, Polynomial.coe_mapRingHom]
    · intro j
      simp [ψ, specialize]
  exact DFunLike.congr_fun he u

/-- When the specialized numerator factors, its image in the output
rectangles is the product of the two images, with the ordinate factor
constant in the spectral parameter. -/
theorem specialize_factor (b r : Fin k → ℕ) (u : MvPolynomial (Fin k) R)
    (p : Polynomial R) :
    let π := project R b r
    specialize (Polynomial.mapRingHom (π.comp (scalars k R)))
      (fun j => π (C (X j))) (C p * MvPolynomial.map Polynomial.C u) =
      Polynomial.C (π (C u)) * Polynomial.map (π.comp (scalars k R)) p := by
  dsimp only
  rw [map_mul, specialize_scalar, mul_comm]
  rw [specialize, eval₂Hom_C, Polynomial.coe_mapRingHom]

/-- Evaluate the ordinate variables at the projected slots in the given
rectangles while keeping the spectral parameter free. -/
def inRectangles (R : Type*) [CommRing R] (b r : Fin k → ℕ) :=
  specialize (Polynomial.mapRingHom ((project R b r).comp (scalars k R)))
    (fun j => project R b r (C (X j)))

/-- The projected numerator of the translated inputs is the product of
the translated row relations and the ordinate factor. The selected row
widths `m i` and `n i` may be zero for padded input rows. -/
theorem translated_numerator (φ : R →+* S) (ι : ℚ →+* S)
    (α β : YoungDiagram) (hα : α.length ≤ k) (hβ : β.length ≤ k)
    (f g : Fin k → Polynomial (Polynomial R)) (m n : Fin k → ℕ) (v w : S)
    (hf : ∀ i, Polynomial.map (Polynomial.mapRingHom φ) (f i) =
      Polynomial.monomial (rows k α i) ((Polynomial.X - Polynomial.C v) ^ m i))
    (hg : ∀ i, Polynomial.map (Polynomial.mapRingHom φ) (g i) =
      Polynomial.monomial (rows k β i) ((Polynomial.X - Polynomial.C w) ^ n i))
    (B : MvPolynomial (Fin k) (Polynomial R))
    (hB : vandermondeProd k (Polynomial R) * B = alternant f * alternant g)
    (b r : Fin k → ℕ) :
    inRectangles S b r (MvPolynomial.map (Polynomial.mapRingHom φ) B) =
      Polynomial.C (project S b r (C (MvPolynomial.map ι (schurNumerator k α β)))) *
        Polynomial.map ((project S b r).comp (scalars k S))
          (translated v w (∑ i, m i) (∑ i, n i)) := by
  have he := map_numerator_of_rows (Polynomial.mapRingHom φ)
    (Polynomial.C.comp ι) α β hα hβ f g _ _ hf hg B hB
  rw [he, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, ← MvPolynomial.map_map]
  exact specialize_factor b r _ (translated v w _ _)

end UnionCorr.StanleySmooth.Horn
