import StanleyConj.SmoothHornInterpolation

/-!
# Lifting row relations on the monomial chart

This implements the normal-form lifts and the infinitesimal input translations
of §1, Lemma 2 of `notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026). The output
stays at its monomial ideal. All formulas include the padded rows.
-/

open Finset Polynomial

noncomputable section

namespace UnionCorr.StanleySmooth.Horn

open WGA
open scoped Matrix

variable {ρ : YoungDiagram} {R S : Type*} [CommRing R] [CommRing S]

/-- Subtract the normal form of the first excluded monomial of row `i`.
The inner variable is the abscissa and the outer one is the ordinate. -/
def rowRelation (ρ : YoungDiagram) (z : ChartVar ρ → R) (i : ℕ) : R[X][X] :=
  monomial i (X ^ ρ.rowLen i) -
    ∑ c : Cell ρ, monomial c.1.1 (monomial c.1.2 (piCol ρ z (i, ρ.rowLen i) c))

/-- Normal-form lifts are polynomial in the chart coordinates, so they
specialize over any base ring. -/
theorem map_rowRelation (φ : R →+* S) (ρ : YoungDiagram) (z : ChartVar ρ → R) (i : ℕ) :
    Polynomial.map (mapRingHom φ) (rowRelation ρ z i) = rowRelation ρ (φ ∘ z) i := by
  simp only [rowRelation, Polynomial.map_sub, map_monomial, coe_mapRingHom,
    Polynomial.map_pow, map_X, Polynomial.map_sum]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [← ChartNum.comp_piCol, Function.comp_apply]

/-- The lifted row relation vanishes at each point annihilating the
specialized chart ideal. -/
theorem atPoint_rowRelation (φ : R →+* ℂ) (z : ChartVar ρ → R)
    (hz : IsChartPoint ρ (φ ∘ z)) (h0 : (0, 0) ∈ ρ.cells)
    (P : Fin 2 → ℂ) (hP : pointIdeal ρ (φ ∘ z) ≤ RingHom.ker (MvPolynomial.eval P))
    (i : ℕ) : atPoint φ (P 0) (P 1) (rowRelation ρ z i) = 0 := by
  rw [atPoint, rowRelation, eval₂_sub, eval₂_monomial, sub_eq_zero]
  change eval₂ φ (P 0) (X ^ ρ.rowLen i) * P 1 ^ i =
    eval₂RingHom (eval₂RingHom φ (P 0)) (P 1) _
  rw [eval₂_X_pow, point_normal_form hz h0 P hP, _root_.map_sum]
  refine sum_congr rfl fun c _ => ?_
  change _ = eval₂ (eval₂RingHom φ (P 0)) (P 1) (monomial _ _)
  rw [eval₂_monomial, ← ChartNum.comp_piCol, Function.comp_apply]
  change _ = eval₂ φ (P 0) (monomial _ _) * _
  rw [eval₂_monomial]
  ring

/-- The linear term of abscissa translation in every border coordinate.
For an excluded monomial of column index `j` the correction is `j • v`
on its predecessor in the same row if that predecessor is standard.
Both multiplication matrices have border entries of this form. -/
def shiftX (ρ : YoungDiagram) (v : R) (q : ChartVar ρ) : R :=
  if q.1.2.1.val + (0,1) = step q.1.1 q.1.2.2.val then
    (step q.1.1 q.1.2.2.val).2 • v else 0

/-- Translating by zero gives the monomial chart origin. -/
@[simp] theorem shiftX_zero (ρ : YoungDiagram) :
    shiftX ρ (0 : R) = 0 := by
  ext q
  simp [shiftX]

/-- Powers of the ordinate applied to the unit use only column zero.
The ordinate border at the end of that column has zero abscissa exponent,
so these powers are unchanged by the abscissa displacement. -/
theorem piCol_shiftX_column (ρ : YoungDiagram) (v : R) (i : ℕ) :
    piCol ρ (shiftX ρ v) (i, 0) = piCol ρ 0 (i, 0) := by
  induction i with
  | zero => simp [piCol, cellMat]
  | succ i ih =>
    have he (z : ChartVar ρ → R) : piCol ρ z (i+1, 0) =
        mulMat ρ z .y *ᵥ piCol ρ z (i, 0) := by
      simp [piCol, cellMat, pow_succ', Matrix.mulVec_mulVec]
    rw [he, he, ih]
    by_cases hi : (i,0) ∈ ρ.cells
    · let c : Cell ρ := ⟨(i,0),hi⟩
      rw [show piCol ρ (0 : ChartVar ρ → R) (i,0) = Pi.single c 1 from piCol_mem ρ _ c,
        Matrix.mulVec_single_one, Matrix.mulVec_single_one]
      ext b
      simp only [Matrix.col_apply, mulMat]
      split <;> simp [shiftX, c, step]
      rfl
    · have hz : piCol ρ (0 : ChartVar ρ → R) (i,0) = 0 := by
        rw [ChartNum.piCol_zero]
        funext c
        have hn : c.val ≠ (i,0) := by rintro he; exact hi (he ▸ c.property)
        simp [ChartNum.eAt, hn]
      rw [hz, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- The normal form of a padded row's initial monomial remains zero. -/
theorem piCol_shiftX_padded (ρ : YoungDiagram) (v : R) (i : ℕ) (hi : ρ.rowLen i = 0) :
    piCol ρ (shiftX ρ v) (i, 0) = 0 := by
  rw [piCol_shiftX_column, ChartNum.piCol_zero]
  funext c
  have hne : c.1 ≠ (i, 0) := by
    intro h
    have hc := c.property
    rw [h, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hi] at hc
    exact (Nat.lt_irrefl 0) hc
  simp [ChartNum.eAt, hne]

/-- On a nonempty row the first excluded monomial reduces to the last
standard monomial times the diagonal translation entry. -/
theorem piCol_shiftX_succ (ρ : YoungDiagram) (v : R) (i d : ℕ)
    (hi : ρ.rowLen i = d + 1) (c : Cell ρ) (hc : c.1 = (i, d)) (b : Cell ρ) :
    piCol ρ (shiftX ρ v) (i, d + 1) b = if b = c then (d + 1) • v else 0 := by
  have hstep : step .x c.1 ∉ ρ.cells := by
    rw [hc, step, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hi]
    exact Nat.lt_irrefl _
  have he : piCol ρ (shiftX ρ v) (i, d + 1) =
      mulMat ρ (shiftX ρ v) .x *ᵥ piCol ρ (shiftX ρ v) c.1 := by
    rw [hc]
    simp only [piCol, cellMat, pow_succ', mul_assoc, Matrix.mulVec_mulVec]
  rw [he, piCol_mem, Matrix.mulVec_single_one, Matrix.col_apply, mulMat, dif_pos hstep]
  simp [shiftX, step, Subtype.ext_iff, hc, Prod.ext_iff]

/-- When `v² = 0`, the translate of a positive power has just the leading
term and the first correction. -/
theorem shifted_power (v : R) (hv : v ^ 2 = 0) (d : ℕ) :
    (X - C v) ^ (d + 1) = X ^ (d + 1) - monomial d ((d + 1) • v) := by
  have h : (C v) ^ 2 = 0 := by rw [← map_pow, hv, map_zero]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ _ (d + 1), ih, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      succ_nsmul v (d + 1), map_add, _root_.map_nsmul, nsmul_eq_mul]
    rw [pow_succ X (d + 1), pow_succ X d]
    linear_combination ((d + 1 : ℕ) : R[X]) * X ^ d * h

/-- Over the dual numbers, the lifted row relation specializes exactly
to the translated monic relation times the ordinate power. -/
theorem rowRelation_shiftX (ρ : YoungDiagram) (v : R) (hv : v ^ 2 = 0) (i : ℕ) :
    rowRelation ρ (shiftX ρ v) i = monomial i ((X - C v) ^ ρ.rowLen i) := by
  unfold rowRelation
  cases hi : ρ.rowLen i with
  | zero => simp [piCol_shiftX_padded ρ v i hi]
  | succ d =>
    have hc : (i, d) ∈ ρ.cells := by
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hi]
      exact Nat.lt_succ_self _
    let c : Cell ρ := ⟨(i, d), hc⟩
    rw [shifted_power v hv, monomial_sub, sum_eq_single c]
    · rw [piCol_shiftX_succ ρ v i d hi c rfl c, if_pos rfl]
    · intro b _ hb
      rw [piCol_shiftX_succ ρ v i d hi c rfl b, if_neg hb, monomial_zero_right,
        monomial_zero_right]
    · simp

/-- The chart lift has the specialization required by the ordered tuple
test at any infinitesimal translation of the input. -/
theorem isTranslatedRow_rowRelation (φ : R →+* S) (z : ChartVar ρ → R) (v : S)
    (hv : v ^ 2 = 0) (hz : φ ∘ z = shiftX ρ v) (i : ℕ) :
    IsTranslatedRow φ v i (ρ.rowLen i) (rowRelation ρ z i) := by
  rw [IsTranslatedRow, map_rowRelation, hz, rowRelation_shiftX ρ v hv]

end UnionCorr.StanleySmooth.Horn
