import StanleyConj.DolegaRowsShifts
import StanleyConj.UnionOrderedChartTorus

/-!
# The torus action on the moving family

The plane torus acts on the family (2) of `notes/macdonald_cumulants/schur_positivity.md` if the
shifts are given the weight of the horizontal coordinate. This file proves that every chart
coordinate of the family is homogeneous of the weight prescribed on the chart, so the classifying
map commutes with the two torus actions. This is a step towards a Lean proof of
`Dolega.Moving.EndpointGradings`, and the main theorem does not depend on it.
-/

noncomputable section

namespace Dolega.Rows

open MvPolynomial UnionCorr UnionCorr.Window.AidealAux

variable {ι σ : Type*} (lam : ι → YoungDiagram) (B : Finset ι)

/-- Rescaling the plane sends the generator of each row to a unit times the generator with rescaled
shifts. -/
theorem scaleP_generator (u : ι → ℂ) (a b : ℂˣ) (k : ℕ) :
    scaleP ![(a : ℂ)⁻¹, (b : ℂ)⁻¹] (generator lam B u k) =
      C ((a : ℂ)⁻¹ ^ (rowSum lam B).rowLen k * (b : ℂ)⁻¹ ^ k) *
        generator lam B (fun i => (a : ℂ) * u i) k := by
  have hx (i : ι) : C (σ := Fin 2) (a : ℂ)⁻¹ * X 0 - C (u i) =
      C (a : ℂ)⁻¹ * (X 0 - C ((a : ℂ) * u i)) := by
    rw [mul_sub, ← map_mul, inv_mul_cancel_left₀ a.ne_zero]
  simp only [scaleP, generator, map_mul, map_prod, map_pow, map_sub, aeval_X, aeval_C,
    algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hx, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, rowLen_rowSum]
  ring

/-- Rescaling the plane sends the ideal (2) to the ideal with rescaled shifts, also where shifts
coincide. -/
theorem map_scaleP_movingIdeal (u : ι → ℂ) (a b : ℂˣ) :
    Ideal.map (scaleP ![(a : ℂ)⁻¹, (b : ℂ)⁻¹]) (movingIdeal lam B u) =
      movingIdeal lam B (fun i => (a : ℂ) * u i) := by
  rw [movingIdeal, Ideal.map_span, ← Set.range_comp, movingIdeal]
  apply le_antisymm
  · rw [Ideal.span_le, Set.range_subset_iff]
    intro k
    rw [Function.comp_apply, scaleP_generator]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  · rw [Ideal.span_le, Set.range_subset_iff]
    intro k
    have hu : IsUnit (C (σ := Fin 2)
        ((a : ℂ)⁻¹ ^ (rowSum lam B).rowLen k * (b : ℂ)⁻¹ ^ k)) :=
      IsUnit.map C (isUnit_iff_ne_zero.mpr (by simp [a.ne_zero, b.ne_zero]))
    apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
    rw [← scaleP_generator]
    exact Ideal.subset_span ⟨k, rfl⟩

/-- If the shifts are scaled with the weight (1,0), each chart coordinate is scaled with its weight
on the chart. -/
theorem coordinates_torusAct (u : ι → ℂ) (τ : TBasis → ℂˣ) :
    coordinates lam B (torusAct (fun _ => dirWt .x) τ u) =
      torusAct (chartWt (rowSum lam B)) τ (coordinates lam B u) := by
  apply (chart_of_monomialBasis _ _
    (monomialBasisOf lam B (torusAct (fun _ => dirWt .x) τ u))).unique
  · exact ⟨isChartPoint _ _ _, pointIdeal_coordinates _ _ _⟩
  · refine ⟨LinCone.isChartPoint_torusAct _ τ (isChartPoint lam B u), ?_⟩
    rw [LinCone.pointIdeal_torusAct, pointIdeal_coordinates, map_scaleP_movingIdeal]
    rfl

/-- A polynomial on which the torus acts by a single character is homogeneous of that weight. The
proof compares nonzero coefficients and uses that different weights give different characters. -/
private theorem homogeneous_of_scale (w : σ → TBasis →₀ ℤ)
    (p : MvPolynomial σ ℂ) (m : TBasis →₀ ℤ)
    (h : ∀ τ, chartWeightScale w τ p = (chiU m τ : ℂ) • p) :
    IsWeightedHomogeneous w p m := by
  classical
  intro d hd
  apply chiHom_injective
  apply MonoidHom.ext
  intro τ
  have hcoeff (q : MvPolynomial σ ℂ) : coeff d (chartWeightScale w τ q) =
      (chiU (Finsupp.weight w d) τ : ℂ) * coeff d q := by
    induction q using MvPolynomial.induction_on' with
    | monomial e c =>
      rw [chartWeightScale_homogeneous w τ (isWeightedHomogeneous_monomial w e c rfl),
        coeff_smul, smul_eq_mul, coeff_monomial]
      split
      · subst e
        rfl
      · simp
    | add f g hf hg => rw [map_add, coeff_add, coeff_add, hf, hg, mul_add]
  apply mul_right_cancel₀ hd
  change (chiU (Finsupp.weight w d) τ : ℂ) * coeff d p = (chiU m τ : ℂ) * coeff d p
  rw [← hcoeff, h, coeff_smul, smul_eq_mul]

/-- If the shifts are homogeneous of the weight of x, the chart coordinates are homogeneous of the
weights of the chart variables. -/
theorem coordinates_homogeneous (w : σ → TBasis →₀ ℤ) (u : ι → MvPolynomial σ ℂ)
    (hu : ∀ i, IsWeightedHomogeneous w (u i) (dirWt .x))
    (v : ChartVar (rowSum lam B)) :
    IsWeightedHomogeneous w (coordinates lam B u v) (chartWt (rowSum lam B) v) := by
  apply homogeneous_of_scale
  intro τ
  apply MvPolynomial.funext
  intro z
  have he : (aeval z).comp (chartWeightScale w τ) = aeval (torusAct w τ z) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [chartWeightScale, torusAct]
  have hu' : eval (torusAct w τ z) ∘ u = torusAct (fun _ => dirWt .x) τ (eval z ∘ u) := by
    funext i
    exact WGA.ChartNum.eval_torusAct_of_hom w τ z (hu i)
  change (aeval z) (chartWeightScale w τ _) = (aeval z) _
  rw [← AlgHom.comp_apply, he, map_smul, aeval_eq_eval, aeval_eq_eval]
  change (eval (torusAct w τ z) ∘ coordinates lam B u) v =
    (chiU (chartWt (rowSum lam B) v) τ : ℂ) • (eval z ∘ coordinates lam B u) v
  rw [map_coordinates, hu', coordinates_torusAct, map_coordinates]
  rfl

/-- Every shift is homogeneous of the weight of x. -/
theorem shift_homogeneous {d : ℕ} (i : Fin (d + 1)) :
    IsWeightedHomogeneous (fun _ => dirWt .x) (shift d i) (dirWt .x) := by
  cases i using Fin.cases
  · rw [shift_zero]
    exact isWeightedHomogeneous_zero ℂ _ _
  · rw [shift_succ]
    exact isWeightedHomogeneous_X ℂ (fun _ => dirWt .x) _

/-- The classifying map commutes with the torus actions on the chart and on the ring of shifts. -/
theorem scale_chartMap {d : ℕ} (shapes : Fin (d + 1) → YoungDiagram)
    (D : Finset (Fin (d + 1))) (τ : TBasis → ℂˣ) (v : ChartVar (rowSum shapes D)) :
    chartWeightScale (fun _ => dirWt .x) τ
      (chartMap shapes D (shift d) (Ideal.Quotient.mk _ (X v))) =
      (chiU (chartWt (rowSum shapes D) v) τ : ℂ) •
        chartMap shapes D (shift d) (Ideal.Quotient.mk _ (X v)) := by
  rw [chartMap_coordinate]
  exact chartWeightScale_homogeneous _ τ
    (coordinates_homogeneous shapes D _ _ shift_homogeneous v)

/-- At the origin of the base, the classifying map is the library's monomial chart point. -/
theorem chartMap_origin {d : ℕ} (shapes : Fin (d + 1) → YoungDiagram)
    (D : Finset (Fin (d + 1))) :
    (aeval (0 : Fin d → ℂ)).comp (chartMap shapes D (shift d)) =
      Isospectral.monomialChartPoint (rowSum shapes D) := by
  have h : (aeval (0 : Fin d → ℂ)) ∘ shift d = 0 := by
    funext i
    cases i using Fin.cases <;> simp
  rw [comp_chartMap, h]
  exact chartMap_zero shapes D _

end Dolega.Rows
