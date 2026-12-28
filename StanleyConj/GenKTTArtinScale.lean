import StanleyConj.GenKTTJoinPoint
import StanleyConj.GenKTTConormalWeight

/-!
# Horizontal dilation of disjoint chart families

Horizontal scaling by a complex unit `c` multiplies each chart coordinate by `c` to the power of
its horizontal weight. The ideal of the scaled family is the inverse image of the original ideal
under the substitution `x ↦ c x`, `y ↦ y` of the plane. This module proves over any commutative
ℂ-algebra that horizontal scaling preserves disjoint unions of families, as equalities of ideals
over the whole base. `GenKTTDisjointHorizontal.lean` uses this to make the product decomposition
at disjoint supports compatible with horizontal scaling, as in §6 of
`notes/geometric_ktt/horn_separation.md`.
-/

noncomputable section
namespace UnionCorr.KTT

open MvPolynomial ChartBasis StanleySmooth

variable {R : Type} [CommRing R] [Algebra ℂ R] {ρ σ τ : YoungDiagram}

/-- The horizontal scaling of a chart family `z` by the unit `c`. The coordinate `i` is
multiplied by `c` to the power of its horizontal weight. -/
def horizontalChart (c : ℂˣ) (z : ChartVar ρ → R) (i : ChartVar ρ) : R :=
  algebraMap ℂ R (↑(c ^ (chartWt ρ i .e1)) : ℂ) * z i

variable (R) in
/-- The scalar of horizontal weight `k` in the coefficient algebra. -/
private def weightScalar (c : ℂˣ) (k : ℤ) : R :=
  algebraMap ℂ R (↑(c ^ k) : ℂ)

/-- Weight addition corresponds to multiplication over the base. -/
private theorem weightScalar_add (c : ℂˣ) (a b : ℤ) :
    weightScalar R c (a + b) = weightScalar R c a * weightScalar R c b := by
  simp only [weightScalar, zpow_add, Units.val_mul, map_mul]

variable (R) in
/-- Dilation acts diagonally on the prescribed monomial basis. -/
private def cellDiag (ρ : YoungDiagram) (c : ℂˣ) : Matrix (Cell ρ) (Cell ρ) R :=
  Matrix.diagonal fun b => weightScalar R c (cellWt b.val .e1)

/-- Every diagonal entry is the image of a complex unit. -/
private theorem isUnit_cellDiag (ρ : YoungDiagram) (c : ℂˣ) :
    IsUnit (cellDiag R ρ c) := by
  apply Matrix.isUnit_diagonal.mpr
  exact Pi.isUnit_iff.mpr fun b => (c ^ (cellWt b.val .e1)).isUnit.map (algebraMap ℂ R)

/-- Changing the monomial basis intertwines multiplication on the
dilated chart with multiplication by the corresponding scaled variable. -/
private theorem mulMat_horizontal (c : ℂˣ) (z : ChartVar ρ → R) (d : Dir) :
    cellDiag R ρ c * mulMat ρ (horizontalChart c z) d =
      (weightScalar R c (dirWt d .e1) • mulMat ρ z d) * cellDiag R ρ c := by
  ext b a
  simp only [cellDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  unfold mulMat
  by_cases h : step d a.val ∉ ρ.cells
  · rw [dite_eq_left h, dite_eq_left h]
    let i : ChartVar ρ := ⟨(d, b, a), h⟩
    have hw : cellWt b.val .e1 + chartWt ρ i .e1 = dirWt d .e1 + cellWt a.val .e1 := by
      simp only [i, chartWt, Finsupp.sub_apply, Finsupp.add_apply]
      abel
    change weightScalar R c (cellWt b.val .e1) * (weightScalar R c (chartWt ρ i .e1) * z i) = _
    rw [← mul_assoc, ← weightScalar_add, hw, weightScalar_add]
    exact mul_right_comm _ _ _
  · rw [dite_eq_right h, dite_eq_right h]
    split
    · rename_i he
      rw [he, UnionCorr.cellWt_step, Finsupp.add_apply, weightScalar_add, mul_one, mul_one]
    · simp

/-- Horizontal scaling preserves the chart equations. The two multiplication matrices of the
scaled family commute if those of `z` do. -/
theorem isChartPoint_horizontal {z : ChartVar ρ → R} (hz : IsChartPoint ρ z) (c : ℂˣ) :
    IsChartPoint ρ (horizontalChart c z) := by
  unfold IsChartPoint at hz ⊢
  apply (isUnit_cellDiag (R := R) ρ c).mul_left_cancel
  have h (d e : Dir) :
      cellDiag R ρ c * (mulMat ρ (horizontalChart c z) d * mulMat ρ (horizontalChart c z) e) =
        ((weightScalar R c (dirWt d .e1) * weightScalar R c (dirWt e .e1)) •
          (mulMat ρ z d * mulMat ρ z e)) * cellDiag R ρ c := by
    rw [← mul_assoc, mulMat_horizontal, mul_assoc, mulMat_horizontal, ← mul_assoc,
      smul_mul_smul_comm]
  rw [h, h, hz, mul_comm (weightScalar R c (dirWt .x .e1))]

variable (R) in
/-- Substitution by `c x` and `y` in the plane polynomial algebra. -/
private def planeHorizontal (c : ℂˣ) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval fun i => C (weightScalar R c (dirWt (if i = 0 then .x else .y) .e1)) * X i

/-- The inverse substitution uses the inverse complex unit. -/
private theorem planeHorizontal_inv (c : ℂˣ) (f : MvPolynomial (Fin 2) R) :
    planeHorizontal R c (planeHorizontal R c⁻¹ f) = f := by
  have he : (planeHorizontal R c).comp (planeHorizontal R c⁻¹) =
      AlgHom.id R (MvPolynomial (Fin 2) R) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [planeHorizontal, AlgHom.comp_apply, aeval_X, map_mul, aeval_C, algebraMap_eq,
      AlgHom.id_apply, weightScalar, inv_zpow]
    rw [← mul_assoc, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one, one_mul]
  exact DFunLike.congr_fun he f

/-- Evaluation of any plane polynomial on the scaled chart is conjugate
to evaluation after the plane substitution on the original chart. -/
private theorem ev_horizontal {z : ChartVar ρ → R} (hz : IsChartPoint ρ z) (c : ℂˣ)
    (f : MvPolynomial (Fin 2) R) :
    cellDiag R ρ c * ev (isChartPoint_horizontal hz c) f =
      ev hz (planeHorizontal R c f) * cellDiag R ρ c := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [planeHorizontal, aeval_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    exact (Algebra.commutes a _).symm
  | add f g hf hg =>
    rw [map_add, map_add, map_add, mul_add, hf, hg, add_mul]
  | mul_X f i hf =>
    have hX : cellDiag R ρ c * ev (isChartPoint_horizontal hz c) (X i) =
        ev hz (planeHorizontal R c (X i)) * cellDiag R ρ c := by
      rw [planeHorizontal, aeval_X, C_mul', map_smul]
      have hd (d : Dir) : cellDiag R ρ c * ev (isChartPoint_horizontal hz c) (dirVar d) =
          (weightScalar R c (dirWt d .e1) • ev hz (dirVar d)) * cellDiag R ρ c := by
        rw [ev_dirVar, ev_dirVar, mulMat_horizontal]
      fin_cases i
      · exact hd .x
      · exact hd .y
    rw [map_mul, map_mul, map_mul, ← mul_assoc, hf, mul_assoc, hX, ← mul_assoc]

/-- The ideal of the scaled family is the inverse image of the original ideal under the
horizontal substitution, as an equality of ideals of `R[x, y]`. -/
private theorem pointIdeal_horizontal {z : ChartVar ρ → R} (hz : IsChartPoint ρ z) (c : ℂˣ) :
    pointIdeal ρ (horizontalChart c z) = Ideal.comap (planeHorizontal R c) (pointIdeal ρ z) := by
  rw [pointIdeal_eq_ker (isChartPoint_horizontal hz c), pointIdeal_eq_ker hz]
  ext f
  have hu := isUnit_cellDiag (R := R) ρ c
  rw [RingHom.mem_ker, Ideal.mem_comap, RingHom.mem_ker, ← hu.mul_right_eq_zero,
    ev_horizontal, hu.mul_left_eq_zero]

/-- If a family `z` over a commutative ℂ-algebra is the disjoint union of `x` and `y`, then the
family `z` scaled by `c` is the disjoint union of `x` and `y` scaled by `c`. -/
theorem joined_horizontal {x : ChartVar ρ → R} {y : ChartVar σ → R} {z : ChartVar τ → R}
    (h : Honeycomb.Joined x y z) (c : ℂˣ) :
    Honeycomb.Joined (horizontalChart c x) (horizontalChart c y) (horizontalChart c z) := by
  refine ⟨isChartPoint_horizontal h.left c, isChartPoint_horizontal h.right c,
    isChartPoint_horizontal h.output c, ?_, ?_⟩
  · rw [pointIdeal_horizontal h.left, pointIdeal_horizontal h.right]
    obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp h.disjoint
    refine Ideal.isCoprime_iff_exists.mpr
      ⟨planeHorizontal R c⁻¹ a, ?_, planeHorizontal R c⁻¹ b, ?_, ?_⟩
    · rwa [Ideal.mem_comap, planeHorizontal_inv]
    · rwa [Ideal.mem_comap, planeHorizontal_inv]
    · rw [← map_add, hab, map_one]
  · rw [pointIdeal_horizontal h.output, pointIdeal_horizontal h.left,
      pointIdeal_horizontal h.right, h.ideal, Ideal.comap_inf]

/-- Scaling two child families and their parent family by the same `c`, with the horizontal
weights of each triple, preserves the disjoint unions in all three diagrams. -/
theorem joinedTriple_horizontal {A B T : Triple} {x : A.V → R} {y : B.V → R} {z : T.V → R}
    (h : Honeycomb.JoinedTriple A.honey B.honey T.honey x y z) (c : ℂˣ) :
    Honeycomb.JoinedTriple A.honey B.honey T.honey
      (fun i => algebraMap ℂ R (↑(c ^ A.horizontal i) : ℂ) * x i)
      (fun i => algebraMap ℂ R (↑(c ^ B.horizontal i) : ℂ) * y i)
      (fun i => algebraMap ℂ R (↑(c ^ T.horizontal i) : ℂ) * z i) :=
  ⟨joined_horizontal h.h₁ c, joined_horizontal h.h₂ c, joined_horizontal h.h₃ c⟩

end UnionCorr.KTT
