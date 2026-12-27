import StanleyConj.UnionChartDensity
import StanleyConj.UnionChartFamily

/-!
# Border coordinates on the open set of a monomial basis

For the plane chart of Codex, `bdd_hook_germ.md` at `52e4bc7`, §2, we
need the polynomial numerators of the change to the original-plane
monomial basis. We use the monomial orbit matrix of `UnionChartDensity`
and subtract the constant shifts before multiplying by the adjugate.
This gives the border numerators with zero interior columns and works
under arbitrary base change with invertible orbit determinant.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal.Orbit

open UnionCorr UnionCorr.Isospectral

variable {R T : Type*} [CommRing R] [CommRing T] {μ : YoungDiagram}
variable (A B : Matrix (Cell μ) (Cell μ) R) (o : Cell μ)

/-- The direction matrix of an ordered pair. -/
def coord : Dir → Matrix (Cell μ) (Cell μ) R
  | .x => A
  | .y => B

/-- Original-plane monomials applied to the vector at the chosen cell. -/
def frame := monomialOrbitMatrix A B (Pi.single o 1)

/-- Each column of the frame is the indicated monomial column. -/
theorem frame_apply (i c : Cell μ) :
    frame A B o i c = (A ^ c.val.2 * B ^ c.val.1) i o := by
  simp [frame, monomialOrbitMatrix, Matrix.mulVec_single, Matrix.col, -Matrix.transpose_mul, -Matrix.transpose_pow]

/-- The error in intertwining the constant shift with a direction matrix.
It vanishes on every interior column for a commuting pair. -/
def residual (d : Dir) :=
  coord A B d * frame A B o - frame A B o * mulMat μ (0 : ChartVar μ → R) d

/-- Adjugate times the error, equal on the border to the numerator of
the matrix in monomial coordinates. -/
def numeratorMat (d : Dir) := (frame A B o).adjugate * residual A B o d

/-- Border entries of the polynomial numerator matrices. -/
def numerator (c : ChartVar μ) := numeratorMat A B o c.val.1 c.val.2.1 c.val.2.2

/-- On an interior column the next monomial is another column of the
frame, without any hypothesis on the determinant. -/
theorem residual_interior (h : Commute A B) (d : Dir) (i c : Cell μ)
    (hc : step d c.val ∈ μ.cells) : residual A B o d i c = 0 := by
  let s : Cell μ := ⟨step d c.val, hc⟩
  have he : coord A B d * (A ^ c.val.2 * B ^ c.val.1) = A ^ s.val.2 * B ^ s.val.1 := by
    cases d
    · change A * (A ^ c.val.2 * B ^ c.val.1) = A ^ (c.val.2+1) * B ^ c.val.1
      rw [pow_succ', mul_assoc]
    · change B * (A ^ c.val.2 * B ^ c.val.1) = A ^ c.val.2 * B ^ (c.val.1+1)
      rw [← mul_assoc, (h.pow_left _).symm.eq, mul_assoc, pow_succ']
  have hm (k : Cell μ) : mulMat μ (0 : ChartVar μ → R) d k c =
      if k = s then 1 else 0 := by
    simp [mulMat, hc, Subtype.ext_iff, s]
  rw [residual, Matrix.sub_apply, sub_eq_zero, Matrix.mul_apply, Matrix.mul_apply]
  simp only [hm, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, frame_apply]
  rw [← he]
  exact Matrix.mul_apply.symm

/-- There are no interior entries in the numerator matrices. -/
theorem numeratorMat_interior (h : Commute A B) (d : Dir) (i c : Cell μ)
    (hc : step d c.val ∈ μ.cells) : numeratorMat A B o d i c = 0 := by
  simp only [numeratorMat, Matrix.mul_apply, residual_interior A B o h d _ c hc,
    mul_zero, Finset.sum_const_zero]

variable (ρ : R →+* T)

/-- The chart functions have common denominator the determinant of the
frame. We use these functions where that determinant is a unit. -/
def coords : ChartVar μ → T :=
  Ring.inverse (ρ (frame A B o).det) • (ρ ∘ numerator A B o)

/-- Dividing the border numerators by the determinant gives exactly
the multiplication matrices in the monomial frame over the target ring. -/
theorem mulMat_coords (h : Commute A B) (hu : IsUnit (ρ (frame A B o).det)) (d : Dir) :
    mulMat μ (coords A B o ρ) d = (ρ.mapMatrix (frame A B o))⁻¹ *
      (ρ.mapMatrix (coord A B d) * ρ.mapMatrix (frame A B o)) := by
  rw [RingHom.map_det] at hu
  have hs : ρ.mapMatrix (mulMat μ (0 : ChartVar μ → R) d) =
      mulMat μ (0 : ChartVar μ → T) d := by
    rw [UnionCorr.map_mulMat]
    congr 1
    funext k
    simp
  have hn : mulMat μ (coords A B o ρ) d = mulMat μ (0 : ChartVar μ → T) d +
      Ring.inverse (ρ (frame A B o).det) • ρ.mapMatrix (numeratorMat A B o d) := by
    ext i c
    by_cases hc : step d c.val ∈ μ.cells
    · simp [mulMat, hc, RingHom.mapMatrix_apply, numeratorMat_interior A B o h d i c hc]
    · rw [mulMat, dite_eq_left hc, Matrix.add_apply, mulMat, dite_eq_left hc]
      change _ = (0 : T) + _
      rw [zero_add]
      rfl
  rw [hn, numeratorMat, map_mul, RingHom.map_adjugate, residual, map_sub, map_mul,
    map_mul, hs, RingHom.map_det, ← Matrix.smul_mul, ← Matrix.inv_def,
    mul_sub, Matrix.nonsing_inv_mul_cancel_left _ _ hu, add_sub_cancel]

/-- On the principal open of the frame determinant the border fractions
give a point of the Hilbert chart, over any target ring. -/
theorem coords_isChartPoint (h : Commute A B) (hu : IsUnit (ρ (frame A B o).det)) :
    IsChartPoint μ (coords A B o ρ) := by
  unfold IsChartPoint
  rw [mulMat_coords A B o ρ h hu, mulMat_coords A B o ρ h hu]
  rw [RingHom.map_det] at hu
  simp only [coord, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  rw [← Matrix.mul_assoc (ρ.mapMatrix A), ← Matrix.mul_assoc (ρ.mapMatrix B),
    (h.map ρ.mapMatrix).eq]

end SymFun.HookRibbon.Nodal.Orbit
