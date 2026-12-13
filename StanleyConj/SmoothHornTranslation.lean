import StanleyConj.SmoothHornTangent
import StanleyConj.SmoothTangentCriterion

/-!
# Relative translation and the trace pairing

For §3, Lemma 4 of `notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026), we
check the vector used in the Horn obstruction on the actual chart tangent
space. Translating the x matrix by a scalar requires changing back to
the prescribed monomial basis. Its infinitesimal change contributes a
commutator to each multiplication matrix.
-/

noncomputable section
namespace UnionCorr.StanleySmooth.Horn
open WGA Matrix KTT

variable {ρ μ ν lam : YoungDiagram}

/-- Differentiating the monomial basis in the abscissa lowers each
positive exponent by one and multiplies by the exponent and the speed. -/
def lowering (ρ : YoungDiagram) (v : ℂ) : Matrix (Cell ρ) (Cell ρ) ℂ :=
  Matrix.of fun b c => if b.val + (0,1) = c.val then c.val.2 • v else 0

/-- Lowering first and then multiplying by the coordinate gives the
original abscissa exponent on the predecessor of the stepped monomial. -/
theorem mat0_lowering (d : Dir) (v : ℂ) (b c : Cell ρ) :
    (mat0 ρ d * lowering ρ v) b c =
      if b.val + (0,1) = step d c.val then c.val.2 • v else 0 := by
  rw [Matrix.mul_apply]
  by_cases hz : c.val.2 = 0
  · simp [lowering, hz]
  let a : Cell ρ := ⟨(c.val.1,c.val.2-1), ρ.up_left_mem le_rfl (Nat.sub_le _ _) c.property⟩
  have ha : a.val + (0,1) = c.val := by
    simp [a, Prod.ext_iff]
    omega
  rw [Finset.sum_eq_single a]
  · have he : b.val = step d a.val ↔ b.val + (0,1) = step d c.val := by
      rw [← ha]
      cases d <;> simp [step, Prod.ext_iff]
    simp only [mat0_apply, he, lowering, of_apply, if_pos ha]
    split <;> simp
  · intro i _ hi
    have he : i.val + (0,1) ≠ c.val :=
      fun h => hi (Subtype.ext (add_right_cancel (h.trans ha.symm)))
    simp [lowering, he]
  · simp

/-- In the abscissa direction the change of basis adds a commutator
to the scalar shift. On each interior column the two terms cancel. -/
theorem tanMat_shiftX_x (ρ : YoungDiagram) (v : ℂ) :
    tanMat ρ .x (shiftX ρ v) = v • (1 : Matrix (Cell ρ) (Cell ρ) ℂ) +
      (mat0 ρ .x * lowering ρ v - lowering ρ v * mat0 ρ .x) := by
  ext b c
  have he : b.val + (0,1) = step .x c.val ↔ b = c := by
    rw [Tangent.step_x, add_left_inj, Subtype.ext_iff]
  rw [WGA.tanMat_apply, Matrix.add_apply, Matrix.sub_apply, mat0_lowering,
    mul_mat0_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases h : step .x c.val ∈ ρ.cells <;> by_cases hbc : b = c <;>
    simp only [h, not_true_eq_false, not_false_eq_true, dite_true, dite_false,
      shiftX, lowering, of_apply, he, hbc, if_false, if_true] <;>
    simp [step, Prod.ext_iff, add_mul]
  all_goals ring

/-- In the ordinate direction the entire variation is the commutator.
Its border entries can be nonzero where consecutive rows shorten. -/
theorem tanMat_shiftX_y (ρ : YoungDiagram) (v : ℂ) :
    tanMat ρ .y (shiftX ρ v) =
      mat0 ρ .y * lowering ρ v - lowering ρ v * mat0 ρ .y := by
  ext b c
  rw [WGA.tanMat_apply, Matrix.sub_apply, mat0_lowering, mul_mat0_apply]
  by_cases h : step .y c.val ∈ ρ.cells <;> simp only [h, not_true_eq_false, not_false_eq_true, dite_true, dite_false,
    shiftX, lowering, of_apply] <;> simp [step]

/-- Translation satisfies the linearized commuting equation in the
monomial chart. This verifies the Hilbert tangent constraint separately
from the stronger union tangent constraint. -/
theorem shiftX_mem (ρ : YoungDiagram) (v : ℂ) : shiftX ρ v ∈ tanSpace ρ := by
  rw [tanSpace, LinearMap.mem_ker, Tangent.delta_eq, tanMat_shiftX_x, tanMat_shiftX_y]
  have hh := Tangent.dAll_sub_comm (μ := ρ) (v • 1) 0 (-lowering ρ v)
  have hneg (A B : Matrix (Cell ρ) (Cell ρ) ℂ) : -A - -B = -(A-B) := by abel
  simp only [← Tangent.mat0_x, ← Tangent.mat0_y, Matrix.neg_mul, Matrix.mul_neg,
    hneg, sub_neg_eq_add, zero_add] at hh
  rw [hh, Tangent.dAll_apply]
  simp

/-- Pairing infinitesimal translation with a chart tangent gives the
speed times the infinitesimal trace of the ordinate. The commutator
terms vanish by the trace identity on the commuting locus. -/
theorem symp_shiftX (v : ℂ) {z : ChartVar ρ → ℂ} (hz : z ∈ tanSpace ρ) :
    symp ρ (shiftX ρ v) z = v * trace (tanMat ρ .y z) := by
  rw [symp, tanMat_shiftX_x, tanMat_shiftX_y]
  have he := SmoothLag.trace_gauge (mat0 ρ .x) (mat0 ρ .y) (lowering ρ v) 0
    (v • 1) 0 (tanMat ρ .x z) (tanMat ρ .y z) (mat0_comm ρ) (by simp) hz
  simpa using he

/-- The relative translation used by the Horn test belongs to the product
of the three Hilbert scheme tangent spaces, with output component zero. -/
theorem relativeX_mem (μ ν lam : YoungDiagram) (a b : ℕ) :
    relativeX μ ν lam a b ∈ vT μ ν lam :=
  mem_vT.mpr ⟨shiftX_mem μ _, shiftX_mem ν _, (tanSpace lam).zero_mem⟩

/-- The linear function of the three chart vectors arising from the
difference of weighted input traces of multiplication by y. -/
def relativeTrace (μ ν lam : YoungDiagram) (z : TVar μ ν lam → ℂ) : ℂ :=
  (ν.size : ℂ) * trace (tanMat μ .y (comp1 z)) -
    (μ.size : ℂ) * trace (tanMat ν .y (comp2 z))

/-- The contraction of the product form with relative translation is
the differential of the weighted difference of ordinate traces. -/
theorem symp_relativeX {z : TVar μ ν lam → ℂ} (hz : z ∈ vT μ ν lam) :
    sympT μ ν lam (relativeX μ ν lam μ.size ν.size) z = relativeTrace μ ν lam z := by
  obtain ⟨h₁,h₂,-⟩ := mem_vT.mp hz
  change symp μ (shiftX μ (ν.size • (1 : ℂ))) (comp1 z) +
    symp ν (shiftX ν (-(μ.size • (1 : ℂ)))) (comp2 z) - symp lam 0 (comp3 z) = _
  rw [symp_shiftX _ h₁, symp_shiftX _ h₂, symp, relativeTrace]
  simp [sub_eq_add_neg]

end UnionCorr.StanleySmooth.Horn
