import StanleyConj.HookRibbonNodalOrbit
import StanleyConj.HookRibbonNodalTangent

/-!
# The chart fractions and their Jacobian at the monomial point

For the plane chart in Codex, `bdd_hook_germ.md` at `52e4bc7`, §2, the
common denominator is 1 at the parameter origin and the numerators
vanish there. We identify the derivative of each numerator with the
corresponding entry of the chart differential. The calculation applies
to any commuting family through a monomial matrix pair.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open UnionCorr UnionCorr.WGA UnionCorr.WGA.Tangent
open MvPolynomial (eval)

namespace Orbit

variable {σ : Type} [Fintype σ] {μ : YoungDiagram}
variable (A B : Family σ (Cell μ)) (o : Cell μ)
variable (ho : o.val = (0,0)) (ha : atZero A = mat0 μ .x) (hb : atZero B = mat0 μ .y)
include ho ha hb

omit [Fintype σ] in
/-- At the monomial point the frame based at the corner is the identity. -/
theorem frame_zero : atZero (frame A B o) = 1 := by
  ext i c
  rw [atZero_apply, frame_apply, ← atZero_apply, map_mul, map_pow, map_pow, ha, hb,
    horizontal_power, vertical_power, sh_mul, Matrix.one_apply]
  have he : o.val + ((0, c.val.2) + (c.val.1, 0)) = c.val := by
    rw [ho, Prod.mk_add_mk, Prod.mk_add_mk, zero_add, add_zero, zero_add, zero_add]
  rw [sh, he]
  simp only [Subtype.ext_iff]

omit [Fintype σ] in
/-- The common denominator of the border coordinates has constant term 1. -/
theorem det_zero : eval 0 (frame A B o).det = 1 := by
  rw [RingHom.map_det]
  change (atZero (frame A B o)).det = 1
  rw [frame_zero A B o ho ha hb, Matrix.det_one]

omit ho ha hb in
/-- Constant interior shifts stay fixed under evaluation and have zero velocity. -/
theorem shift_constant (v : σ → ℂ) (d : Dir) :
    atZero (mulMat μ (0 : ChartVar μ → MvPolynomial σ ℂ) d) = mat0 μ d ∧
    velocity (mulMat μ (0 : ChartVar μ → MvPolynomial σ ℂ) d) v = 0 := by
  constructor
  · rw [atZero, UnionCorr.map_mulMat, mat0]
    congr 1
  · ext i c
    simp only [velocity, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, mulMat,
      Matrix.zero_apply]
    split
    · change derivAt (0 : σ → ℂ) 0 v = 0
      simp
    · split <;> simp [derivAt_apply]

omit ho [Fintype σ] in
/-- The two direction matrices specialize to the two constant shifts. -/
theorem coord_zero (d : Dir) : atZero (coord A B d) = mat0 μ d := by
  cases d
  · exact ha
  · exact hb

/-- The error in the frame equation vanishes at zero. -/
theorem residual_zero (d : Dir) : atZero (residual A B o d) = 0 := by
  rw [residual, map_sub, map_mul, map_mul, frame_zero A B o ho ha hb,
    coord_zero A B ha hb, (shift_constant (μ := μ) (0 : σ → ℂ) d).1, mul_one,
    one_mul, sub_self]

/-- The polynomial border coordinates have no constant terms. -/
theorem numerator_zero : eval 0 ∘ numerator A B o = 0 := by
  funext k
  rw [Function.comp_apply, numerator, ← atZero_apply, numeratorMat, map_mul,
    residual_zero A B o ho ha hb, mul_zero]
  rfl

omit ho ha hb in
/-- Matrix velocity is additive in the polynomial family. -/
theorem velocity_sub (v : σ → ℂ) : velocity (A-B) v = velocity A v - velocity B v := by
  ext i c
  simp [velocity]

/-- The derivative of each adjugate numerator equals the derivative
of the original matrix in the moving monomial basis. -/
theorem velocity_numeratorMat (v : σ → ℂ) (d : Dir) :
    velocity (numeratorMat A B o d) v =
      variation v (-velocity (frame A B o) v) (coord A B d) := by
  have hf := frame_zero A B o ho ha hb
  have hj : atZero (frame A B o).adjugate = 1 := by
    unfold atZero at hf ⊢
    rw [RingHom.map_adjugate, hf, Matrix.adjugate_one]
  obtain ⟨h₁, h₂⟩ := shift_constant (μ := μ) v d
  rw [numeratorMat, velocity_mul, residual_zero A B o ho ha hb, mul_zero, zero_add, hj,
    one_mul, residual, velocity_sub, velocity_mul, velocity_mul, hf, h₁, h₂, mul_one,
    mul_zero, add_zero, variation_apply, coord_zero A B ha hb, mul_neg, neg_mul]
  abel

omit ho ha hb in
/-- The Jacobian of the border numerators has the same entries as the
two matrix velocities on the border and zero entries elsewhere. -/
theorem tanMat_numerator (h : Commute A B) (v : σ → ℂ) (d : Dir) :
    tanMat μ d (fun k => derivAt 0 (numerator A B o k) v) =
      velocity (numeratorMat A B o d) v := by
  ext i c
  by_cases hc : step d c.val ∈ μ.cells
  · rw [tanMat_apply, dite_eq_right (not_not.mpr hc)]
    change 0 = derivAt 0 (numeratorMat A B o d i c) v
    rw [numeratorMat_interior A B o h d i c hc, map_zero]
    rfl
  · rw [tanMat_apply, dite_eq_left hc]
    rfl

/-- On the determinant open, the directional derivatives of the
border numerators give the actual chart velocities. The denominator
has value one and each numerator has value zero at the monomial point. -/
theorem numerator_derivative (h : Commute A B) (v : σ → ℂ)
    (z : tanSpace μ) (hz : Represents A B v z) :
    (fun k => derivAt 0 (numerator A B o k) v) = z.val := by
  let u := fun k => derivAt 0 (numerator A B o k) v
  let S := -velocity (frame A B o) v
  have hx : tanMat μ .x u = variation v S A :=
    (tanMat_numerator A B o h v .x).trans (velocity_numeratorMat A B o ho ha hb v .x)
  have hy : tanMat μ .y u = variation v S B :=
    (tanMat_numerator A B o h v .y).trans (velocity_numeratorMat A B o ho ha hb v .y)
  have hu : u ∈ tanSpace μ := by
    rw [tanSpace, LinearMap.mem_ker, delta_eq, hx, hy, dAll_apply, ← mat0_x, ← mat0_y]
    have e := congrArg (variation v S) h.eq
    rw [variation_mul, variation_mul, ha, hb] at e
    calc
      _ = (variation v S A * mat0 μ .y + mat0 μ .x * variation v S B) -
          (variation v S B * mat0 μ .x + mat0 μ .y * variation v S A) := by abel
      _ = 0 := sub_eq_zero.mpr e
  have h0 : (0,0) ∈ μ.cells := ho ▸ o.property
  have eq := Represents.unique h0 ha hb (z := ⟨u,hu⟩) ⟨S,hx,hy⟩ hz
  exact congrArg Subtype.val eq

end Orbit

variable (a b : ℕ)

/-- Common denominator of the hook chart in original-plane coordinates. -/
def chartDen := (Orbit.frame (planeX a b) (planeY a b) (cx b (Nat.zero_le a))).det

/-- Numerators of the hook chart in original-plane coordinates. -/
def chartNum := Orbit.numerator (planeX a b) (planeY a b) (cx b (Nat.zero_le a))

/-- The monomial open contains the parameter origin. -/
theorem chartDen_zero : eval 0 (chartDen a b) = 1 :=
  Orbit.det_zero (planeX a b) (planeY a b) (cx b (Nat.zero_le a)) rfl
    (atZero_planeX a b) (atZero_planeY a b)

/-- The origin maps to the monomial hook. -/
theorem chartNum_zero : eval 0 ∘ chartNum a b = 0 :=
  Orbit.numerator_zero (planeX a b) (planeY a b) (cx b (Nat.zero_le a)) rfl
    (atZero_planeX a b) (atZero_planeY a b)

/-- The explicit polynomial fractions solve the chart equations on
the principal open over every base receiving the parameter ring. -/
theorem chartFractions_isChartPoint {T : Type*} [CommRing T]
    (ρ : MvPolynomial (Param a b) ℂ →+* T) (hu : IsUnit (ρ (chartDen a b))) :
    IsChartPoint (hookShape a b) (Ring.inverse (ρ (chartDen a b)) • (ρ ∘ chartNum a b)) :=
  Orbit.coords_isChartPoint (planeX a b) (planeY a b) (cx b (Nat.zero_le a)) ρ
    ((generic a b).physical_commute (genericChanges a b)) hu

/-- The Jacobian at zero of the explicit hook chart numerators equals
the tangent-space isomorphism, entry by entry. -/
theorem chartNum_derivative (v : Param a b → ℂ) :
    (fun k => derivAt 0 (chartNum a b k) v) = (tanAtEquiv a b v).val :=
  Orbit.numerator_derivative (planeX a b) (planeY a b) (cx b (Nat.zero_le a)) rfl
    (atZero_planeX a b) (atZero_planeY a b)
    ((generic a b).physical_commute (genericChanges a b)) v
    (chartDerivative a b v) (chartDerivative_represents a b v)

end SymFun.HookRibbon.Nodal
