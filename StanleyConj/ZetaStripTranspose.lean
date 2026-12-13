import StanleyConj.ZetaStripBasis
import Mathlib.Data.ZMod.Basic

/-!
# Transposition and the two cosets of the block subgroup

In §§2–3 of `notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e, 12 December 2026)
simultaneous transpose exchanges the two general linear factors and
takes their inverse transposes. It fixes the pivot torus. We check the
formula and distinguish its coset by the action on matrix products.
-/

open Geo Matrix MvPolynomial
open scoped Matrix
namespace UnionCorr.StripCone
noncomputable section
open MonSymm
variable {n : ℕ}
local notation "I" => tangentConeIdeal (Yideal n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "GLY" => GL (YCoord n) ℂ

local notation "G" => (linSymm (tangentConeIdeal (Yideal n)))
local notation "D" => (blockGroup n)
local notation "GLN" => GL (Fin n) ℂ
local notation "V" => YCoord n → ℂ
local notation "Torus" => ℂˣ × ℂˣ


/-- Simultaneous transpose is a block symmetry. -/
theorem exists_transposeBlock (n : ℕ) :
    ∃ J : blockGroup n, ∀ z, onBlocks J z = Zeta.Group.trY z := by
  have hi : Function.Injective (transposeLinear n) :=
    Function.LeftInverse.injective (g := Zeta.Group.trY) Zeta.Group.trY_trY
  obtain ⟨E,he⟩ := exists_matrix _ hi
  have hb : BasisChange E := by
    refine ⟨1,1,by simp,by simp,.inr fun z => ?_⟩
    have h : Zeta.Group.actY 1 1 1 z = z := by
      funext m
      cases m with
      | ap => simp [Zeta.Group.actY]
      | c i => exact congrFun (Zeta.Group.actP_one (fun i => z (.c i))) i
    rw [h]
    exact he z
  exact ⟨⟨⟨E,hb.mem_linSymm⟩, BasisChange.block (E := ⟨E,hb.mem_linSymm⟩) hb⟩,he⟩

/-- The simultaneous transpose in the block group. -/
def transposeBlock (n : ℕ) : blockGroup n := (exists_transposeBlock n).choose

/-- Transposition fixes a and b and transposes both matrices. -/
theorem transpose_point (a : ℂ) (A B : Mat) (b : ℂ) :
    onBlocks (transposeBlock n) (point a A B b) = point a Aᵀ Bᵀ b := by
  rw [transposeBlock, (exists_transposeBlock n).choose_spec]
  funext m
  rcases m with _ | (_ | _ | _) <;> rfl

/-- Transposition is an involution. -/
theorem transpose_sq (n : ℕ) : transposeBlock n * transposeBlock n = 1 := by
  apply block_ext
  intro a A B b
  rw [onBlocks_mul, transpose_point, transpose_point, transpose_transpose,
    transpose_transpose, onBlocks_one]

/-- An invertible matrix and its inverse transposed in the opposite order. -/
def dualMatrix (g : GLN) : GLN where
  val := (g⁻¹).valᵀ
  inv := g.valᵀ
  val_inv := by rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one]
  inv_val := by rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one]

/-- Moving transpose past a basis change exchanges the two inverse
transposes. The pivot torus commutes with transpose. -/
theorem transpose_direct (hn : 4 ≤ n) (g h : GLN) (t : Torus) :
    transposeBlock n * directHom hn (factors hn (g,h) t) =
      directHom hn (factors hn (dualMatrix h,dualMatrix g) t) * transposeBlock n := by
  apply block_ext
  intro a A B b
  change onBlocks (transposeBlock n * directAction hn _) _ =
    onBlocks (directAction hn _ * transposeBlock n) _
  rw [onBlocks_mul, onBlocks_mul, direct_point, transpose_point, transpose_point, direct_point,
    Matrix.transpose_smul]
  simp only [transpose_mul, mul_assoc]
  rfl

/-- Transposition cannot be a left and right basis change. Evaluating at
the identity would make transpose an inner automorphism and hence force
all matrices to commute. -/
theorem transpose_not_direct (hn : 4 ≤ n) (x : DirectFactors hn) :
    directHom hn x ≠ transposeBlock n := by
  obtain ⟨⟨g,h⟩,t,rfl⟩ := factors_surj hn x
  intro he
  have ha (A : Mat) : g.val * A * (h⁻¹).val = Aᵀ := by
    have hh := direct_point hn (g,h) t 0 A 0 0
    change directAction hn _ = _ at he
    rw [he, transpose_point] at hh
    exact congrArg blockA hh.symm
  have heq : g = h := by
    have hh := ha 1
    rw [mul_one, transpose_one, ← Units.val_mul] at hh
    exact mul_inv_eq_one.mp (Units.ext hh)
  subst h
  have comm (A B : Mat) : Bᵀ * Aᵀ = Aᵀ * Bᵀ := by
    rw [← transpose_mul, ← ha, ← ha, ← ha]
    simp only [mul_assoc]
    rw [← mul_assoc (g⁻¹).val g.val, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have hc := comm (Matrix.single i j 1) (Matrix.single i i 1)
  rw [Matrix.transpose_single, Matrix.transpose_single, Matrix.single_mul_single_of_ne _ _ _ _ hij,
    Matrix.single_mul_single_same, one_mul] at hc
  have h0 : (0 : ℂ) = 1 := by simpa using congrFun (congrFun hc j) i
  exact zero_ne_one h0

/-- A basis change in graph conventions followed in product order by
the pivot scalars belongs to the direct product, up to transpose. -/
theorem block_cosets (hn : 4 ≤ n) (F : D) :
    ∃ x : DirectFactors hn, F = directHom hn x ∨ F = transposeBlock n * directHom hn x := by
  obtain ⟨E,H,v,w,hE,hv,hw,hh,hF⟩ := blockGroup_factors hn F.property
  obtain ⟨g,h,hg,hd,hor⟩ := hE
  let d := (g*h).det
  have hd' : d ≠ 0 := by unfold d; rw [det_mul]; exact mul_ne_zero hg hd
  let t : Torus := (Units.mk0 (d⁻¹*v) (mul_ne_zero (inv_ne_zero hd') hv),
    Units.mk0 (d*w) (mul_ne_zero hd' hw))
  let p := ((GeneralLinearGroup.mkOfDetNeZero h hd)⁻¹,
    GeneralLinearGroup.mkOfDetNeZero g hg)
  have hp (z : V) :
      onBlocks (directHom hn (factors hn p t)) z = Zeta.Group.actY g h 1 (move H z) := by
    rw [← point_blocks z]
    generalize z .ap = a
    generalize blockA z = A
    generalize blockB z = B
    generalize z (.c .Bp) = b
    have hx : move H (point a A B b) = point (v*a) A ((v*w) • B) (w*b) := by
      funext m
      rw [hh]
      rcases m with _ | (_ | _ | _) <;> simp [pivotFactor, point]
    change onBlocks (directAction hn _) _ = _
    rw [direct_point, hx]
    have hm : t.1.val*t.2.val = v*w := by
      change d⁻¹*v * (d*w) = v*w
      field_simp
    rw [hm]
    have ha : p.1.val = h⁻¹ := GeneralLinearGroup.coe_inv _
    have hb : (p.2⁻¹).val = g⁻¹ := GeneralLinearGroup.coe_inv _
    have hc : (p.1⁻¹).val = h := by simp only [p, inv_inv]; rfl
    have he : p.2.val = g := rfl
    rw [ha,hb,hc,he]
    have hA : matAP (fun i => point (v*a) A ((v*w) • B) (w*b) (.c i)) = A := rfl
    have hB : matBP (fun i => point (v*a) A ((v*w) • B) (w*b) (.c i)) = (v*w) • B := rfl
    funext m
    rcases m with _ | (⟨i,j⟩ | ⟨i,j⟩ | _)
    · simp [Zeta.Group.actY, t, d, point, mul_assoc]
    · simp only [Zeta.Group.actY, Zeta.Group.actP, hA, one_smul]
      rfl
    · simp only [Zeta.Group.actY, Zeta.Group.actP, hB, Matrix.mul_smul, Matrix.smul_mul]
      rfl
    · simp [Zeta.Group.actY, Zeta.Group.actP, t, d, point, mul_assoc]
  refine ⟨factors hn p t, ?_⟩
  have he (z : V) : onBlocks F z = E.val.val *ᵥ move H z := by
    rw [onBlocks, hF, move_mul]; rfl
  rcases hor with h₁ | h₂
  · left
    apply block_ext
    intro a A B b
    rw [he, h₁, hp]
  · right
    apply block_ext
    intro a A B b
    rw [he, h₂, onBlocks_mul, hp, transposeBlock, (exists_transposeBlock n).choose_spec]

end
end UnionCorr.StripCone
