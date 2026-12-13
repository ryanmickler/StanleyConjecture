import StanleyConj.ZetaStripClassification
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The internal semidirect product for the strip cone

For the group in §§2–3 of `notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e,
12 December 2026), separate the lower triangular shear subgroup
from the transformations preserving both summands (a,B) and (A,b).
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
local notation "V" => YCoord n → ℂ

/-- The action of a scheme symmetry on a point of the ambient vector space. -/
def move (F : G) (z : V) : V := F.val.val *ᵥ z

/-- Matrix multiplication acts by composition. -/
@[simp] theorem move_mul (F H : G) (z : V) : move (F*H) z = move F (move H z) := by
  exact (mulVec_mulVec z F.val.val H.val.val).symm

/-- The identity fixes each point. -/
@[simp] theorem move_one (z : V) : move (1 : G) z = z := Matrix.one_mulVec _

/-- Moving by a symmetry and its inverse recovers the original point. -/
@[simp] theorem move_inv (F : G) (z : V) : move F⁻¹ (move F z) = z := by
  rw [← move_mul, inv_mul_cancel, move_one]

/-- Moving by the inverse first also recovers the original point. -/
@[simp] theorem move_cancel (F : G) (z : V) : move F (move F⁻¹ z) = z := by
  rw [← move_mul, mul_inv_cancel, move_one]

/-- Symmetries agreeing on every point coincide. -/
theorem move_ext {F H : G} (h : ∀ z, move F z = move H z) : F = H :=
  Subtype.ext (Units.ext (Matrix.mulVec_injective (funext h)))

/-- A shear acts trivially on the low subspace and on the quotient
with coordinates A and b. -/
def shearGroup (n : ℕ) : Subgroup (linSymm (tangentConeIdeal (Yideal n))) where
  carrier := {F | (∀ z, move F (lowPoint z) = lowPoint z) ∧
    (∀ z, blockA (move F z) = blockA z) ∧ (∀ z, move F z (.c .Bp) = z (.c .Bp))}
  one_mem' := by simp
  mul_mem' := by
    rintro F H ⟨hF,ha,hb⟩ ⟨hH,ha',hb'⟩
    simp [hF, ha, hb, hH, ha', hb']
  inv_mem' := by
    rintro F ⟨hF,ha,hb⟩
    refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩
    · exact (congrArg (move F⁻¹) (hF z)).symm.trans (move_inv F _)
    · simpa using (ha (move F⁻¹ z)).symm
    · simpa using (hb (move F⁻¹ z)).symm

/-- The block diagonal subgroup consists of symmetries commuting with
the projection onto (a,B) along (A,b). -/
def blockGroup (n : ℕ) : Subgroup (linSymm (tangentConeIdeal (Yideal n))) where
  carrier := {F | ∀ z, move F (lowPoint z) = lowPoint (move F z)}
  one_mem' := by simp
  mul_mem' := by
    intro F H hF hH z
    rw [move_mul, hH, hF, move_mul]
  inv_mem' := by
    intro F hF z
    have h := congrArg (move F⁻¹) (hF (move F⁻¹ z))
    simpa using h.symm

/-- The projection onto the low subspace is the identity on that subspace. -/
theorem low_eq {z : V} (ha : blockA z = 0) (hb : z (.c .Bp) = 0) :
    lowPoint z = z := by
  funext m
  rcases m with _ | (⟨i,j⟩ | ⟨i,j⟩ | _)
  all_goals first | rfl | exact hb.symm | exact (congrFun (congrFun ha i) j).symm

/-- In size at least four the full group preserves the low subspace. -/
theorem low_stable (hn : 4 ≤ n) (F : G) (z : V) :
    lowPoint (move F (lowPoint z)) = move F (lowPoint z) := by
  apply low_eq
  · rw [move, blockA_image hn F.property]
    exact map_zero _
  · rw [move, b_scalar hn F.property]
    exact zero_mul _

/-- Conjugation by any symmetry preserves the shear subgroup because
the low subspace is invariant and the induced action on the quotient
depends only on A and b. -/
theorem shear_normal (hn : 4 ≤ n) : (shearGroup n).Normal := by
  constructor
  intro H hH F
  obtain ⟨h₁,h₂,h₃⟩ := hH
  have ha (z : V) : blockA (move F z) = onA F.val (blockA z) := blockA_image hn F.property z
  have hb (z : V) : move F z (.c .Bp) =
      z (.c .Bp) * move F (point 0 0 0 1) (.c .Bp) := b_scalar hn F.property z
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩
  · have he := h₁ (move F⁻¹ (lowPoint z))
    rw [low_stable hn] at he
    rw [move_mul, move_mul, he, move_cancel]
  · rw [move_mul, move_mul, ha, h₂, ← ha, move_cancel]
  · rw [move_mul, move_mul, hb, h₃, ← hb, move_cancel]

/-- The diagonal blocks and the shear are uniquely determined by an
element of their product. -/
theorem shear_disjoint (n : ℕ) : Disjoint (shearGroup n) (blockGroup n) := by
  rw [Subgroup.disjoint_def]
  intro F hF hD
  obtain ⟨h₁,h₂,h₃⟩ := hF
  apply move_ext
  intro z
  rw [move_one]
  have he := (hD z).symm.trans (h₁ z)
  funext m
  rcases m with _ | (⟨i,j⟩ | ⟨i,j⟩ | _)
  all_goals first | exact h₃ z | exact congrFun he .ap |
    exact congrFun (congrFun (h₂ z) i) j | exact congrFun he (.c (.B i j))

/-- Every point is determined by the two pivot and two matrix coordinates. -/
theorem point_blocks (z : V) : point (z .ap) (blockA z) (blockB z) (z (.c .Bp)) = z := by
  funext m
  rcases m with _ | (_ | _ | _) <;> rfl

/-- Changes of bases and the simultaneous transpose preserve both coordinate summands. -/
theorem BasisChange.block {E : G} (hE : BasisChange E.val) : E ∈ blockGroup n := by
  obtain ⟨g,h,_,_,he⟩ := hE
  intro z
  have hz : matAP (fun i => lowPoint z (.c i)) = 0 := rfl
  have ha : Zeta.Group.actY g h 1 (lowPoint z) = lowPoint (Zeta.Group.actY g h 1 z) := by
    funext m
    rcases m with _ | (_ | _ | _) <;> first | rfl |
      simp only [Zeta.Group.actY, Zeta.Group.actP, hz, mul_zero, zero_mul, smul_zero]
    all_goals first | rfl | exact mul_zero _
  unfold move
  rcases he with h₁ | h₂
  · rw [h₁, h₁, ha]
  · rw [h₂, h₂, ha]
    funext m
    rcases m with _ | (_ | _ | _) <;> rfl

/-- The normalized diagonal map with arbitrary nonzero pivot scalars
belongs to the block subgroup. -/
theorem exists_pivot (hn : 4 ≤ n) {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ D : G, D ∈ blockGroup n ∧ ∀ z m, move D z m = pivotFactor v w m * z m := by
  let p : (V) →ₗ[ℂ] (V) := {
    toFun := fun z m => pivotFactor v w m * z m
    map_add' := by intro x y; funext m; exact mul_add _ _ _
    map_smul' := by intro r x; funext m; exact mul_left_comm _ _ _ }
  have hi : Function.Injective p := by
    intro x y h
    funext m
    have he : pivotFactor v w m ≠ 0 := by
      rcases m with _ | (_ | _ | _) <;> simp [pivotFactor, hv, hw]
    exact mul_left_cancel₀ he (congrFun h m)
  obtain ⟨D,hD⟩ := exists_matrix p hi
  have hd : HasBlocks D v w ((v*w) • LinearMap.id) 0 0 0 := by
    intro a A B b
    rw [hD]
    funext m
    rcases m with _ | (_ | _ | _) <;> simp [p, point, pivotFactor]
  have hr : MinorShear (0 : Mat →ₗ[ℂ] Mat) := by simp [MinorShear]
  let F : G := ⟨D,hd.sufficient hn hv hw (fun _ => rfl) hr⟩
  have he (z : V) (m : YCoord n) : move F z m = pivotFactor v w m * z m := congrFun (hD z) m
  refine ⟨F, ?_, he⟩
  intro z
  funext m
  rcases m with _ | (_ | _ | _) <;> simp [lowPoint, point, blockB, he]

/-- After removing the pivot scalars, a normalized block transformation
fixes the low subspace and the quotient pointwise. -/
theorem HasBlocks.remove_pivot {D H : G} {v w : ℂ} (hw : w ≠ 0)
    (hd : ∀ z m, move D z m = pivotFactor v w m * z m)
    {R : Mat →ₗ[ℂ] Mat} {l : Mat →ₗ[ℂ] ℂ} {N : Mat}
    (h : HasBlocks H.val v w ((v*w) • LinearMap.id) R l N) :
    D⁻¹ * H ∈ shearGroup n := by
  have he (z : V) : move H z = point (v * z .ap + l (blockA z)) (blockA z)
      ((v*w) • blockB z + (R (blockA z) + z (.c .Bp) • N)) (w * z (.c .Bp)) := by
    conv_lhs => rw [← point_blocks z]
    exact h _ _ _ _
  have hp (z : V) (m : YCoord n) :
      pivotFactor v w m * move (D⁻¹ * H) z m = move H z m := by
    rw [← hd, move_mul, move_cancel]
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩
  · have hlow : move H (lowPoint z) = move D (lowPoint z) := by
      have hA : blockA (lowPoint z) = 0 := rfl
      rw [he, hA]
      funext m
      rw [hd]
      rcases m with _ | (_ | _ | _) <;> simp [pivotFactor, lowPoint, point, blockB]
    rw [move_mul, hlow, move_inv]
  · ext i j
    have hx := hp z (.c (.A i j))
    rw [he] at hx
    simpa [point, pivotFactor, blockA] using hx
  · apply mul_left_cancel₀ hw
    exact (hp z (.c .Bp)).trans (congrFun (he z) (.c .Bp))

/-- Each group element is a basis change with optional transpose, a pivot
scaling, then a shear in product order. Thus the shear acts first on points. -/
theorem split_factors (hn : 4 ≤ n) (F : G) :
    ∃ (E D U : G) (v w : ℂ), BasisChange E.val ∧ D ∈ blockGroup n ∧
      v ≠ 0 ∧ w ≠ 0 ∧ (∀ z m, move D z m = pivotFactor v w m * z m) ∧
      U ∈ shearGroup n ∧ F = E * D * U := by
  obtain ⟨E,H,v,w,R,l,N,hE,he,hv,hw,hr,h⟩ := stripNormalForm_of_mem hn F.property
  let J : G := ⟨H,h.sufficient hn hv hw (fun _ => rfl) hr⟩
  obtain ⟨D,hD,hd⟩ := exists_pivot hn hv hw
  refine ⟨⟨E,hE.mem_linSymm⟩, D, D⁻¹ * J, v, w, hE, hD, hv, hw, hd,
    HasBlocks.remove_pivot (H := J) hw hd h, ?_⟩
  rw [mul_assoc, mul_inv_cancel_left]
  exact Subtype.ext he

/-- Every block diagonal symmetry consists of changes of bases, optional
simultaneous transpose and independent scalings of the two pivots. -/
theorem blockGroup_factors (hn : 4 ≤ n) {F : G} (hf : F ∈ blockGroup n) :
    ∃ (E D : G) (v w : ℂ), BasisChange E.val ∧ v ≠ 0 ∧ w ≠ 0 ∧
      (∀ z m, move D z m = pivotFactor v w m * z m) ∧ F = E * D := by
  obtain ⟨E,D,U,v,w,hE,hD,hv,hw,hd,hu,he⟩ := split_factors hn F
  have hu' : U ∈ blockGroup n := by
    rw [he] at hf
    exact (blockGroup n).mul_mem_cancel_left ((blockGroup n).mul_mem hE.block hD) |>.mp hf
  have h1 := Subgroup.disjoint_def.mp (shear_disjoint n) hu hu'
  exact ⟨E,D,v,w,hE,hv,hw,hd,by rwa [h1, mul_one] at he⟩

/-- The shear and block diagonal subgroups are complementary for n ≥ 4. -/
theorem shear_complement (hn : 4 ≤ n) : (shearGroup n).IsComplement' (blockGroup n) := by
  apply Subgroup.IsComplement'.symm
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (shear_disjoint n).symm
  apply Set.eq_univ_of_forall
  intro F
  obtain ⟨E,D,U,_,_,hE,hD,_,_,_,hu,he⟩ := split_factors hn F
  exact ⟨E*D, (blockGroup n).mul_mem hE.block hD, U, hu, he.symm⟩

/-- The conjugation action of the block diagonal subgroup on the shears. -/
def blockAction (hn : 4 ≤ n) : blockGroup n →* MulAut (shearGroup n) :=
  letI := shear_normal hn
  (shearGroup n).normalizerMonoidHom.comp
    (Subgroup.inclusion ((shearGroup n).normalizer_eq_top ▸ le_top))

/-- **Semidirect product of the strip stabilizer.** Multiplication is a
group isomorphism from the shear subgroup extended by the block diagonal
subgroup, with the conjugation action, to the full complex linear symmetry
group of the scheme cone in every size n ≥ 4. -/
def stripGroupEquiv (hn : 4 ≤ n) :
    SemidirectProduct (shearGroup n) (blockGroup n) (blockAction hn) ≃* G :=
  letI := shear_normal hn
  SemidirectProduct.mulEquivSubgroup (shear_complement hn)

end
end UnionCorr.StripCone
