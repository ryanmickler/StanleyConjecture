import StanleyConj.ZetaStripCoefficients

/-!
# The additive shear group of the strip cone

In the group formula of §§2–3 of `notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e,
12 December 2026), the normal subgroup of shears is a vector group.
Here we give the isomorphism on complex points, including uniqueness
of all parameters and their composition law.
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

/-- The linear transformation determined by the three shear parameters. -/
def shearLinear (p : ShearParameters n) : (V) →ₗ[ℂ] (V) where
  toFun z := point (z .ap + p.1 (blockA z)) (blockA z)
    (blockB z + (minorGradient p.2.2 (blockA z) + z (.c .Bp) • p.2.1)) (z (.c .Bp))
  map_add' x y := by
    have ha : blockA (x+y) = blockA x + blockA y := rfl
    have hb : blockB (x+y) = blockB x + blockB y := rfl
    funext m
    rcases m with _ | (_ | _ | _) <;>
      simp [point, ha, hb, add_smul] <;> abel
  map_smul' r x := by
    have ha : blockA (r • x) = r • blockA x := rfl
    have hb : blockB (r • x) = r • blockB x := rfl
    funext m
    rcases m with _ | (_ | _ | _) <;>
      simp [point, ha, hb, mul_add, mul_assoc]

/-- On the four coordinate blocks the shear fixes A and b and adds the
prescribed functions of them to a and B. -/
theorem shearLinear_point (p : ShearParameters n) (a : ℂ) (A B : Mat) (b : ℂ) :
    shearLinear p (point a A B b) = point (a + p.1 A) A
      (B + (minorGradient p.2.2 A + b • p.2.1)) b := rfl

/-- Shear composition is addition in the three parameter spaces. -/
theorem shearLinear_add (p q : ShearParameters n) (z : V) :
    shearLinear (p+q) z = shearLinear p (shearLinear q z) := by
  rw [← point_blocks z, shearLinear_point, shearLinear_point, shearLinear_point]
  simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, gradient_add, smul_add]
  congr 1 <;> abel

/-- The zero parameter gives the identity. -/
theorem shearLinear_zero (z : V) : shearLinear 0 z = z := by
  have he : minorGradient (0 : MinorCoeffs n) = 0 := by
    have h := gradient_add (0 : MinorCoeffs n) 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  conv_lhs => rw [← point_blocks z, shearLinear_point]
  simpa [he] using point_blocks z

/-- Every parameter defines an invertible shear preserving the full scheme. -/
theorem exists_shear (hn : 4 ≤ n) (p : ShearParameters n) :
    ∃ U : shearGroup n, ∀ z, move U.val z = shearLinear p z := by
  have hi : Function.Injective (shearLinear p) := by
    apply Function.LeftInverse.injective (g := shearLinear (-p))
    intro z
    rw [← shearLinear_add, neg_add_cancel, shearLinear_zero]
  obtain ⟨H,hH⟩ := exists_matrix _ hi
  have hh : HasBlocks H 1 1 LinearMap.id (minorGradient p.2.2) p.1 p.2.1 := by
    intro a A B b
    rw [hH, shearLinear_point, one_mul, one_mul, LinearMap.id_apply]
  let F : G := ⟨H,hh.sufficient hn one_ne_zero one_ne_zero
    (fun _ => by simp) (gradient_minorShear _)⟩
  have hf (z : V) : move F z = shearLinear p z := hH z
  refine ⟨⟨F, ?_⟩, hf⟩
  refine ⟨fun z => ?_,fun z => ?_,fun z => ?_⟩
  · rw [hf, lowPoint, shearLinear_point]
    simp
  · rw [hf]; rfl
  · rw [hf]; rfl

/-- The shear with parameters p, as a member of the normal subgroup. -/
def shearOf (hn : 4 ≤ n) (p : ShearParameters n) : shearGroup n := (exists_shear hn p).choose

/-- The chosen matrix acts by the prescribed linear map. -/
theorem move_shearOf (hn : 4 ≤ n) (p : ShearParameters n) (z : V) :
    move (shearOf hn p).val z = shearLinear p z := (exists_shear hn p).choose_spec z

/-- The pivot a recovers ℓ, the b-axis recovers N and the A-space
recovers the minor gradient, which determines its coefficients. -/
theorem shearOf_injective (hn : 4 ≤ n) : Function.Injective (shearOf hn) := by
  intro p q h
  have he (A : Mat) (b : ℂ) :
      shearLinear p (point 0 A 0 b) = shearLinear q (point 0 A 0 b) := by
    rw [← move_shearOf hn, ← move_shearOf hn, h]
  apply Prod.ext
  · apply LinearMap.ext
    intro A
    have ha := congrFun (he A 0) .ap
    simpa [shearLinear_point, point] using ha
  · have hb (A : Mat) (b : ℂ) := congrArg blockB (he A b)
    have heB (a : ℂ) (A B : Mat) (b : ℂ) : blockB (point a A B b) = B := rfl
    simp only [shearLinear_point, heB] at hb
    apply Prod.ext
    · simpa using hb 0 1
    · apply gradient_injective
      apply LinearMap.ext
      intro A
      simpa using hb A 0

/-- The block classification forces both pivot scalars of a shear to be one.
Every shear therefore comes from the three parameter spaces. -/
theorem shearOf_surjective (hn : 4 ≤ n) : Function.Surjective (shearOf hn) := by
  intro U
  obtain ⟨hl,ha,hb⟩ := U.property
  have hfix : FixesA U.val.val := fun a A B b => ha (point a A B b)
  obtain ⟨v,w,Q,R,l,N,_,_,h⟩ := hfix.hasBlocks hn U.val.property
  obtain ⟨hq,hr⟩ := h.necessary hn U.val.property
  obtain ⟨t,rfl,_⟩ := hr.exists_gradient
  have hv : v = 1 := by
    have he : U.val.val.val *ᵥ point 1 0 0 0 = point 1 0 0 0 := hl (point 1 0 0 0)
    rw [h] at he
    simpa [point] using congrFun he .ap
  have hw : w = 1 := by
    have he := hb (point 0 0 0 1)
    rw [move, h] at he
    simpa [point] using he
  subst v w
  refine ⟨(l,N,t), Subtype.ext (move_ext fun z => ?_)⟩
  rw [move_shearOf, ← point_blocks z, shearLinear_point]
  unfold move
  rw [h, hq]
  simp

/-- **Additive shear parameters.** The shear subgroup is isomorphic to the
additive group of a complex vector space of dimension 2n² + (n choose 2)²,
as computed in `finrank_shearParameters`. The map takes parameters to
their actual transformations on the tangent cone. -/
def shearEquiv (hn : 4 ≤ n) : Multiplicative (ShearParameters n) ≃* shearGroup n where
  toEquiv := Equiv.ofBijective (fun p => shearOf hn p.toAdd)
    ((show Function.Bijective (shearOf hn) from ⟨shearOf_injective hn, shearOf_surjective hn⟩).comp
      Multiplicative.toAdd.bijective)
  map_mul' p q := by
    apply Subtype.ext
    apply move_ext
    intro z
    change move (shearOf hn (p.toAdd + q.toAdd)).val z =
      move ((shearOf hn p.toAdd).val * (shearOf hn q.toAdd).val) z
    rw [move_mul, move_shearOf, move_shearOf, move_shearOf, shearLinear_add]

end
end UnionCorr.StripCone
