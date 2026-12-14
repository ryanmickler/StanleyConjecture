import StanleyConj.ZetaStripRankOne

/-!
# Lifting the two rulings to the graph action

The linear action of §2 of `notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e, 12 December 2026)
uses the graph conventions of `Zeta.Group.actY`. We lift the two possible
actions on A to invertible matrices on all the coordinates.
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

open Zeta.Group

/-- The graph action with s = 1 is linear in the point. -/
def graphLinear (g h : Mat) : (YCoord n → ℂ) →ₗ[ℂ] (YCoord n → ℂ) where
  toFun := actY g h 1
  map_add' x y := by
    have hA : matAP (fun i => x (.c i) + y (.c i)) =
        matAP (fun i => x (.c i)) + matAP (fun i => y (.c i)) := rfl
    have hB : matBP (fun i => x (.c i) + y (.c i)) =
        matBP (fun i => x (.c i)) + matBP (fun i => y (.c i)) := rfl
    funext m
    rcases m with _ | (_ | _ | _) <;>
      simp only [Pi.add_apply, actY, actP, hA, hB, mul_add, add_mul, one_smul, Matrix.add_apply]
  map_smul' r x := by
    have hA : matAP (fun i => r * x (.c i)) = r • matAP (fun i => x (.c i)) := rfl
    have hB : matBP (fun i => r * x (.c i)) = r • matBP (fun i => x (.c i)) := rfl
    funext m
    rcases m with _ | (_ | _ | _) <;>
      simp only [Pi.smul_apply, actY, actP, hA, hB, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_apply, RingHom.id_apply, smul_eq_mul] <;> ring

/-- The inverse basis changes undo the graph action on both pivots as well. -/
theorem graphLinear_injective {g h : Mat} (hg : g.det ≠ 0) (hh : h.det ≠ 0) :
    Function.Injective (graphLinear g h) := by
  apply Function.LeftInverse.injective (g := actY g⁻¹ h⁻¹ 1)
  intro z
  change actY g⁻¹ h⁻¹ 1 (actY g h 1 z) = z
  rw [actY_actY, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg),
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh), one_mul]
  funext m
  cases m with
  | ap => simp [actY]
  | c i => exact congrFun (actP_one (fun i => z (.c i))) i

/-- Transpose acts by reindexing the matrix coordinates. -/
def transposeLinear (n : ℕ) : (YCoord n → ℂ) →ₗ[ℂ] (YCoord n → ℂ) where
  toFun := trY
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An injective linear endomorphism in these coordinates is represented by
an element of the ambient general linear group. -/
theorem exists_matrix (f : (YCoord n → ℂ) →ₗ[ℂ] (YCoord n → ℂ))
    (hf : Function.Injective f) : ∃ E : GLY, ∀ z, E.val *ᵥ z = f z := by
  have hu : IsUnit (LinearMap.toMatrix' f) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y h
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at h
    exact hf h
  exact ⟨hu.unit, fun z => LinearMap.toMatrix'_mulVec f z⟩

/-- Both orientations of the left-right action lift to basis changes
on the full matrix model. -/
theorem lift_action {P : Mat →ₗ[ℂ] Mat} {G H : Mat} (hg : G.det ≠ 0) (hh : H.det ≠ 0)
    (h : (∀ A, P A = G * A * H) ∨ ∀ A, P A = (G * A * H)ᵀ) :
    ∃ E : GLY, BasisChange E ∧ ∀ z, blockA (E.val *ᵥ z) = P (blockA z) := by
  have hg' : (G⁻¹).det ≠ 0 := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hg
  have hh' : (H⁻¹).det ≠ 0 := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hh
  let f := graphLinear H⁻¹ G⁻¹
  have hinj := graphLinear_injective hh' hg'
  have he (z : YCoord n → ℂ) : blockA (f z) = G * blockA z * H := by
    change (1 : ℂ) • (G⁻¹⁻¹ * blockA z * H⁻¹⁻¹) = _
    rw [one_smul, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh)]
  rcases h with hd | ht
  · obtain ⟨E, hE⟩ := exists_matrix f hinj
    exact ⟨E, ⟨_, _, hh', hg', .inl hE⟩, fun z => by rw [hE, he, hd]⟩
  · have hi : Function.Injective (transposeLinear n) :=
      Function.LeftInverse.injective (g := trY) trY_trY
    obtain ⟨E, hE⟩ := exists_matrix ((transposeLinear n).comp f) (hi.comp hinj)
    refine ⟨E, ⟨_, _, hh', hg', .inr hE⟩, fun z => ?_⟩
    rw [hE, ht, ← he]
    rfl

/-- Preservation of the rank-one locus by the induced A maps suffices to
remove their action by changes of bases and simultaneous transposition. -/
theorem projectionReduction_of_rankOne (hn : 4 ≤ n)
    (hr : ∀ F ∈ linSymm I, ∀ A, RankOneCone A → RankOneCone (onA F A)) :
    ProjectionReduction n := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  intro F hF
  have hi : Function.LeftInverse (onA F⁻¹) (onA F) := onA_inverse hn hF
  have hj : Function.RightInverse (onA F⁻¹) (onA F) := by
    intro A
    simpa using onA_inverse hn ((linSymm I).inv_mem hF) A
  have he (A : Mat) : RankOneCone (onA F A) ↔ RankOneCone A := by
    refine ⟨fun h => ?_, hr F hF A⟩
    simpa only [hi A] using hr F⁻¹ ((linSymm I).inv_mem hF) _ h
  obtain ⟨G, H, hg, hh, h⟩ := rankOne_preserver (onA F) ⟨hi.injective, hj.surjective⟩ he
  obtain ⟨E, hE, hEA⟩ := lift_action hg hh h
  refine ⟨E, hE, ?_⟩
  intro a A B b
  let z := point a A B b
  have hid := hEA z
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, blockA_image hn ((linSymm I).inv_mem hE.mem_linSymm),
    blockA_image hn hF, ← hid, blockA_image hn hE.mem_linSymm, onA_inverse hn hE.mem_linSymm]
  rfl

/-- The scheme presentation alone implies the full normal form. -/
theorem mem_linSymm_iff_of_quadrics (hn : 4 ≤ n) (hp : QuadricPresentation n)
    (F : GLY) : F ∈ linSymm I ↔ StripNormalForm F :=
  mem_linSymm_iff_of_projection hn (projectionReduction_of_rankOne hn
    (fun _ hf _ hA => onA_rankOne hn hp hf hA)) hp F

end
end UnionCorr.StripCone
