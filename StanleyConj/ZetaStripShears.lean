import StanleyConj.ZetaStripBlocks

/-!
# The matrix shear in the hook symmetry group

In the notation of §3 of `notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e, 12 December 2026),
we verify the two skew symmetries of the tensor of a normalized shear
on the scheme cone. The tests require only matrix units and sums in a
single row or column. These are realized by explicit singular adjugates.
-/

open Geo Matrix
open scoped Matrix
namespace UnionCorr.StripCone
noncomputable section
open MonSymm
variable {n : ℕ}
local notation "I" => tangentConeIdeal (Yideal n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- A nonzero scalar multiple of A occurs as the adjugate of a singular matrix. -/
def SingularAdjugate (A : Mat) : Prop :=
  ∃ (B : Mat) (c : ℂ), B.det = 0 ∧ c ≠ 0 ∧ B.adjugate = c • A

/-- A diagonal matrix unit is the adjugate of the complementary projection. -/
theorem diagonal_unit (i : Fin n) : SingularAdjugate (Matrix.single i i 1) := by
  let d := fun j => if j = i then (0 : ℂ) else 1
  refine ⟨diagonal d, 1, ?_, one_ne_zero, ?_⟩
  · rw [Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [d])
  rw [Matrix.adjugate_diagonal, one_smul]
  ext j k
  by_cases hj : j = i
  · subst j
    have he : ∏ t ∈ Finset.univ.erase i, d t = 1 :=
      Finset.prod_eq_one fun t ht => if_neg (Finset.mem_erase.mp ht).1
    simp [Matrix.diagonal_apply, Matrix.single_apply, he]
  · have he : ∏ t ∈ Finset.univ.erase j, d t = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ _⟩) (by simp [d])
    simp [Matrix.diagonal_apply, he, Ne.symm hj]

/-- Singular adjugate tests are stable under transposition. -/
theorem SingularAdjugate.transpose {A : Mat} (h : SingularAdjugate A) :
    SingularAdjugate Aᵀ := by
  obtain ⟨B, c, hb, hc, ha⟩ := h
  exact ⟨Bᵀ, c, by rwa [det_transpose], hc, by rw [← adjugate_transpose, ha, transpose_smul]⟩

/-- Right multiplication by the inverse of a nonsingular matrix only
introduces a nonzero determinant factor in the adjugate test. -/
theorem SingularAdjugate.mul_inv {A : Mat} (h : SingularAdjugate A) (g : Mat)
    (hg : g.det ≠ 0) : SingularAdjugate (A * g⁻¹) := by
  obtain ⟨B, c, hb, hc, ha⟩ := h
  refine ⟨g * B, c * g.det, by rw [det_mul, hb, mul_zero], mul_ne_zero hc hg, ?_⟩
  rw [adjugate_mul_distrib, ha, Zeta.Group.adjugate_eq_det_smul_inv g hg,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- All matrix units are singular adjugate tests. -/
theorem unit_test (i j : Fin n) : SingularAdjugate (Matrix.single i j 1) := by
  let s := Equiv.swap i j
  have h := (diagonal_unit i).mul_inv _ (WeylInv.isUnit_det_permMat s⁻¹).ne_zero
  rw [WeylInv.permMat_inv_inv] at h
  have he : Matrix.single i i 1 * WeylInv.permMat s = Matrix.single i j 1 := by
    ext p q
    by_cases hp : p = i
    · subst p
      rw [single_mul_apply_same]
      simp [WeylInv.permMat, s, single_apply, eq_comm]
    · rw [single_mul_apply_of_ne _ _ _ _ _ hp, single_apply_of_row_ne (Ne.symm hp)]
  rwa [he] at h

/-- A transvection realizes the sum of two distinct units in one row. -/
theorem row_test (i j k : Fin n) (hne : j ≠ k) :
    SingularAdjugate (Matrix.single i j 1 + Matrix.single i k 1) := by
  have h := (unit_test i j).mul_inv (transvection j k (-1))
    (by rw [det_transvection_of_ne j k hne]; exact one_ne_zero)
  have hi : (transvection j k (-1 : ℂ))⁻¹ = transvection j k 1 :=
    Matrix.inv_eq_left_inv (by rw [transvection_mul_transvection_same _ _ hne]; simp)
  rwa [hi, transvection, mul_add, mul_one, single_mul_single_same, mul_one] at h

/-- Transposition gives the sum of two distinct units in one column. -/
theorem col_test (i j k : Fin n) (hne : i ≠ k) :
    SingularAdjugate (Matrix.single i j 1 + Matrix.single k j 1) := by
  simpa only [transpose_add, transpose_single] using (row_test j i k hne).transpose

/-- The tensor Tᵢⱼ,ₖₗ = R(Eₖₗ)ⱼᵢ is alternating separately in the two
row indices and the two column indices. This is the coefficient convention
for the trace gradients of the two by two minors in §3. -/
def MinorShear (R : Mat →ₗ[ℂ] Mat) : Prop :=
  ∀ i j k l : Fin n,
    R (Matrix.single k l 1) j i + R (Matrix.single i l 1) j k = 0 ∧
    R (Matrix.single k l 1) j i + R (Matrix.single k j 1) l i = 0

/-- Polarizing the two product identities along a row and a column
gives the separate skew symmetries, including the repeated-index cases. -/
theorem minorShear_of_annihilate (R : Mat →ₗ[ℂ] Mat)
    (h : ∀ A, SingularAdjugate A → A * R A = 0 ∧ R A * A = 0) : MinorShear R := by
  have hrow (i j k : Fin n) : R (Matrix.single i j 1) j k = 0 := by
    have he := congrFun (congrFun (h _ (unit_test i j)).1 i) k
    simpa only [single_mul_apply_same, one_mul, Matrix.zero_apply] using he
  have hcol (i j k : Fin n) : R (Matrix.single i j 1) k i = 0 := by
    have he := congrFun (congrFun (h _ (unit_test i j)).2 k) j
    simpa only [mul_single_apply_same, mul_one, Matrix.zero_apply] using he
  intro i j k l
  constructor
  · by_cases hik : i = k
    · subst k
      simp [hcol]
    have he := congrFun (congrFun (h _ (col_test i l k hik)).2 j) l
    simpa only [map_add, mul_add, mul_single_apply_same, Matrix.add_apply, hcol, zero_add,
      add_zero, mul_one, Matrix.zero_apply] using he
  · by_cases hjl : j = l
    · subst l
      simp [hrow]
    have he := congrFun (congrFun (h _ (row_test k j l hjl)).1 k) i
    simpa only [map_add, add_mul, single_mul_apply_same, Matrix.add_apply, hrow, zero_add,
      add_zero, one_mul, Matrix.zero_apply] using he

/-- A linear symmetry in the block form of §3 has precisely the prescribed
B action up to a minor shear and the free multiple bN. No generation or
radicality hypothesis on the tangent ideal is required. -/
theorem HasBlocks.necessary {F : GL (YCoord n) ℂ} {v w : ℂ}
    {Q R : Mat →ₗ[ℂ] Mat} {l : Mat →ₗ[ℂ] ℂ} {N : Mat}
    (hn : 4 ≤ n) (hF : F ∈ linSymm I) (h : HasBlocks F v w Q R l N) :
    (∀ B, Q B = (v*w) • B) ∧ MinorShear R := by
  refine ⟨h.Q_eq hn hF, minorShear_of_annihilate R ?_⟩
  rintro A ⟨B, c, hb, hc, ha⟩
  have he := h.annihilate hn hF B hb
  rw [ha, map_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul] at he
  simpa only [smul_eq_zero, hc, false_or] using he

/-- The coefficient of an elementary matrix in the shear determines an
alternating four-index tensor. -/
def tensor (R : Mat →ₗ[ℂ] Mat) (i j k l : Fin n) : ℂ := R (Matrix.single k l 1) j i

/-- A minor shear is symmetric for the trace pairing on the matrix units. -/
theorem MinorShear.symmetric {R : Mat →ₗ[ℂ] Mat} (h : MinorShear R) (i j k l : Fin n) :
    tensor R i j k l = tensor R k l i j := by
  unfold tensor
  linear_combination (h i j k l).1 - (h k j i l).2

end
end UnionCorr.StripCone
