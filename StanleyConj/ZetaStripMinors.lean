import StanleyConj.ZetaStripLift
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Complementary minors on the tangent cone

For §1 of `notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e, 12 December 2026), the
complementary minor is represented by the corresponding partial derivative
of the cofactor. Differentiating B adj(B) = det(B) I gives the identity
without division by the determinant. The correction on the graph then
has strictly higher degree for n ≥ 4.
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

local notation "PolyY" => MvPolynomial (YCoord n) ℂ

/-- A partial derivative kills a product if it kills each factor. -/
private theorem derivative_prod_zero {σ κ : Type} {x : σ} (s : Finset κ)
    (f : κ → MvPolynomial σ ℂ) (h : ∀ i ∈ s, pderiv x (f i) = 0) :
    pderiv x (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, pderiv_mul, h i (by simp), ih (fun j hj => h j (by simp [hj]))]
    simp

/-- Partial derivatives with respect to two polynomial variables commute. -/
theorem partial_comm {σ : Type} (x y : σ) (f : MvPolynomial σ ℂ) :
    pderiv x (pderiv y f) = pderiv y (pderiv x f) := by
  classical
  ext d
  by_cases h : x = y
  · rw [h]
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply, if_neg h, if_neg (Ne.symm h),
    add_zero, add_right_comm d (Finsupp.single x 1) (Finsupp.single y 1)]
  ring

/-- Differentiating the generic determinant with respect to Bⱼᵢ gives adj(B)ᵢⱼ. -/
theorem det_partial (i j : Fin n) :
    pderiv (.c (.B j i)) (genericB n).det = (genericB n).adjugate i j := by
  rw [adjugate_apply, det_apply', det_apply', map_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hc (a : ℤ) (f : PolyY) : pderiv (.c (.B j i)) ((a : PolyY) * f) =
      (a : PolyY) * pderiv (.c (.B j i)) f := by
    have he := pderiv_C_mul (i := YCoord.c (.B j i)) (a := (a : ℂ)) (f := f)
    rw [map_intCast] at he
    exact he
  rw [hc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (s.symm j)),
    ← Finset.mul_prod_erase _ (fun k => ((genericB n).updateRow j (Pi.single i 1)) (s k) k)
      (Finset.mem_univ (s.symm j)), pderiv_mul, derivative_prod_zero _ _ (by
        intro k hk
        have hne : s k ≠ j := fun h => (Finset.mem_erase.mp hk).1 (s.eq_symm_apply.mpr h)
        exact pderiv_X_of_ne (by simp [hne] : YCoord.c (.B (s k) k) ≠ .c (.B j i))),
    mul_zero, add_zero, Equiv.apply_symm_apply, Matrix.updateRow_self]
  congr 2
  · by_cases hi : s.symm j = i
    · rw [hi]; simp [genericB]
    · simp [genericB, pderiv_X, hi]
  · apply Finset.prod_congr rfl
    intro k hk
    have hne : s k ≠ j := fun h => (Finset.mem_erase.mp hk).1 (s.eq_symm_apply.mpr h)
    simp [Matrix.updateRow_apply, hne]

/-- Jacobi's two-row identity in derivative form. -/
theorem adjugate_minor (i j k l : Fin n) :
    (genericB n).adjugate i j * (genericB n).adjugate k l -
      (genericB n).adjugate i l * (genericB n).adjugate k j =
      (genericB n).det * pderiv (.c (.B l k)) ((genericB n).adjugate i j) := by
  let B := genericB n
  let D := pderiv (R := ℂ) (YCoord.c (.B l k))
  let H := B.adjugate.map D
  have hd : B * H + Matrix.single l k 1 * B.adjugate = B.adjugate k l • (1 : Matrix _ _ PolyY) := by
    apply Matrix.ext
    intro p q
    have he := congrArg D (congrFun (congrFun (Matrix.mul_adjugate B) p) q)
    have hx (t : Fin n) : D (B p t) = Matrix.single l k 1 p t := by
      simp [D, B, genericB, pderiv_X, Pi.single_apply, Matrix.single_apply, eq_comm]
    have h0 : D ((1 : Matrix (Fin n) (Fin n) PolyY) p q) = 0 := by
      rw [Matrix.one_apply]; split <;> simp [D]
    have ht : D B.det = B.adjugate k l := det_partial k l
    have hmul (u v : PolyY) : D (u*v) = D u * v + u * D v := pderiv_mul
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, map_sum, hmul] at he
    simp only [hx, h0, ht, mul_zero, add_zero, Finset.sum_add_distrib] at he
    rw [Matrix.add_apply, add_comm, Matrix.mul_apply, Matrix.mul_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact he
  have he := congrArg (fun A => B.adjugate * A) hd
  change B.adjugate * (B * H + Matrix.single l k 1 * B.adjugate) = _ at he
  rw [mul_add, ← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul, Matrix.mul_smul,
    mul_one, ← mul_assoc] at he
  have h := congrFun (congrFun he i) j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    Matrix.mul_apply, Finset.sum_eq_single k] at h
  · rw [Matrix.mul_single_apply_same, mul_one] at h
    change B.adjugate i j * B.adjugate k l - B.adjugate i l * B.adjugate k j = B.det * H i j
    linear_combination -h
  · intro t _ ht
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ ht, zero_mul]
  · simp

/-- The two by two minor on rows i,k and columns j,l of the A matrix. -/
def minorA (i j k l : Fin n) : PolyY :=
  X (.c (.A i j)) * X (.c (.A k l)) - X (.c (.A i l)) * X (.c (.A k j))

/-- This minor is homogeneous of ordinary degree two. -/
theorem minor_degree (i j k l : Fin n) : (minorA i j k l).IsHomogeneous 2 :=
  ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).sub
    ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))

/-- Evaluation of the generic B matrix and its classical adjugate. -/
theorem eval_adj (z : YCoord n → ℂ) (i j : Fin n) :
    aeval z ((genericB n).adjugate i j) = (matBY z).adjugate i j := by
  have he : (aeval (R := ℂ) z).toRingHom.mapMatrix (genericB n) = matBY z := by
    apply Matrix.ext
    intro p q
    change aeval z (X (.c (.B p q))) = z (.c (.B p q))
    rw [aeval_X]
  rw [← he, ← RingHom.map_adjugate]
  rfl

/-- Evaluation of the generic determinant. -/
theorem eval_det (z : YCoord n → ℂ) :
    aeval z (genericB n).det = (matBY z).det := by
  have he : (aeval (R := ℂ) z).toRingHom.mapMatrix (genericB n) = matBY z := by
    apply Matrix.ext
    intro p q
    change aeval z (X (.c (.B p q))) = z (.c (.B p q))
    rw [aeval_X]
  rw [← he, ← RingHom.map_det]
  rfl

/-- The graph equation of a minor with its degree n−1 correction.
The plus sign reflects a = −det(B)/b². -/
theorem minor_graph (i j k l : Fin n) :
    minorA i j k l + X .ap * pderiv (.c (.B l k)) ((genericB n).adjugate i j) ∈ Yideal n := by
  apply mem_vanishingIdeal_iff.mpr
  intro z hz
  have hm := congrArg (aeval (R := ℂ) z) (adjugate_minor i j k l)
  simp only [map_sub, map_mul, eval_adj, eval_det] at hm
  simp only [minorA, map_add, map_sub, map_mul, aeval_X, hz.2.1, hz.2.2]
  have hb := hz.1
  field_simp
  linear_combination hm

/-- The initial ideal contains every two by two minor of A for n ≥ 4.
The strict degree inequality is the only size restriction here. -/
theorem minor_mem (hn : 4 ≤ n) (i j k l : Fin n) : minorA i j k l ∈ I := by
  have h1 := minor_degree i j k l
  have h2 := (isHomogeneous_X ℂ (YCoord.ap (n := n))).mul
    ((adjugate_degree i j).pderiv (i := .c (.B l k)))
  have h := StairTC.FreeAux.homogeneousComponent_mem_tangentConeIdeal _ (minor_graph i j k l)
    (k := 2) ((degGe 2).add_mem (StairTC.mem_degGe_of_isHomogeneous h1)
      (StairTC.degGe_mono (by omega : 2 ≤ 1+(n-1-1)) (StairTC.mem_degGe_of_isHomogeneous h2)))
  rw [map_add, homogeneousComponent_of_mem h1, if_pos rfl, homogeneousComponent_of_mem h2,
    if_neg (by omega : 2 ≠ 1+(n-1-1)), add_zero] at h
  exact h

/-- Replacing one column of the identity by a vector with nonzero pivot
produces an invertible matrix. -/
private theorem update_det (x : Fin n → ℂ) (p : Fin n) :
    ((1 : Mat).updateCol p x).det = x p := by
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, adjugate_one, one_mulVec]

/-- Every nonzero rank-one matrix occurs up to a nonzero scalar as a
singular adjugate. Change bases in a single matrix unit. -/
theorem RankOneCone.singularAdjugate {A : Mat} (h : RankOneCone A) (ha : A ≠ 0) :
    SingularAdjugate A := by
  obtain ⟨x, y, hx, hy, he⟩ := h.factor ha
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hx
  obtain ⟨q, hq⟩ := Function.ne_iff.mp hy
  let G := (1 : Mat).updateCol p x
  let H := ((1 : Mat).updateCol q y)ᵀ
  have hg : G.det ≠ 0 := by rw [show G.det = x p from update_det x p]; exact hp
  have hh : H.det ≠ 0 := by unfold H; rw [det_transpose, update_det]; exact hq
  have hi {B M : Mat} (hb : SingularAdjugate B) (hm : M.det ≠ 0) :
      SingularAdjugate (B * M) := by
    have ht := hb.mul_inv M⁻¹ (by rw [det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hm)
    rwa [nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm)] at ht
  have ht := (hi (unit_test p q).transpose (M := Gᵀ) (by rwa [det_transpose])).transpose
  rw [transpose_mul, transpose_transpose, transpose_transpose] at ht
  have hA : G * Matrix.single p q 1 * H = A := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single q, mul_single_apply_same, mul_one, he]
    · simp [G, H]
    · intro k _ hk
      rw [mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
    · simp
  rw [← hA]
  exact hi ht hh

/-- The A projection of any scheme symmetry preserves the rank-one cone.
Only the individual minors and the singular graph tests are used. -/
theorem onA_preserves_rankOne (hn : 4 ≤ n) {F : GLY} (hF : F ∈ linSymm I)
    (A : Mat) (hA : RankOneCone A) : RankOneCone (onA F A) := by
  by_cases h0 : A = 0
  · subst A
    intro i j k l
    simp
  obtain ⟨B, c, hb, hc, he⟩ := hA.singularAdjugate h0
  let z := point 0 B.adjugate B 0
  have hz : ConePoint z := fun _ _ => singular_component hn B hb
  have ha : blockA (F.val *ᵥ z) = c • onA F A := by
    rw [blockA_image hn hF, show blockA z = B.adjugate from rfl, he, map_smul]
  intro i j k l
  have hm := (hz.map hF) (minor_mem hn i j k l) (minor_degree i j k l)
  rw [minorA, map_sub, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, sub_eq_zero] at hm
  let W := blockA (F.val *ᵥ z)
  change W i j * W k l = W i l * W k j at hm
  unfold W at hm
  rw [ha] at hm
  simp only [Matrix.smul_apply, smul_eq_mul] at hm
  apply mul_left_cancel₀ (mul_ne_zero hc hc)
  linear_combination hm

/-- Every linear symmetry of the scheme cone can be reduced to fix A by
a graph basis change and possibly simultaneous transpose. -/
theorem projectionReduction (hn : 4 ≤ n) : ProjectionReduction n :=
  projectionReduction_of_rankOne hn (fun _ hf => onA_preserves_rankOne hn hf)

/-- Every linear symmetry of the full tangent ideal has the normal form of
§§2–3. This upper inclusion is independent of the presentation in §4. -/
theorem stripNormalForm_of_mem (hn : 4 ≤ n) {F : GLY} (hF : F ∈ linSymm I) :
    StripNormalForm F :=
  normalForm_of_mem_linSymm hn ((projectionReduction hn).blockReduction hn) hF

end
end UnionCorr.StripCone
