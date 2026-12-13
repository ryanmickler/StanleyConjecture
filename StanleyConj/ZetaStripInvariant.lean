import StanleyConj.ZetaStripProjection

/-!
# Invariance of the A projection kernel

In the component argument of §3 of `notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e,
12 December 2026), A depends only on A. We prove this directly from
the scheme equations by testing products of linear forms. This step
does not assume the quadratic presentation.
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

/-- Restrict a point to its a and B components. -/
def lowPoint (z : YCoord n → ℂ) : YCoord n → ℂ := point (z .ap) 0 (blockB z) 0

/-- The special point of the signed arcs is the low part of the graph point. -/
theorem lowPoint_mem (hn : 4 ≤ n) {z : YCoord n → ℂ} (hz : z ∈ Yset n) :
    ConePoint (lowPoint z) := by
  have he : lowPoint z = fun i => (highScale (Polynomial.X ^ (n-3) * Polynomial.C 1) z i).eval 0 := by
    funext i
    rcases i with _ | (_ | _ | _) <;>
      simp [lowPoint, point, blockB, highScale, zero_pow (show n-3 ≠ 0 by omega)]
  rw [he]
  intro d f hf hd
  exact (highScale_arc hn hz 1 (by norm_num)).specialize (by decide) hf hd

/-- Invertibility and the nonvanishing of coordinate squares exclude
a transformed coordinate from the ideal of the graph. -/
theorem image_not_mem (hn : 4 ≤ n) {F : GLY} (hF : F ∈ linSymm I) (m : YCoord n) :
    linSubst F (X m) ∉ Yideal n := by
  intro he
  have hd := linSubst_X_isHomogeneous F m
  have hh := StairTC.FreeAux.homogeneousComponent_mem_tangentConeIdeal _ he
    (StairTC.mem_degGe_of_isHomogeneous hd)
  rw [homogeneousComponent_of_mem hd, if_pos rfl] at hh
  have h' := (show (I).map (linSubst F⁻¹) ≤ I from (linSymm I).inv_mem hF)
    (Ideal.mem_map_of_mem _ hh)
  rw [linSubst_inv_linSubst] at h'
  exact high_of_mul_mem hn ((I).mul_mem_left (X .ap) h')

/-- Evaluating a product of transformed coordinate functions. -/
private theorem eval_entry (F : GLY) (z : YCoord n → ℂ) (m : YCoord n) :
    aeval z (linSubst F (X m)) = (F.val *ᵥ z) m := by simp [mulVec, dotProduct]

/-- The mixed term of a product in the ideal forces its first low
factor times the full second factor to vanish at every graph point. -/
private theorem low_mul (hn : 4 ≤ n) {F : GLY} (hF : F ∈ linSymm I)
    {m k : YCoord n} (h : X m * X k ∈ I) {z : YCoord n → ℂ} (hz : z ∈ Yset n) :
    (F.val *ᵥ lowPoint z) m * (F.val *ᵥ z) k = 0 := by
  have hf := (show (I).map (linSubst F) ≤ I from hF) (Ideal.mem_map_of_mem _ h)
  have hd : (linSubst F (X m * X k)).IsHomogeneous 2 := by
    rw [map_mul]
    exact (linSubst_X_isHomogeneous _ _).mul (linSubst_X_isHomogeneous _ _)
  let L := F.val *ᵥ lowPoint z
  let H := F.val *ᵥ point 0 (blockA z) 0 (z (.c .Bp))
  have h0 : L m * L k = 0 := by
    have h' := lowPoint_mem hn hz hf hd
    rw [map_mul, map_mul, eval_entry, eval_entry] at h'
    exact h'
  have h1 : L m * H k + H m * L k = 0 := by
    have he : point (z .ap) (blockA z) (blockB z) (z (.c .Bp)) = z := by
      funext i
      rcases i with _ | (_ | _ | _) <;> rfl
    apply linear_term_zero hn hf hd (by rwa [he] : point (z .ap) (blockA z) (blockB z) (z (.c .Bp)) ∈ Yset n)
      (v := H m * H k)
    intro r
    have hpt : point (z .ap) (r • blockA z) (blockB z) (r*z (.c .Bp)) =
        lowPoint z + r • point 0 (blockA z) 0 (z (.c .Bp)) := by
      funext i
      rcases i with _ | (_ | _ | _) <;> simp [lowPoint, point]
    rw [map_mul, map_mul, eval_entry, eval_entry, hpt, Matrix.mulVec_add, Matrix.mulVec_smul]
    change (L m + r * H m) * (L k + r * H k) = _
    linear_combination h0
  have he : F.val *ᵥ z = L + H := by
    unfold L H
    rw [← Matrix.mulVec_add]
    congr 1
    funext i
    rcases i with _ | (_ | _ | _) <;> simp [lowPoint, point, blockA, blockB]
  rw [he, Pi.add_apply]
  change L m * (L k + H k) = 0
  rcases mul_eq_zero.mp h0 with hm | hk
  · rw [hm, zero_mul]
  · simpa [hk] using h1

/-- Primality of the open graph separates the two factors in the preceding
test. The first factor vanishes on every low graph projection. -/
theorem low_graph_zero (hn : 4 ≤ n) {F : GLY} (hF : F ∈ linSymm I)
    {m k : YCoord n} (h : X m * X k ∈ I) {z : YCoord n → ℂ} (hz : z ∈ Yset n) :
    (F.val *ᵥ lowPoint z) m = 0 := by
  classical
  let p : YCoord n → MvPolynomial (YCoord n) ℂ := fun j => if High j then 0 else X j
  have he (y : YCoord n → ℂ) : (aeval (R := ℂ) y).comp (aeval p) = aeval (R := ℂ) (lowPoint y) := by
    ext j
    rcases j with _ | (_ | _ | _) <;> simp [p, High, point, lowPoint, blockB]
  have hp : (Yideal n).IsPrime := by
    rw [StairTC.YnFacts.Yideal_eq_ker]
    exact RingHom.ker_isPrime _
  have hm : aeval p (linSubst F (X m)) * linSubst F (X k) ∈ Yideal n := by
    apply mem_vanishingIdeal_iff.mpr
    intro y hy
    rw [map_mul, ← AlgHom.comp_apply, he, eval_entry, eval_entry]
    exact low_mul hn hF h hy
  have hh := mem_vanishingIdeal_iff.mp ((hp.mem_or_mem hm).resolve_right (image_not_mem hn hF k)) z hz
  rwa [← AlgHom.comp_apply, he, eval_entry] at hh

/-- Varying the graph pivot at B = 1 gives the whole a-axis.
Every B then occurs in the remaining low coordinates. -/
theorem high_low_zero (hn : 4 ≤ n) {F : GLY} (hF : F ∈ linSymm I)
    (m : YCoord n) (hm : High m) (a : ℂ) (B : Mat) :
    (F.val *ᵥ point a 0 B 0) m = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, X m * X k ∈ I := by
    rcases m with _ | (⟨i,j⟩ | _ | _)
    · contradiction
    · exact ⟨_, by rw [mul_comm]; exact bA_mem hn i j⟩
    · contradiction
    · let i : Fin n := ⟨0, by omega⟩
      exact ⟨_, bA_mem hn i i⟩
  let x := (F.val *ᵥ point 1 0 0 0) m
  let y (D : Mat) := (F.val *ᵥ point 0 0 D 0) m
  have split (s : ℂ) (D : Mat) : (F.val *ᵥ point s 0 D 0) m = s * x + y D := by
    have he : point s 0 D 0 = s • point 1 0 0 0 + point 0 0 D 0 := by
      funext i
      rcases i with _ | (_ | _ | _) <;> simp [point]
    rw [he, Matrix.mulVec_add, Matrix.mulVec_smul]
    rfl
  have h (D : Mat) (b : ℂ) (hb : b ≠ 0) : (-D.det / b^2) * x + y D = 0 := by
    rw [← split]
    exact low_graph_zero hn hF hk (graph_mem D hb)
  have h₁ : -x + y 1 = 0 := by simpa using h 1 1 one_ne_zero
  have h₂ : (-1/4)*x + y 1 = 0 := by
    simpa [show (2:ℂ)^2 = 4 by norm_num] using h 1 2 (by norm_num)
  have hx : x = 0 := by linear_combination (4/3) * (h₂ - h₁)
  rw [split]
  simpa [hx] using h B 1 one_ne_zero

/-- On the high coordinates a symmetry is determined by its restriction
to the high subspace. -/
theorem high_restrict (hn : 4 ≤ n) {F : GLY} (hF : F ∈ linSymm I)
    (z : YCoord n → ℂ) {m : YCoord n} (hm : High m) :
    (F.val *ᵥ z) m = (F.val *ᵥ point 0 (blockA z) 0 (z (.c .Bp))) m := by
  have he : z = point (z .ap) 0 (blockB z) 0 + point 0 (blockA z) 0 (z (.c .Bp)) := by
    funext i
    rcases i with _ | (_ | _ | _) <;> simp [point, blockA, blockB]
  conv_lhs => rw [he, Matrix.mulVec_add, Pi.add_apply, high_low_zero hn hF _ hm, zero_add]

/-- If the A part of the output vanishes, the input A matrix is a
multiple of the A part of the inverse image of the b-axis. -/
theorem input_line (hn : 4 ≤ n) {F : GLY} (hF : F ∈ linSymm I)
    (z : YCoord n → ℂ) (h : blockA (F.val *ᵥ z) = 0) :
    blockA z = (F.val *ᵥ z) (.c .Bp) • blockA ((F⁻¹).val *ᵥ point 0 0 0 1) := by
  have hp (b : ℂ) : point 0 (0 : Mat) 0 b = b • point 0 0 0 1 := by
    funext i
    rcases i with _ | (_ | _ | _) <;> simp [point]
  ext i j
  have he := high_restrict hn ((linSymm I).inv_mem hF) (F.val *ᵥ z)
    (m := .c (.A i j)) trivial
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec,
    h, hp, Matrix.mulVec_smul] at he
  exact he

/-- Each nonzero singular adjugate test with nonzero b output must lie on
the same line, by the bA equations. -/
theorem test_line (hn : 4 ≤ n) {F : GLY} (hF : F ∈ linSymm I)
    {A : Mat} (ha : SingularAdjugate A)
    (hb : (F.val *ᵥ point 0 A 0 0) (.c .Bp) ≠ 0) :
    A = (F.val *ᵥ point 0 A 0 0) (.c .Bp) • blockA ((F⁻¹).val *ᵥ point 0 0 0 1) := by
  obtain ⟨B, c, hd, hc, he⟩ := ha
  have hz : ConePoint (point 0 B.adjugate B 0) := fun _ _ => singular_component hn B hd
  have hw := hz.map hF
  have hp : point 0 (c • A) 0 0 = c • point 0 A 0 0 := by
    funext i
    rcases i with _ | (_ | _ | _) <;> simp [point]
  apply input_line hn hF (point 0 A 0 0)
  ext i j
  have hx := hw (bA_mem hn i j) ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))
  rw [map_mul, aeval_X, aeval_X, high_restrict hn hF _ (m := .c .Bp) trivial,
    high_restrict hn hF (point 0 B.adjugate B 0) (m := .c (.A i j)) trivial] at hx
  change (F.val *ᵥ point 0 B.adjugate 0 0) (.c .Bp) *
    (F.val *ᵥ point 0 B.adjugate 0 0) (.c (.A i j)) = 0 at hx
  rw [he, hp, Matrix.mulVec_smul] at hx
  simpa [hc, hb, blockA] using hx

/-- A nonzero b coefficient at a matrix unit would put that unit and
either a neighboring unit or their sum on a single line. -/
theorem b_unit_zero (hn : 4 ≤ n) {F : GLY} (hF : F ∈ linSymm I) (i j : Fin n) :
    (F.val *ᵥ point 0 (Matrix.single i j 1) 0 0) (.c .Bp) = 0 := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  obtain ⟨k, hk⟩ := exists_ne j
  by_contra hb
  let C := blockA ((F⁻¹).val *ᵥ point 0 0 0 1)
  have hc : C i k = 0 := by
    have he := congrFun (congrFun (test_line hn hF (unit_test i j) hb) i) k
    simpa [C, single_apply, Ne.symm hk, hb, eq_comm] using he
  have h0 : (F.val *ᵥ point 0 (Matrix.single i k 1) 0 0) (.c .Bp) = 0 := by
    by_contra h
    have he := congrFun (congrFun (test_line hn hF (unit_test i k) h) i) k
    unfold C at hc
    rw [Matrix.smul_apply, smul_eq_mul, hc, mul_zero, Matrix.single_apply_same] at he
    exact one_ne_zero he
  have hp : point 0 (Matrix.single i j 1 + Matrix.single i k (1:ℂ)) 0 0 =
      point 0 (Matrix.single i j 1) 0 0 + point 0 (Matrix.single i k 1) 0 0 := by
    funext m
    rcases m with _ | (_ | _ | _) <;> simp [point]
  have he := congrFun (congrFun (test_line hn hF (row_test i j k (Ne.symm hk))
    (by rw [hp, Matrix.mulVec_add, Pi.add_apply, h0, add_zero]; exact hb)) i) k
  unfold C at hc
  rw [Matrix.smul_apply, smul_eq_mul, hc, mul_zero, Matrix.add_apply, Matrix.single_apply_of_col_ne _ _ (Ne.symm hk),
    Matrix.single_apply_same, zero_add] at he
  exact one_ne_zero he

/-- On all inputs the b coordinate transforms by a scalar. -/
theorem b_scalar (hn : 4 ≤ n) {F : GLY} (hF : F ∈ linSymm I) (z : YCoord n → ℂ) :
    (F.val *ᵥ z) (.c .Bp) = z (.c .Bp) * (F.val *ᵥ point 0 0 0 1) (.c .Bp) := by
  have he : point 0 (blockA z) 0 (z (.c .Bp)) =
      (∑ i, ∑ j, blockA z i j • point 0 (Matrix.single i j 1) 0 0) +
        z (.c .Bp) • point 0 0 0 1 := by
    funext m
    rcases m with _ | (_ | _ | _) <;>
      simp [point, Finset.sum_apply, Matrix.single_apply, ite_and, mul_ite]
  rw [high_restrict hn hF _ (m := .c .Bp) trivial, he, Matrix.mulVec_add]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, b_unit_zero hn hF, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add]

/-- The multiplier of b is a unit, by invertibility. -/
theorem b_scalar_ne_zero (hn : 4 ≤ n) {F : GLY} (hF : F ∈ linSymm I) :
    (F.val *ᵥ point 0 0 0 1) (.c .Bp) ≠ 0 := by
  let z := point 0 (0 : Mat) 0 1
  have he := b_scalar hn hF ((F⁻¹).val *ᵥ z)
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec] at he
  intro h0
  rw [h0, mul_zero] at he
  exact one_ne_zero he

/-- The induced map on A is obtained by restriction to the A subspace. -/
def onA (F : GLY) : Mat →ₗ[ℂ] Mat where
  toFun A := blockA (F.val *ᵥ point 0 A 0 0)
  map_add' A B := by
    have he : point 0 (A+B) 0 0 = point 0 A 0 0 + point 0 B 0 0 := by
      funext m
      rcases m with _ | (_ | _ | _) <;> simp [point]
    rw [he, Matrix.mulVec_add]; rfl
  map_smul' r A := by
    have he : point 0 (r • A) 0 0 = r • point 0 A 0 0 := by
      funext m
      rcases m with _ | (_ | _ | _) <;> simp [point]
    rw [he, Matrix.mulVec_smul]; rfl

/-- The A projection of a linear symmetry depends on A alone. -/
theorem blockA_image (hn : 4 ≤ n) {F : GLY} (hF : F ∈ linSymm I) (z : YCoord n → ℂ) :
    blockA (F.val *ᵥ z) = onA F (blockA z) := by
  have hz : ConePoint (point 0 (0 : Mat) 0 1) := fun _ _ => first_component hn 0
  have hw := hz.map hF
  have hp : point 0 (blockA z) 0 (z (.c .Bp)) =
      point 0 (blockA z) 0 0 + z (.c .Bp) • point 0 0 0 1 := by
    funext m
    rcases m with _ | (_ | _ | _) <;> simp [point]
  ext i j
  have he := hw (bA_mem hn i j) ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))
  rw [map_mul, aeval_X, aeval_X] at he
  have h0 := (mul_eq_zero.mp he).resolve_left (b_scalar_ne_zero hn hF)
  change (F.val *ᵥ z) (.c (.A i j)) = _
  rw [high_restrict hn hF _ (m := .c (.A i j)) trivial, hp, Matrix.mulVec_add,
    Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, h0, smul_zero, add_zero]
  rfl

/-- The inverse symmetry induces the inverse map on A. -/
theorem onA_inverse (hn : 4 ≤ n) {F : GLY} (hF : F ∈ linSymm I) (A : Mat) :
    onA F⁻¹ (onA F A) = A := by
  have he := blockA_image hn ((linSymm I).inv_mem hF) (F.val *ᵥ point 0 A 0 0)
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at he
  exact he.symm

/-- The rank-at-most-one equations, in the coordinates of the matrix model. -/
def RankOneCone (A : Mat) : Prop := ∀ i j k l, A i j * A k l = A i l * A k j

/-- The induced map on A preserves the rank-at-most-one locus whenever
the tangent cone has the quadratic presentation. -/
theorem onA_rankOne (hn : 4 ≤ n) (hp : QuadricPresentation n) {F : GLY}
    (hF : F ∈ linSymm I) {A : Mat} (ha : RankOneCone A) : RankOneCone (onA F A) := by
  let z := point 0 A 0 0
  have hz : Relations (z .ap) (blockA z) (blockB z) (z (.c .Bp)) := by
    change Relations 0 A 0 0
    exact ⟨zero_smul _ _, by simp, by simp, ha⟩
  have hf := (hp ℂ z).mpr hz
  have hy : ∀ f ∈ I, aeval (F.val *ᵥ z) f = (0 : ℂ) := by
    have he : (aeval (R := ℂ) z).comp (linSubst F) = aeval (R := ℂ) (F.val *ᵥ z) := by
      ext i
      simp [Matrix.mulVec, dotProduct]
    intro f h
    rw [← he, AlgHom.comp_apply]
    exact hf _ ((show (I).map (linSubst F) ≤ I from hF) (Ideal.mem_map_of_mem _ h))
  have h := (hp ℂ _).mp hy
  rw [blockA_image hn hF] at h
  exact h.2.2.2

end
end UnionCorr.StripCone
