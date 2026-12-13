import StanleyConj.ZetaStripHamiltonians

/-!
# The full linear stabilizer of the hook matrix cone

For every n ≥ 4, we prove both implications of the normal form in
§§2–3 of `notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e, 12 December 2026). The lower
bound uses a dilation of the graph and the shear derivations. This
proves a statement about all complex linear symmetries of the scheme
cone without using the proposed generators of the ideal in §4.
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
local notation "T" => (Polynomial.X : Polynomial ℂ)
local notation "K" => (Polynomial.C : ℂ →+* Polynomial ℂ)
local notation "Pair" => Option (Fin n × Fin n)


/-- The weights of the normalized pivot action with scalars v and w.
The weight on B is the product of the two pivot weights. -/
def pivotFactor (v w : ℂ) : YCoord n → ℂ
  | .ap => v
  | .c .Bp => w
  | .c (.A _ _) => 1
  | .c (.B _ _) => v*w

/-- A common dilation by c makes the pivot action preserve the graph
if the adjugate weights match. The determinant weights then match too. -/
theorem scaled_graph (hn : 4 ≤ n) {v w c : ℂ} (hw : w ≠ 0) (hc : c ≠ 0)
    (h : (c * (v*w))^(n-1) = c * (c*w)) {z : YCoord n → ℂ} (hz : z ∈ Yset n) :
    (fun m => (c * pivotFactor v w m) * z m) ∈ Yset n := by
  let r := c * (v*w)
  have he : matBY (fun m => (c * pivotFactor v w m) * z m) = r • matBY z := rfl
  have h' : r^n = c*v * (c*w)^2 := by
    calc
      r^n = r^(n-1) * r := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ = c*v * (c*w)^2 := by dsimp [r]; rw [h]; ring
  refine ⟨mul_ne_zero (mul_ne_zero hc hw) hz.1, fun i j => ?_, ?_⟩
  · rw [he, adjugate_smul, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul]
    simp only [pivotFactor, hz.2.1]
    rw [show r^(n-1) = c * (c*w) from h]
    field_simp [hz.1]
  · rw [he, det_smul, Fintype.card_fin, h']
    simp only [pivotFactor, hz.2.2]
    field_simp [hz.1]

/-- The required graph dilation exists over ℂ because the exponent n − 3
is positive. -/
theorem exists_graph_scale (hn : 4 ≤ n) {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (c * (v*w))^(n-1) = c * (c*w) := by
  obtain ⟨c, h⟩ := IsAlgClosed.exists_pow_nat_eq (w / (v*w)^(n-1)) (n := n-3) (by omega)
  have hc : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow (show n-3 ≠ 0 by omega)] at h
    exact div_ne_zero hw (pow_ne_zero _ (mul_ne_zero hv hw)) h.symm
  refine ⟨c, hc, ?_⟩
  have he : c^(n-1) = c^(n-3) * c^2 := by rw [← pow_add, show n-3+2 = n-1 by omega]
  rw [mul_pow, he, h]
  field_simp

/-- Homotheties preserve the tangent ideal degree by degree. -/
theorem dilation_mem (s : ℂ) {f : PolyY} (hf : f ∈ I) :
    aeval (fun m => C s * (X m : PolyY)) f ∈ I := by
  rw [← sum_homogeneousComponent f, map_sum]
  refine (I).sum_mem fun d _ => ?_
  rw [dilate_eval _ _ (homogeneousComponent_mem _ _), aeval_X_left]
  exact (I).mul_mem_left _ (component_mem hf d)

/-- Dividing out the common dilation leaves the two independent pivot
scalars acting on the cone. -/
theorem pivot_mem (hn : 4 ≤ n) {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    {f : PolyY} (hf : f ∈ I) :
    aeval (fun m => C (pivotFactor v w m) * (X m : PolyY)) f ∈ I := by
  obtain ⟨c, hc, he⟩ := exists_graph_scale hn hv hw
  let x := fun m => C (c * pivotFactor v w m) * (X m : PolyY)
  have hx : (Yideal n).map (aeval x) ≤ Yideal n := by
    rw [MonSymm.map_le_iff]
    intro g hg
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    rw [compose_eval]
    simp only [x, map_mul, aeval_X, aeval_C]
    exact mem_vanishingIdeal_iff.mp hg _ (scaled_graph hn hw hc he hz)
  have ht := tangentConeIdeal_map_le (aeval (R := ℂ) x) (fun m => by
    rw [aeval_X]
    exact (isHomogeneous_C _ (c * pivotFactor v w m)).mul (isHomogeneous_X ℂ m)) _ _ hx
  have hf' := dilation_mem c⁻¹ (ht (Ideal.mem_map_of_mem _ hf))
  rw [compose_eval] at hf'
  have heq : (fun m => aeval (fun i => C c⁻¹ * (X i : PolyY)) (x m)) =
      fun m => C (pivotFactor v w m) * (X m : PolyY) := by
    funext m
    simp only [x, map_mul, algHom_C, algebraMap_eq, aeval_X]
    rw [← mul_assoc, mul_right_comm (C c), ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  rwa [heq] at hf'

/-- Applying the pivot action first multiplies b by w, so the subsequent
translation of B must have coefficient w⁻¹ N. -/
theorem transform_mem (hn : 4 ≤ n) {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    {R : Mat →ₗ[ℂ] Mat} (hr : MinorShear R) (l : Mat →ₗ[ℂ] ℂ) (N : Mat)
    {f : PolyY} (hf : f ∈ I) : aeval (transform v w R l N X) f ∈ I := by
  have hs := shear_mem (shear_stationary R l (w⁻¹ • N))
    (velocity_mem hn hr l (w⁻¹ • N)) hf
  have hp := pivot_mem hn hv hw hs
  rw [compose_eval] at hp
  let x := fun m => C (pivotFactor v w m) * (X m : PolyY)
  have he : (fun m => aeval x (X m + shearField R l (w⁻¹ • N) m)) =
      transform v w R l N X := by
    funext m
    rcases m with _ | (_ | _ | _) <;>
      simp [x, shearField, transform, pivotFactor, extendedForm, extendedShear,
        blockA, algebraMap_eq, algHom_C]
    rw [mul_assoc, mul_left_comm (C w) (X _), ← mul_assoc (C w),
      ← map_mul, mul_inv_cancel₀ hw, map_one, one_mul]
  rwa [he] at hp

/-- All normalized blocks with nonzero pivots and alternating shear tensor
preserve the full tangent ideal, independently of a generating set. -/
theorem HasBlocks.sufficient {H : GLY} {v w : ℂ} {Q R : Mat →ₗ[ℂ] Mat}
    {l : Mat →ₗ[ℂ] ℂ} {N : Mat} (h : HasBlocks H v w Q R l N) (hn : 4 ≤ n)
    (hv : v ≠ 0) (hw : w ≠ 0) (hq : ∀ B, Q B = (v*w) • B) (hr : MinorShear R) :
    H ∈ linSymm I := by
  change (I).map (linSubst H) ≤ I
  rw [MonSymm.map_le_iff]
  intro f hf
  have he := AlgHom.congr_fun (h.eval_transform hq (X : YCoord n → PolyY)) f
  rw [AlgHom.comp_apply, aeval_X_left] at he
  change linSubst H f = _ at he
  rw [he]
  exact transform_mem hn hv hw hr l N hf

/-- Every strip normal form acts on the scheme cone for n ≥ 4. -/
theorem StripNormalForm.sufficient (hn : 4 ≤ n) {F : GLY} (hF : StripNormalForm F) :
    F ∈ linSymm I := by
  obtain ⟨E, H, v, w, R, l, N, hE, rfl, hv, hw, hr, h⟩ := hF
  exact (linSymm I).mul_mem hE.mem_linSymm (h.sufficient hn hv hw (fun _ => rfl) hr)

/-- **Full linear stabilizer of the hook matrix cone.** For n ≥ 4, a complex
linear automorphism preserves the scheme tangent cone of Y at zero if and
only if it is a normalized block transformation followed by changes of
bases and optional simultaneous transposition. In the normalized map A
is fixed, a ↦ va + ℓ(A), b ↦ wb and B ↦ vwB + R(A) + bN. Both pivot
scalars are nonzero and the tensor of R alternates separately in the row
and column pairs. This is the matrix classification of §§2–3 of
`notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e, 12 December 2026), with n = C + 1 for strips. -/
theorem mem_linSymm_iff_normalForm (hn : 4 ≤ n) (F : GLY) :
    F ∈ linSymm I ↔ StripNormalForm F :=
  ⟨stripNormalForm_of_mem hn, StripNormalForm.sufficient hn⟩

end
end UnionCorr.StripCone
