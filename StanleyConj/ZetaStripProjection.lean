import StanleyConj.ZetaStripGroup

/-!
# Reduction to the action on A

In §3 of `notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e, 12 December 2026), the component
argument gives several invariant spaces. It suffices to determine the action
on A. Once A is fixed, the two arcs, the first component and singular
adjugates force all other zero blocks. No presentation of the ideal is needed.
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

/-- A symmetry fixes the A block pointwise as a coordinate projection. -/
def FixesA (F : GLY) : Prop :=
  ∀ a A B b, blockA (F.val *ᵥ point a A B b) = A

/-- A test on a single invertible B determines the value of any linear
form on the a-axis, by varying the square of b. -/
private theorem two_pivots {V : Type} [AddCommGroup V] [Module ℂ V] (x y : V)
    (h₁ : (-1 : ℂ) • x + y = 0) (h₂ : (-1/4 : ℂ) • x + y = 0) : x = 0 := by
  have h : ((-1 : ℂ) - -1/4) • x = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_right_cancel (h₁.trans h₂.symm)
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

/-- The graph point obtained by choosing B and a nonzero b. -/
theorem graph_mem (B : Mat) {b : ℂ} (hb : b ≠ 0) :
    point (-B.det / b^2) (b⁻¹ • B.adjugate) B b ∈ Yset n := by
  have he : matBY (point (-B.det / b^2) (b⁻¹ • B.adjugate) B b) = B := rfl
  refine ⟨hb, fun i j => ?_, ?_⟩ <;> rw [he] <;> simp [point, div_eq_inv_mul]

/-- The normalized b output vanishes on the low coordinates of every
graph point whose A matrix is nonzero. -/
theorem FixesA.low_b {F : GLY} (h : FixesA F) (hn : 4 ≤ n) (hF : F ∈ linSymm I)
    {a b : ℂ} {A B : Mat} (hz : point a A B b ∈ Yset n) (ha : A ≠ 0) :
    (F.val *ᵥ point a 0 B 0) (.c .Bp) = 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h0
    exact ha (Matrix.ext h0)
  have hf := (show (I).map (linSubst F) ≤ I from hF)
    (Ideal.mem_map_of_mem _ (bA_mem hn i j))
  have hh : (linSubst F (X (.c .Bp) * X (.c (.A i j)))).IsHomogeneous 2 := by
    rw [map_mul]
    exact (linSubst_X_isHomogeneous _ _).mul (linSubst_X_isHomogeneous _ _)
  apply (mul_eq_zero.mp (show (F.val *ᵥ point a 0 B 0) (.c .Bp) * A i j = 0 from ?_)).resolve_right hij
  apply linear_term_zero hn hf hh hz (v := (F.val *ᵥ point 0 A 0 b) (.c .Bp) * A i j)
  intro r
  have he : point a (r • A) B (r*b) = point a 0 B 0 + r • point 0 A 0 b := by
    funext m
    rcases m with _ | (_ | _ | _) <;> simp [point]
  have hev (z : YCoord n → ℂ) (m : YCoord n) :
      aeval z (linSubst F (X m)) = (F.val *ᵥ z) m := by simp [mulVec, dotProduct]
  rw [map_mul, map_mul, hev, hev]
  have hA := congrFun (congrFun (h a (r • A) B (r*b)) i) j
  unfold blockA at hA
  rw [hA, he, Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Any complex matrix is a difference of a scalar matrix and an
invertible matrix, by avoiding the roots of the characteristic polynomial. -/
theorem exists_shift (B : Mat) : ∃ t : ℂ, (t • (1 : Mat) - B).det ≠ 0 := by
  by_contra! he
  apply B.charpoly_monic.ne_zero
  apply Polynomial.funext
  intro t
  rw [Matrix.eval_charpoly, Polynomial.eval_zero, show Matrix.scalar (Fin n) t = t • (1 : Mat) by
    rw [Matrix.smul_one_eq_diagonal]; rfl]
  exact he t

/-- The most general linear map fixing A. The scalar coordinates and B
may initially depend on every input. -/
def RawBlocks (F : GLY) (v w u t : ℂ) (l p k m : Mat →ₗ[ℂ] ℂ)
    (M N : Mat) (Q R : Mat →ₗ[ℂ] Mat) : Prop :=
  ∀ a A B b, F.val *ᵥ point a A B b =
    point (v*a + l A + p B + u*b) A (a • M + R A + Q B + b • N)
      (t*a + k A + m B + w*b)

/-- Restrict the input to one matrix summand and project to any output
coordinate. -/
private def entryMap (F : GLY) (c : ℂ) (i : YCoord n) : Mat →ₗ[ℂ] ℂ where
  toFun A := (F.val *ᵥ point 0 (c • A) ((1-c) • A) 0) i
  map_add' A B := by
    have h : point 0 (c • (A+B)) ((1-c) • (A+B)) 0 =
        point 0 (c • A) ((1-c) • A) 0 + point 0 (c • B) ((1-c) • B) 0 := by
      funext x
      rcases x with _ | (_ | _ | _) <;> simp [point, mul_add]
    rw [h, Matrix.mulVec_add]; rfl
  map_smul' r A := by
    have h : point 0 (c • (r • A)) ((1-c) • (r • A)) 0 =
        r • point 0 (c • A) ((1-c) • A) 0 := by
      funext x
      rcases x with _ | (_ | _ | _) <;> simp [point] <;> ring
    rw [h, Matrix.mulVec_smul]; rfl

/-- Project the same restriction to the B block. -/
private def matrixMap (F : GLY) (c : ℂ) : Mat →ₗ[ℂ] Mat where
  toFun A j i := entryMap F c (.c (.B j i)) A
  map_add' A B := by ext j i; exact map_add _ A B
  map_smul' r A := by ext j i; exact map_smul _ r A

/-- Every linear map fixing A has a decomposition into its remaining
matrix and scalar blocks. -/
theorem FixesA.raw {F : GLY} (h : FixesA F) :
    ∃ v w u t l p k m M N Q R, RawBlocks F v w u t l p k m M N Q R := by
  let x := F.val *ᵥ point 1 0 0 0
  let y := F.val *ᵥ point 0 0 0 1
  refine ⟨x .ap, y (.c .Bp), y .ap, x (.c .Bp), entryMap F 1 .ap, entryMap F 0 .ap,
    entryMap F 1 (.c .Bp), entryMap F 0 (.c .Bp), blockB x, blockB y, matrixMap F 0,
    matrixMap F 1, ?_⟩
  intro a A B b
  have he : F.val *ᵥ point a A B b = a • x + F.val *ᵥ point 0 A 0 0 +
      F.val *ᵥ point 0 0 B 0 + b • y := by
    have hp : point a A B b = a • point 1 0 0 0 + point 0 A 0 0 +
        point 0 0 B 0 + b • point 0 0 0 1 := by
      funext i
      rcases i with _ | (_ | _ | _) <;> simp [point]
    rw [hp, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
  funext j
  rcases j with _ | (⟨i,j⟩ | ⟨i,j⟩ | _)
  · rw [he]; simp [point, entryMap]; ring
  · exact congrFun (congrFun (h a A B b) i) j
  · rw [he]; simp [point, matrixMap, entryMap, blockB]; rfl
  · rw [he]; simp [point, entryMap]; ring

/-- The b output cannot involve a or B. -/
theorem RawBlocks.low_zero {F : GLY} {v w u t : ℂ} {l p k m : Mat →ₗ[ℂ] ℂ}
    {M N : Mat} {Q R : Mat →ₗ[ℂ] Mat}
    (hr : RawBlocks F v w u t l p k m M N Q R) (h : FixesA F)
    (hn : 4 ≤ n) (hF : F ∈ linSymm I) : t = 0 ∧ m = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have he (B : Mat) (hb : B.det ≠ 0) (b : ℂ) (hb' : b ≠ 0) :
      (-B.det / b^2) • t + m B = 0 := by
    have ha : B.adjugate ≠ 0 := by
      intro hh
      have hm := Matrix.adjugate_mul B
      rw [hh, zero_mul, eq_comm, smul_eq_zero] at hm
      exact (one_ne_zero : (1 : Mat) ≠ 0) (hm.resolve_left hb)
    have hu := h.low_b hn hF (graph_mem B hb') (smul_ne_zero (inv_ne_zero hb') ha)
    rw [hr] at hu
    simpa [point, mul_comm t] using hu
  have ht : t = 0 := two_pivots t (m 1)
    (by simpa using he 1 (by simp) 1 one_ne_zero)
    (by simpa [show (2:ℂ)^2 = 4 by norm_num] using he 1 (by simp) 2 (by norm_num))
  have hz (B : Mat) (hb : B.det ≠ 0) : m B = 0 := by simpa [ht] using he B hb 1 one_ne_zero
  refine ⟨ht, LinearMap.ext fun B => ?_⟩
  obtain ⟨s, hs⟩ := exists_shift B
  have hx := hz _ hs
  simpa [hz 1 (by simp)] using hx

/-- Every singular adjugate has zero b output once the low part has
been removed. Matrix units suffice to conclude that k is zero. -/
theorem RawBlocks.high_zero {F : GLY} {v w u : ℂ} {l p k : Mat →ₗ[ℂ] ℂ}
    {M N : Mat} {Q R : Mat →ₗ[ℂ] Mat}
    (hr : RawBlocks F v w u 0 l p k 0 M N Q R)
    (hn : 4 ≤ n) (hF : F ∈ linSymm I) : k = 0 := by
  have hu (i j : Fin n) : k (Matrix.single i j 1) = 0 := by
    obtain ⟨B, c, hb, hc, ha⟩ := unit_test i j
    have hz : ConePoint (point 0 B.adjugate B 0) := fun _ _ => singular_component hn B hb
    have hw := hz.map hF
    rw [hr, ha] at hw
    have he := hw (bA_mem hn i j)
      ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))
    simpa [point, hc, map_smul, -Matrix.smul_single] using he
  apply LinearMap.ext
  intro A
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have he := congrArg (fun c => A i j • c) (hu i j)
  rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one, smul_zero] at he
  exact he

/-- A nonzero output coordinate cannot vanish on all inputs to an
invertible matrix. -/
private theorem b_surjective (F : GLY) : ∃ a A B b, (F.val *ᵥ point a A B b) (.c .Bp) = 1 := by
  let y := point 0 (0 : Mat) 0 1
  let z := (F⁻¹).val *ᵥ y
  have hz : point (z .ap) (blockA z) (blockB z) (z (.c .Bp)) = z := by
    funext m
    rcases m with _ | (_ | _ | _) <;> rfl
  refine ⟨z .ap, blockA z, blockB z, z (.c .Bp), ?_⟩
  rw [hz]
  unfold z
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  rfl

/-- The first component eliminates the dependence of a on b and B,
since the output b is already a nonzero multiple of the input b. -/
theorem RawBlocks.first_zero {F : GLY} {v w u : ℂ} {l p : Mat →ₗ[ℂ] ℂ}
    {M N : Mat} {Q R : Mat →ₗ[ℂ] Mat}
    (hr : RawBlocks F v w u 0 l p 0 0 M N Q R)
    (hn : 4 ≤ n) (hF : F ∈ linSymm I) : w ≠ 0 ∧ u = 0 ∧ p = 0 := by
  have hw : w ≠ 0 := by
    obtain ⟨a, A, B, b, he⟩ := b_surjective F
    intro hw
    rw [hr] at he
    simp [point, hw] at he
  have he (B : Mat) : p B + u = 0 := by
    let i : Fin n := ⟨0, by omega⟩
    have hz : ConePoint (point 0 0 B 1) := fun _ _ => first_component hn B
    have hx := hz.map hF
    rw [hr] at hx
    have h0 := hx (productEquation_mem i i) (productEquation_degree i i)
    simpa [productEquation, point, hw] using h0
  have hu : u = 0 := by simpa using he 0
  exact ⟨hw, hu, LinearMap.ext fun B => by simpa [hu] using he B⟩

/-- The mixed equation at B = 1 for b = 1 and b = 2 forces the
coefficient of a in the B output to vanish. -/
theorem RawBlocks.last_zero {F : GLY} {v w : ℂ} {l : Mat →ₗ[ℂ] ℂ}
    {M N : Mat} {Q R : Mat →ₗ[ℂ] Mat}
    (hr : RawBlocks F v w 0 0 l 0 0 0 M N Q R)
    (hn : 4 ≤ n) (hF : F ∈ linSymm I) : M = 0 := by
  have hall (b : ℂ) (hb : b ≠ 0) :
      (-1/b^2) • M + (Q 1 - (v*w) • (1 : Mat)) = 0 := by
    have hz := graph_mem (1 : Mat) hb
    rw [det_one, adjugate_one] at hz
    ext i j
    let a := -1/b^2
    let A := b⁻¹ • (1 : Mat)
    obtain ⟨hf, hd⟩ := product_pullback hF i j
    have he : (A * (a • M + Q 1)) i j + (if i = j then v*a*(w*b) else 0) = 0 := by
      apply linear_term_zero hn hf hd hz
        (v := (A * R A) i j + (A * (b • N)) i j + if i = j then l A * (w*b) else 0)
      intro r
      rw [eval_product _ _ (hr _ _ _ _)]
      simp only [a, A, map_smul, LinearMap.zero_apply, zero_mul, zero_add, add_zero, mul_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      split <;> ring
    simp only [A, a, Matrix.smul_mul, one_mul, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Matrix.one_apply] at he ⊢
    by_cases hij : i = j <;> simp only [hij, ite_true, ite_false] at he ⊢ <;>
      field_simp at he ⊢ <;> linear_combination he
  exact two_pivots M (Q 1 - (v*w) • (1 : Mat))
    (by simpa using hall 1 one_ne_zero)
    (by simpa [show (2:ℂ)^2 = 4 by norm_num] using hall 2 (by norm_num))

/-- Fixing the A projection forces all of the remaining zero blocks
of a linear symmetry. -/
theorem FixesA.hasBlocks {F : GLY} (h : FixesA F) (hn : 4 ≤ n) (hF : F ∈ linSymm I) :
    ∃ v w Q R l N, v ≠ 0 ∧ w ≠ 0 ∧ HasBlocks F v w Q R l N := by
  obtain ⟨v, w, u, t, l, p, k, m, M, N, Q, R, hr⟩ := h.raw
  obtain ⟨rfl, rfl⟩ := hr.low_zero h hn hF
  obtain rfl := hr.high_zero hn hF
  obtain ⟨hw, rfl, rfl⟩ := hr.first_zero hn hF
  obtain rfl := hr.last_zero hn hF
  have hv : v ≠ 0 := by
    intro hv
    have h0 : F.val *ᵥ point 1 0 0 0 = 0 := by
      rw [hr]
      funext m
      rcases m with _ | (_ | _ | _) <;> simp [point, hv]
    have he := congrArg (fun x => (F⁻¹).val *ᵥ x) h0
    change (F⁻¹).val *ᵥ F.val *ᵥ point 1 0 0 0 = (F⁻¹).val *ᵥ 0 at he
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at he
    exact one_ne_zero (congrFun he .ap)
  refine ⟨v, w, Q, R, l, N, hv, hw, ?_⟩
  intro a A B b
  rw [hr]
  simp only [LinearMap.zero_apply, zero_mul, zero_add, add_zero, smul_zero]
  rw [add_comm (R A) (Q B), add_assoc]

/-- The remaining projection question asks whether the action on A alone
can be removed by a change of bases and optional transposition. -/
def ProjectionReduction (n : ℕ) : Prop :=
  ∀ F ∈ linSymm (tangentConeIdeal (Yideal n)),
    ∃ E : GL (YCoord n) ℂ, BasisChange E ∧ FixesA (E⁻¹ * F)

/-- Determining the A projection suffices for the entire block reduction. -/
theorem ProjectionReduction.blockReduction (hn : 4 ≤ n) (ha : ProjectionReduction n) :
    BlockReduction n := by
  intro F hF
  obtain ⟨E, he, hx⟩ := ha F hF
  have hh := (linSymm I).mul_mem ((linSymm I).inv_mem he.mem_linSymm) hF
  obtain ⟨v, w, Q, R, l, N, hv, hw, h⟩ := hx.hasBlocks hn hh
  exact ⟨E, E⁻¹ * F, v, w, Q, R, l, N, he, by simp, hv, hw, h⟩

/-- The normal form criterion only needs the reduction of the A projection
for the upper bound and the scheme presentation for the lower bound. -/
theorem mem_linSymm_iff_of_projection (hn : 4 ≤ n) (ha : ProjectionReduction n)
    (hp : QuadricPresentation n) (F : GLY) :
    F ∈ linSymm I ↔ StripNormalForm F :=
  mem_linSymm_iff_stripNormalForm hn (ha.blockReduction hn) hp F

end
end UnionCorr.StripCone
