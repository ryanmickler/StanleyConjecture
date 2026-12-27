import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The open part of `Y_{a,b}` in blocks: the Schur complement

Matrix identities for the rank reduction of Codex, `bdd_hook_germ.md`, §4 (`52e4bc7`, 13
December 2026, unpublished and ours). The open part of `Y_{a,b}` consists of the pairs of
square matrices `A`, `B` of size `p = a + b + 1` and scalars `U`, `V` with

`UV ≠ 0`, `AB = BA = UV · 1`, `det A = (-1)^p U (UV)^b`.

`IsY b A B U V` is this condition for matrices indexed by any finite type, with the exponent `b`
as a parameter. This file proves, for such a quadruple:

* `IsY.det_right`, `IsY.swap`: `det B = (-1)^p V (UV)^a`, so the condition is symmetric under the
  exchange of `(A, U, a)` with `(B, V, b)`;
* `IsY.scale`: the scaling `(t^{2b+1} A, t^{2a+1} B, t^p U, t^p V)` preserves the condition;
* `IsY.schur`: if `A` and `B` are in blocks and the first block `A₁₁` of `A` is invertible, then
  the Schur complement `A₂₂ - A₂₁ A₁₁⁻¹ A₁₂`, the block `B₂₂` and the scalars
  `(-1)^m U / det A₁₁`, `(-1)^m V det A₁₁` satisfy the condition with the same exponent `b`, where
  `m` is the size of `A₁₁`. This is the first elimination of §4 of the note;
* `IsY.unschur`: the inverse construction, from a quadruple on the second block, an invertible
  matrix `α` and two rectangular matrices `P`, `Q`;
* `IsY.fwd`, `IsY.bwd`: the two eliminations of §4 together and their inverse, for matrices in
  blocks indexed by `m ⊕ (k ⊕ n)`, composed with the scaling so that all entries are polynomials
  in the entries of the given matrices (`schurNum`, `unA`, `unB`);
* `isY_submatrix_iff`: the condition after reordering rows and columns.

These are statements about points. The polynomial maps and the tangent cones are in
`HookRibbonBlockMaps.lean`.
-/

open Matrix

namespace SymFun.HookRibbon

variable {ι m k n : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
  [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n]

/-- The condition of the open part of `Y_{a,b}` on a pair of square matrices and two scalars:
`UV ≠ 0`, `AB = BA = UV · 1` and `det A = (-1)^p U (UV)^b`, where `p` is the size of the
matrices. The exponent `b` is a parameter; `a` is determined by `p = a + b + 1`. -/
def IsY (b : ℕ) (A B : Matrix ι ι ℂ) (U V : ℂ) : Prop :=
  U * V ≠ 0 ∧ A * B = (U * V) • (1 : Matrix ι ι ℂ) ∧ B * A = (U * V) • (1 : Matrix ι ι ℂ) ∧
    A.det = (-1) ^ Fintype.card ι * U * (U * V) ^ b

variable {a b : ℕ} {A B : Matrix ι ι ℂ} {U V : ℂ}

theorem IsY.left_ne (h : IsY b A B U V) : U ≠ 0 := left_ne_zero_of_mul h.1

theorem IsY.right_ne (h : IsY b A B U V) : V ≠ 0 := right_ne_zero_of_mul h.1

/-- The determinant of the second matrix: `det B = (-1)^p V (UV)^a`. -/
theorem IsY.det_right (h : IsY b A B U V) (hc : Fintype.card ι = a + b + 1) :
    B.det = (-1) ^ Fintype.card ι * V * (U * V) ^ a := by
  obtain ⟨hz, hAB, -, hdet⟩ := h
  have hU : U ≠ 0 := left_ne_zero_of_mul hz
  have hmul : A.det * B.det = (U * V) ^ Fintype.card ι := by
    rw [← det_mul, hAB, det_smul, det_one, mul_one]
  have hs : ((-1 : ℂ) ^ Fintype.card ι) * (-1) ^ Fintype.card ι = 1 := by
    rw [← mul_pow]
    norm_num
  have hne : (-1 : ℂ) ^ Fintype.card ι * U * (U * V) ^ b ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hU) (pow_ne_zero _ hz)
  rw [hdet] at hmul
  apply mul_left_cancel₀ hne
  have e : (U * V) ^ Fintype.card ι = (U * V) ^ a * (U * V) ^ b * (U * V) := by
    rw [hc]
    ring
  rw [hmul, e]
  linear_combination (-(U * V) ^ a * (U * V) ^ b * (U * V)) * hs

/-- The condition is symmetric: exchange `A` with `B`, `U` with `V` and `a` with `b`. -/
theorem IsY.swap (h : IsY b A B U V) (hc : Fintype.card ι = a + b + 1) : IsY a B A V U := by
  have hd := h.det_right hc
  obtain ⟨hz, hAB, hBA, -⟩ := h
  refine ⟨by rwa [mul_comm], by rwa [mul_comm V U], by rwa [mul_comm V U], ?_⟩
  rw [hd, mul_comm V U]

/-- The scaling `(t^{2b+1} A, t^{2a+1} B, t^p U, t^p V)` with `t ≠ 0` preserves the condition. -/
theorem IsY.scale (h : IsY b A B U V) (hc : Fintype.card ι = a + b + 1) {t : ℂ} (ht : t ≠ 0) :
    IsY b (t ^ (2 * b + 1) • A) (t ^ (2 * a + 1) • B) (t ^ (a + b + 1) * U)
      (t ^ (a + b + 1) * V) := by
  obtain ⟨hz, hAB, hBA, hdet⟩ := h
  have e : t ^ (2 * b + 1) * t ^ (2 * a + 1) * (U * V) =
      t ^ (a + b + 1) * U * (t ^ (a + b + 1) * V) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := mul_ne_zero (pow_ne_zero (a + b + 1) ht) (pow_ne_zero (a + b + 1) ht)
    have h2 := mul_ne_zero this hz
    convert h2 using 1
    ring
  · rw [smul_mul_smul_comm, hAB, smul_smul, e]
  · rw [smul_mul_smul_comm, hBA, smul_smul, ← e]
    congr 1
    ring
  · rw [det_smul, hdet, hc]
    ring

section Schur

variable {A₁₁ : Matrix m m ℂ} {A₁₂ : Matrix m n ℂ} {A₂₁ : Matrix n m ℂ} {A₂₂ : Matrix n n ℂ}
  {B₁₁ : Matrix m m ℂ} {B₁₂ : Matrix m n ℂ} {B₂₁ : Matrix n m ℂ} {B₂₂ : Matrix n n ℂ}

/-- **The Schur complement of an invertible first block.** Let `(A, B, U, V)` satisfy `IsY b` with
`A`, `B` in blocks and `det A₁₁ ≠ 0`. Then `IsY b` holds for the Schur complement
`A₂₂ - A₂₁ A₁₁⁻¹ A₁₂`, the block `B₂₂` and the scalars `(-1)^m U / det A₁₁`, `(-1)^m V det A₁₁`,
with `m` the size of `A₁₁`. (Codex, `bdd_hook_germ.md`, §4, first elimination.) -/
theorem IsY.schur (h : IsY b (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) U V)
    (hδ : A₁₁.det ≠ 0) :
    IsY b (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂) B₂₂ ((-1) ^ Fintype.card m * U / A₁₁.det)
      ((-1) ^ Fintype.card m * V * A₁₁.det) := by
  obtain ⟨hz, hAB, hBA, hdet⟩ := h
  have : Invertible A₁₁ := invertibleOfIsUnitDet _ (IsUnit.mk0 _ hδ)
  have hs : ((-1 : ℂ) ^ Fintype.card m) * (-1) ^ Fintype.card m = 1 := by
    rw [← mul_pow]
    norm_num
  have hUV : (-1) ^ Fintype.card m * U / A₁₁.det * ((-1) ^ Fintype.card m * V * A₁₁.det) =
      U * V := by
    field_simp
    linear_combination (U * V) * hs
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_inj] at hAB hBA
  obtain ⟨-, hAB12, -, hAB22⟩ := hAB
  obtain ⟨-, -, hBA21, hBA22⟩ := hBA
  simp only [smul_zero] at hAB12 hBA21
  have hinv : A₁₁⁻¹ * A₁₁ = 1 := Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hδ)
  have hinv' : A₁₁ * A₁₁⁻¹ = 1 := Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hδ)
  have e12 : A₁₂ * B₂₂ = -(A₁₁ * B₁₂) := eq_neg_of_add_eq_zero_right hAB12
  have e21 : B₂₂ * A₂₁ = -(B₂₁ * A₁₁) := eq_neg_of_add_eq_zero_right hBA21
  refine ⟨by rwa [hUV], ?_, ?_, ?_⟩
  · rw [hUV, Matrix.sub_mul, Matrix.mul_assoc (A₂₁ * A₁₁⁻¹), e12, Matrix.mul_neg, sub_neg_eq_add,
      Matrix.mul_assoc A₂₁, ← Matrix.mul_assoc A₁₁⁻¹, hinv, Matrix.one_mul, add_comm]
    exact hAB22
  · rw [hUV, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e21, Matrix.neg_mul,
      Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc B₂₁, hinv', Matrix.mul_one, add_comm]
    exact hBA22
  · have hd := det_fromBlocks₁₁ A₁₁ A₁₂ A₂₁ A₂₂
    rw [hdet, Fintype.card_sum, Matrix.invOf_eq_nonsing_inv] at hd
    rw [hUV]
    apply mul_left_cancel₀ hδ
    rw [← hd]
    field_simp
    ring

end Schur

/-! ## The formulas, over a commutative ring -/

section Formulas

variable {R : Type*} [CommRing R]

/-- The Schur complement of the first block with the denominator cleared:
`det(M₁₁) M₂₂ - M₂₁ adj(M₁₁) M₁₂`. -/
def schurNum (M : Matrix (m ⊕ n) (m ⊕ n) R) : Matrix n n R :=
  M.toBlocks₁₁.det • M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁.adjugate * M.toBlocks₁₂

/-- The matrix with first block `α`, off-diagonal blocks `αP` and `Qα`, and Schur complement
`S`. -/
def unA (α : Matrix m m R) (P : Matrix m n R) (Q : Matrix n m R) (S : Matrix n n R) :
    Matrix (m ⊕ n) (m ⊕ n) R :=
  fromBlocks α (α * P) (Q * α) (S + Q * α * P)

/-- The matrix `c adj(α) + P B Q`, `-P B`, `-B Q`, `B` in blocks. For `c det α = UV` it is `UV`
times the inverse of `unA α P Q S` when `S B = UV`. -/
def unB (c : R) (α : Matrix m m R) (P : Matrix m n R) (Q : Matrix n m R) (B : Matrix n n R) :
    Matrix (m ⊕ n) (m ⊕ n) R :=
  fromBlocks (c • α.adjugate + P * B * Q) (-(P * B)) (-(B * Q)) B

variable {R' : Type*} [CommRing R'] (f : R →+* R')

/-- A ring homomorphism applied entrywise commutes with sums of matrices. The lemmas `mm_*` are
the forms of the Mathlib lemmas on `Matrix.map` for a ring homomorphism. -/
theorem mm_add {k l : Type*} (A B : Matrix k l R) : (A + B).map f = A.map f + B.map f :=
  Matrix.map_add f (map_add f) A B

theorem mm_sub {k l : Type*} (A B : Matrix k l R) : (A - B).map f = A.map f - B.map f :=
  Matrix.map_sub f (map_sub f) A B

theorem mm_neg {k l : Type*} (A : Matrix k l R) : (-A).map f = -A.map f := by
  ext i j
  simp

theorem mm_smul {k l : Type*} (r : R) (A : Matrix k l R) : (r • A).map f = f r • A.map f := by
  ext i j
  simp

theorem mm_mul {k l o : Type*} [Fintype l] (A : Matrix k l R) (B : Matrix l o R) :
    (A * B).map f = A.map f * B.map f :=
  Matrix.map_mul

theorem mm_adj (A : Matrix m m R) : A.adjugate.map f = (A.map f).adjugate :=
  RingHom.map_adjugate f A

theorem mm_det (A : Matrix m m R) : f A.det = (A.map f).det :=
  RingHom.map_det f A

omit [Fintype m] in
theorem mm_one : (1 : Matrix m m R).map f = 1 :=
  Matrix.map_one f (map_zero f) (map_one f)

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem toBlocks₁₁_map (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    (M.map f).toBlocks₁₁ = M.toBlocks₁₁.map f := rfl

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem toBlocks₁₂_map (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    (M.map f).toBlocks₁₂ = M.toBlocks₁₂.map f := rfl

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem toBlocks₂₁_map (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    (M.map f).toBlocks₂₁ = M.toBlocks₂₁.map f := rfl

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem toBlocks₂₂_map (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    (M.map f).toBlocks₂₂ = M.toBlocks₂₂.map f := rfl

omit [Fintype n] [DecidableEq n] in
theorem schurNum_map (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    (schurNum M).map f = schurNum (M.map f) := by
  simp only [schurNum, mm_sub, mm_smul, mm_mul, mm_adj, mm_det, toBlocks₁₁_map, toBlocks₁₂_map,
    toBlocks₂₁_map, toBlocks₂₂_map]

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem unA_map (α : Matrix m m R) (P : Matrix m n R) (Q : Matrix n m R) (S : Matrix n n R) :
    (unA α P Q S).map f = unA (α.map f) (P.map f) (Q.map f) (S.map f) := by
  simp only [unA, fromBlocks_map, mm_mul, mm_add]

omit [DecidableEq n] in
theorem unB_map (c : R) (α : Matrix m m R) (P : Matrix m n R) (Q : Matrix n m R)
    (B : Matrix n n R) :
    (unB c α P Q B).map f = unB (f c) (α.map f) (P.map f) (Q.map f) (B.map f) := by
  simp only [unB, fromBlocks_map, mm_mul, mm_add, mm_neg, mm_smul, mm_adj]

end Formulas

section Points

theorem neg_one_pow_mul_self (N : ℕ) : ((-1 : ℂ) ^ N) * (-1) ^ N = 1 := by
  rw [← mul_pow]
  norm_num

/-- `IsY.schur` for a matrix that is not written in blocks, in terms of `schurNum`. -/
theorem IsY.schur' {A B : Matrix (m ⊕ n) (m ⊕ n) ℂ} (h : IsY b A B U V)
    (hδ : A.toBlocks₁₁.det ≠ 0) :
    IsY b (A.toBlocks₁₁.det⁻¹ • schurNum A) B.toBlocks₂₂
      ((-1) ^ Fintype.card m * U / A.toBlocks₁₁.det)
      ((-1) ^ Fintype.card m * V * A.toBlocks₁₁.det) := by
  have h' : IsY b (fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂)
      (fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂) U V := by
    rwa [fromBlocks_toBlocks, fromBlocks_toBlocks]
  have h1 := h'.schur hδ
  have e : A.toBlocks₁₁.det⁻¹ • schurNum A =
      A.toBlocks₂₂ - A.toBlocks₂₁ * A.toBlocks₁₁⁻¹ * A.toBlocks₁₂ := by
    rw [schurNum, Matrix.inv_def, Ring.inverse_eq_inv', smul_sub, smul_smul, inv_mul_cancel₀ hδ,
      one_smul, Matrix.mul_smul, Matrix.smul_mul]
  rw [e]
  exact h1

/-- **The inverse of the Schur complement map.** Let `(S, B', U', V')` satisfy `IsY b`, let `α` be
a square matrix with `det α ≠ 0`, let `P`, `Q` be matrices of matching sizes and let
`c det α = U'V'`. Then `IsY b` holds for the matrices `unA α P Q S`, `unB c α P Q B'` and the
scalars `(-1)^m U' det α`, `(-1)^m V' / det α`, with `m` the size of `α`. -/
theorem IsY.unschur {S B' : Matrix n n ℂ} {U' V' : ℂ} (h : IsY b S B' U' V') (α : Matrix m m ℂ)
    (P : Matrix m n ℂ) (Q : Matrix n m ℂ) (c : ℂ) (hδ : α.det ≠ 0) (hc : c * α.det = U' * V') :
    IsY b (unA α P Q S) (unB c α P Q B') ((-1) ^ Fintype.card m * U' * α.det)
      ((-1) ^ Fintype.card m * V' / α.det) := by
  obtain ⟨hz, hSB, hBS, hdet⟩ := h
  have hs := neg_one_pow_mul_self (Fintype.card m)
  have hUV : (-1) ^ Fintype.card m * U' * α.det * ((-1) ^ Fintype.card m * V' / α.det) =
      U' * V' := by
    field_simp
    linear_combination (U' * V') * hs
  have hSBQ : S * (B' * Q) = (U' * V') • Q := by
    rw [← Matrix.mul_assoc, hSB, Matrix.smul_mul, Matrix.one_mul]
  have hPBS : P * (B' * S) = (U' * V') • P := by
    rw [hBS, Matrix.mul_smul, Matrix.mul_one]
  have hαa : α * α.adjugate = α.det • (1 : Matrix m m ℂ) := mul_adjugate α
  have haα : α.adjugate * α = α.det • (1 : Matrix m m ℂ) := adjugate_mul α
  refine ⟨by rwa [hUV], ?_, ?_, ?_⟩
  · rw [hUV, unA, unB, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.mul_add, Matrix.mul_smul, hαa, smul_smul, hc, Matrix.mul_neg,
        Matrix.mul_assoc]
      abel
    · simp only [Matrix.mul_neg, Matrix.mul_assoc, smul_zero]
      abel
    · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_neg,
        Matrix.mul_assoc, hαa, smul_smul, hc, Matrix.mul_one, hSBQ, smul_zero]
      abel
    · simp only [Matrix.mul_neg, Matrix.add_mul, Matrix.mul_assoc, hSB]
      abel
  · rw [hUV, unA, unB, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.add_mul, Matrix.smul_mul, haα, smul_smul, hc, Matrix.neg_mul,
        Matrix.mul_assoc]
      abel
    · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.neg_mul,
        Matrix.mul_assoc, smul_zero]
      rw [← Matrix.mul_assoc α.adjugate, haα]
      simp only [Matrix.smul_mul, Matrix.one_mul, smul_smul, hc, hPBS]
      abel
    · simp only [Matrix.neg_mul, Matrix.mul_assoc, smul_zero]
      abel
    · simp only [Matrix.neg_mul, Matrix.mul_add, Matrix.mul_assoc, hBS]
      abel
  · have : Invertible α := invertibleOfIsUnitDet _ (IsUnit.mk0 _ hδ)
    have e : S + Q * α * P - Q * α * ⅟α * (α * P) = S := by
      rw [Matrix.mul_assoc (Q * α), ← Matrix.mul_assoc (⅟α), invOf_mul_self, Matrix.one_mul,
        add_sub_cancel_right]
    rw [unA, det_fromBlocks₁₁, e, hdet, hUV, Fintype.card_sum]
    linear_combination (-(α.det * (-1) ^ Fintype.card n * U' * (U' * V') ^ b)) * hs

/-- **The two eliminations, with denominators cleared.** Let `A`, `B` be in blocks indexed by
`m ⊕ (k ⊕ n)`, with `n` of size `a + b + 1`, and let `(A, B, U, V)` satisfy `IsY (b + |k|)`. Put
`δ_α = det A₁₁` and `δ_β = det B₂₂`, the determinants of the first block of `A` and of the first
block of the second diagonal block of `B`, and assume both are nonzero. Then `IsY b` holds for
the last block of `schurNum A` and for `schurNum` of the second diagonal block of `B`, multiplied
by the stated powers of `δ_α`, `δ_β`, and the scalars `± δ_α^{a+b} δ_β^{a+b+2} U`,
`± δ_α^{a+b+2} δ_β^{a+b} V` with the sign `(-1)^{|m| + |k|}`. (Codex, `bdd_hook_germ.md`, §4: both
eliminations, followed by the scaling `IsY.scale` with `t = δ_α δ_β`.) -/
theorem IsY.fwd {A B : Matrix (m ⊕ (k ⊕ n)) (m ⊕ (k ⊕ n)) ℂ}
    (h : IsY (b + Fintype.card k) A B U V) (hn : Fintype.card n = a + b + 1)
    (hα : A.toBlocks₁₁.det ≠ 0) (hβ : B.toBlocks₂₂.toBlocks₁₁.det ≠ 0) :
    IsY b
      ((A.toBlocks₁₁.det ^ (2 * b) * B.toBlocks₂₂.toBlocks₁₁.det ^ (2 * b + 1)) •
        (schurNum A).toBlocks₂₂)
      ((A.toBlocks₁₁.det ^ (2 * a + 1) * B.toBlocks₂₂.toBlocks₁₁.det ^ (2 * a)) •
        schurNum B.toBlocks₂₂)
      ((-1) ^ (Fintype.card m + Fintype.card k) * A.toBlocks₁₁.det ^ (a + b) *
        B.toBlocks₂₂.toBlocks₁₁.det ^ (a + b + 2) * U)
      ((-1) ^ (Fintype.card m + Fintype.card k) * A.toBlocks₁₁.det ^ (a + b + 2) *
        B.toBlocks₂₂.toBlocks₁₁.det ^ (a + b) * V) := by
  have h1 := h.schur' hα
  have hc1 : Fintype.card (k ⊕ n) = a + (b + Fintype.card k) + 1 := by
    rw [Fintype.card_sum, hn]
    ring
  have h2 := h1.swap hc1
  have h3 := h2.schur' hβ
  have hc2 : Fintype.card n = b + a + 1 := by
    rw [hn]
    ring
  have h4 := h3.swap hc2
  have h5 := h4.scale hn (mul_ne_zero hα hβ)
  have e1 : (A.toBlocks₁₁.det ^ (2 * b) * B.toBlocks₂₂.toBlocks₁₁.det ^ (2 * b + 1)) •
      (schurNum A).toBlocks₂₂ = (A.toBlocks₁₁.det * B.toBlocks₂₂.toBlocks₁₁.det) ^ (2 * b + 1) •
        (A.toBlocks₁₁.det⁻¹ • schurNum A).toBlocks₂₂ := by
    have : (A.toBlocks₁₁.det⁻¹ • schurNum A).toBlocks₂₂ =
        A.toBlocks₁₁.det⁻¹ • (schurNum A).toBlocks₂₂ := rfl
    rw [this, smul_smul]
    congr 1
    field_simp
    ring
  have e2 : (A.toBlocks₁₁.det ^ (2 * a + 1) * B.toBlocks₂₂.toBlocks₁₁.det ^ (2 * a)) •
      schurNum B.toBlocks₂₂ = (A.toBlocks₁₁.det * B.toBlocks₂₂.toBlocks₁₁.det) ^ (2 * a + 1) •
        (B.toBlocks₂₂.toBlocks₁₁.det⁻¹ • schurNum B.toBlocks₂₂) := by
    rw [smul_smul]
    congr 1
    field_simp
    ring
  have e3 : (-1) ^ (Fintype.card m + Fintype.card k) * A.toBlocks₁₁.det ^ (a + b) *
      B.toBlocks₂₂.toBlocks₁₁.det ^ (a + b + 2) * U =
      (A.toBlocks₁₁.det * B.toBlocks₂₂.toBlocks₁₁.det) ^ (a + b + 1) *
        ((-1) ^ Fintype.card k * ((-1) ^ Fintype.card m * U / A.toBlocks₁₁.det) *
          B.toBlocks₂₂.toBlocks₁₁.det) := by
    field_simp
    ring
  have e4 : (-1) ^ (Fintype.card m + Fintype.card k) * A.toBlocks₁₁.det ^ (a + b + 2) *
      B.toBlocks₂₂.toBlocks₁₁.det ^ (a + b) * V =
      (A.toBlocks₁₁.det * B.toBlocks₂₂.toBlocks₁₁.det) ^ (a + b + 1) *
        ((-1) ^ Fintype.card k * ((-1) ^ Fintype.card m * V * A.toBlocks₁₁.det) /
          B.toBlocks₂₂.toBlocks₁₁.det) := by
    field_simp
    ring
  rw [e1, e2, e3, e4]
  exact h5

/-- **The inverse of the two eliminations, with denominators cleared.** Let `(A'', B'', U'', V'')`
satisfy `IsY b` on `n` of size `a + b + 1`, let `α`, `β` be square matrices with nonzero
determinants and let `P₁`, `Q₁`, `P₂`, `Q₂` be matrices of matching sizes. With
`t = det α det β`, apply `IsY.scale`, then `IsY.unschur` to the second matrix with `(β, P₂, Q₂)`,
then `IsY.unschur` to the first matrix with `(α, P₁, Q₁)`. The result satisfies
`IsY (b + |k|)` on `m ⊕ (k ⊕ n)`, and all its entries are polynomials in the data. -/
theorem IsY.bwd {A'' B'' : Matrix n n ℂ} {U'' V'' : ℂ} (h : IsY b A'' B'' U'' V'')
    (hn : Fintype.card n = a + b + 1) (α : Matrix m m ℂ) (β : Matrix k k ℂ)
    (P₁ : Matrix m (k ⊕ n) ℂ) (Q₁ : Matrix (k ⊕ n) m ℂ) (P₂ : Matrix k n ℂ) (Q₂ : Matrix n k ℂ)
    (hα : α.det ≠ 0) (hβ : β.det ≠ 0) :
    IsY (b + Fintype.card k)
      (unA α P₁ Q₁
        (unB (α.det ^ (2 * (a + b + 1)) * β.det ^ (2 * (a + b) + 1) * (U'' * V'')) β P₂ Q₂
          ((α.det * β.det) ^ (2 * b + 1) • A'')))
      (unB (α.det ^ (2 * (a + b) + 1) * β.det ^ (2 * (a + b + 1)) * (U'' * V'')) α P₁ Q₁
        (unA β P₂ Q₂ ((α.det * β.det) ^ (2 * a + 1) • B'')))
      ((-1) ^ (Fintype.card m + Fintype.card k) * α.det ^ (a + b + 2) * β.det ^ (a + b) * U'')
      ((-1) ^ (Fintype.card m + Fintype.card k) * α.det ^ (a + b) * β.det ^ (a + b + 2) *
        V'') := by
  have hs := neg_one_pow_mul_self (Fintype.card k)
  have h1 := h.scale hn (mul_ne_zero hα hβ)
  have h2 := h1.swap hn
  have hc₂ : α.det ^ (2 * (a + b + 1)) * β.det ^ (2 * (a + b) + 1) * (U'' * V'') * β.det =
      (α.det * β.det) ^ (a + b + 1) * V'' * ((α.det * β.det) ^ (a + b + 1) * U'') := by
    ring
  have h3 := h2.unschur β P₂ Q₂ _ hβ hc₂
  have hc1 : Fintype.card (k ⊕ n) = b + Fintype.card k + a + 1 := by
    rw [Fintype.card_sum, hn]
    ring
  have h4 := h3.swap hc1
  have hc₁ : α.det ^ (2 * (a + b) + 1) * β.det ^ (2 * (a + b + 1)) * (U'' * V'') * α.det =
      (-1) ^ Fintype.card k * ((α.det * β.det) ^ (a + b + 1) * U'') / β.det *
        ((-1) ^ Fintype.card k * ((α.det * β.det) ^ (a + b + 1) * V'') * β.det) := by
    field_simp
    linear_combination (-(α.det ^ (2 * (a + b) + 1) * β.det ^ (2 * (a + b + 1)) * (U'' * V'') *
      α.det)) * hs
  have h5 := h4.unschur α P₁ Q₁ _ hα hc₁
  have e3 : (-1) ^ (Fintype.card m + Fintype.card k) * α.det ^ (a + b + 2) * β.det ^ (a + b) *
      U'' = (-1) ^ Fintype.card m * ((-1) ^ Fintype.card k *
        ((α.det * β.det) ^ (a + b + 1) * U'') / β.det) * α.det := by
    field_simp
    ring
  have e4 : (-1) ^ (Fintype.card m + Fintype.card k) * α.det ^ (a + b) * β.det ^ (a + b + 2) *
      V'' = (-1) ^ Fintype.card m * ((-1) ^ Fintype.card k *
        ((α.det * β.det) ^ (a + b + 1) * V'') * β.det) / α.det := by
    field_simp
    ring
  rw [e3, e4]
  exact h5

/-- **Reordering rows and columns.** For bijections `e₁`, `e₂` from `κ` to `ι`, the condition
`IsY b` holds for `(A, B, U, V)` exactly when it holds for the matrices with rows and columns
reordered, `A` by `(e₁, e₂)` and `B` by `(e₂, e₁)`, and the scalars `sU`, `sV`, where `s` is the
sign of the permutation `e₂⁻¹ e₁` of `κ`. -/
theorem isY_submatrix_iff {κ : Type*} [Fintype κ] [DecidableEq κ] (e₁ e₂ : κ ≃ ι) :
    IsY b (A.submatrix e₁ e₂) (B.submatrix e₂ e₁)
        (((Equiv.Perm.sign (e₁.trans e₂.symm) : ℤ) : ℂ) * U)
        (((Equiv.Perm.sign (e₁.trans e₂.symm) : ℤ) : ℂ) * V) ↔ IsY b A B U V := by
  set s : ℂ := ((Equiv.Perm.sign (e₁.trans e₂.symm) : ℤ) : ℂ) with hs
  have hss : s * s = 1 := by
    have h1 : ((Equiv.Perm.sign (e₁.trans e₂.symm) : ℤˣ) : ℤ) *
        (Equiv.Perm.sign (e₁.trans e₂.symm) : ℤˣ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [hs]
    exact_mod_cast h1
  have hs0 : s ≠ 0 := left_ne_zero_of_mul (hss.symm ▸ one_ne_zero)
  have hUV : s * U * (s * V) = U * V := by linear_combination (U * V) * hss
  have key (M : Matrix ι ι ℂ) (c : ℂ) (e : κ ≃ ι) :
      M.submatrix e e = c • (1 : Matrix κ κ ℂ) ↔ M = c • (1 : Matrix ι ι ℂ) := by
    constructor
    · intro h
      ext i j
      have := congrFun (congrFun h (e.symm i)) (e.symm j)
      simpa [Matrix.one_apply] using this
    · rintro rfl
      ext i j
      simp [Matrix.one_apply]
  have hdet : (A.submatrix e₁ e₂).det = s * A.det := by
    have e : A.submatrix e₁ e₂ = (A.submatrix e₂ e₂).submatrix (e₁.trans e₂.symm) id := by
      ext i j
      simp
    rw [e, Matrix.det_permute, Matrix.det_submatrix_equiv_self]
  unfold IsY
  rw [hUV, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, key, key, hdet,
    Fintype.card_congr e₁]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h
    apply mul_left_cancel₀ hs0
    rw [h]
    ring
  · intro h
    rw [h]
    ring

end Points

end SymFun.HookRibbon
