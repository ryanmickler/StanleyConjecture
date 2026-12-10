import StanleyConj.KTTMatrix
import Mathlib.Tactic.Module

/-!
# The Schur complement map on `Y`, at the points

This file proves the matrix identities behind the Schur complement map of the variety `Y_n`
and its inverse, at the points with `b ≠ 0`, for a matrix `B` in blocks. Here `Y_n` is the
closure of the set of `(a, A, B, b)`, with `a, b ∈ ℂ` and `A`, `B` square matrices of size `n`,
such that `b ≠ 0`, `b A = adj(B)` and `a b² = -det B`. The identities are used for
`UnionCorr.Zeta.SchurTCw` in `KTTSchurTC.lean`.

**Sources.** Ours, unpublished.
* `ktt_tangent_cones_note.tex` (version of 8 December 2026), Lemma 2.2, which cites
* `union_correspondence_note.tex` (note of 6 and 7 December 2026, with Appendix F of 9 December),
  Lemma 12.1 and its proof.

The declarations:
* `IsY a A B b`: `b ≠ 0`, `b A = adj(B)`, `a b² = -det B`, the defining conditions of the dense
  subset of `Y`, for matrices indexed by any finite type.
* `adjugate_fromBlocks_of`: the four blocks of the adjugate of a block matrix with an invertible
  first block.
* `IsY.schur`: the Schur complement map, with denominators cleared by an element of the torus of
  `Y_n`: `(a δ^{n-1}, δ^{n-2} A₂₂, δ S, b)`, `δ = det B₁₁`, `S = B₂₂ - B₂₁ B₁₁⁻¹ B₁₂`.
* `IsY.bad`: the blocks `A₂₁`, `A₁₂`, `A₁₁` in terms of the others, multiplied by `δ`.
* `IsY.unschur`: the inverse map, with denominators cleared by an element of the torus of `Y_n`
  and the substitution `B₁₂ = δ W₁₂`.
-/

open Matrix

namespace UnionCorr

namespace KTT

section Ring

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- For an invertible square matrix `A`, `adj(A) = det(A) A⁻¹`. -/
theorem adjugate_eq_det_smul_invOf (A : Matrix m m R) [Invertible A] :
    A.adjugate = A.det • ⅟A := by
  have h := congrArg (fun M => M * ⅟A) (adjugate_mul A)
  rw [Matrix.mul_invOf_cancel_right, Matrix.smul_mul, Matrix.one_mul] at h
  exact h

/-- The four blocks of the adjugate of a block matrix with an invertible first block: block `22`
is `det(A) adj(S)`, and the others are determined by `adj(M) M = M adj(M) = det M`. -/
theorem adjugate_fromBlocks_of (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) [Invertible A] (X₁₁ : Matrix m m R) (X₁₂ : Matrix m n R)
    (X₂₁ : Matrix n m R) (X₂₂ : Matrix n n R)
    (h22 : X₂₂ = A.det • (D - C * ⅟A * B).adjugate)
    (h21 : X₂₁ * A + X₂₂ * C = 0) (h12 : A * X₁₂ + B * X₂₂ = 0)
    (h11 : X₁₁ * A + X₁₂ * C = (fromBlocks A B C D).det • 1) :
    (fromBlocks A B C D).adjugate = fromBlocks X₁₁ X₁₂ X₂₁ X₂₂ := by
  obtain ⟨Z₁₁, Z₁₂, Z₂₁, Z₂₂, hZ⟩ : ∃ (Z₁₁ : Matrix m m R) (Z₁₂ : Matrix m n R)
      (Z₂₁ : Matrix n m R) (Z₂₂ : Matrix n n R),
      (fromBlocks A B C D).adjugate = fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂ :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have hZ22 : Z₂₂ = X₂₂ := by
    rw [h22]
    ext i j
    have h1 := adjugate_fromBlocks₂₂ A B C D i j
    rw [hZ, fromBlocks_apply₂₂] at h1
    rw [h1, Matrix.smul_apply, smul_eq_mul]
  have hl := adjugate_mul (fromBlocks A B C D)
  have hr := mul_adjugate (fromBlocks A B C D)
  rw [hZ, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_inj] at hl hr
  obtain ⟨hl11, -, hl21, -⟩ := hl
  obtain ⟨-, hr12, -, -⟩ := hr
  rw [smul_zero] at hl21 hr12
  have hZ21 : Z₂₁ = X₂₁ := by
    have h : Z₂₁ * A = X₂₁ * A := by
      rw [hZ22] at hl21
      rw [eq_neg_of_add_eq_zero_left hl21, eq_neg_of_add_eq_zero_left h21]
    have h' := congrArg (fun M => M * ⅟A) h
    simpa only [Matrix.mul_invOf_cancel_right] using h'
  have hZ12 : Z₁₂ = X₁₂ := by
    have h : A * Z₁₂ = A * X₁₂ := by
      rw [hZ22] at hr12
      rw [eq_neg_of_add_eq_zero_left hr12, eq_neg_of_add_eq_zero_left h12]
    have h' := congrArg (fun M => ⅟A * M) h
    simpa only [Matrix.invOf_mul_cancel_left] using h'
  have hZ11 : Z₁₁ = X₁₁ := by
    have h : Z₁₁ * A = X₁₁ * A := by
      rw [hZ12] at hl11
      rw [eq_sub_of_add_eq hl11, eq_sub_of_add_eq h11]
    have h' := congrArg (fun M => M * ⅟A) h
    simpa only [Matrix.mul_invOf_cancel_right] using h'
  rw [hZ, hZ11, hZ12, hZ21, hZ22]

end Ring

section Points

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The conditions `b ≠ 0`, `b A = adj(B)` and `a b² = -det B` on `(a, A, B, b)`, for square
matrices indexed by a finite type. They define the dense subset of `Y_n` whose closure is `Y_n`. -/
def IsY {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℂ) (A B : Matrix ι ι ℂ) (b : ℂ) : Prop :=
  b ≠ 0 ∧ b • A = B.adjugate ∧ a * b ^ 2 = -B.det

/-- If `IsY a A B b`, then `A B = B A = -a b · 1`. -/
theorem IsY.mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ℂ} {A B : Matrix ι ι ℂ}
    (h : IsY a A B b) : A * B = (-(a * b)) • (1 : Matrix ι ι ℂ) ∧
      B * A = (-(a * b)) • (1 : Matrix ι ι ℂ) := by
  obtain ⟨hb, hA, ha⟩ := h
  have h1 : b • (A * B) = b • ((-(a * b)) • (1 : Matrix ι ι ℂ)) := by
    rw [← Matrix.smul_mul, hA, adjugate_mul, smul_smul]
    congr 1
    linear_combination ha
  have h2 : b • (B * A) = b • ((-(a * b)) • (1 : Matrix ι ι ℂ)) := by
    rw [← Matrix.mul_smul, hA, mul_adjugate, smul_smul]
    congr 1
    linear_combination ha
  exact ⟨smul_right_injective _ hb h1, smul_right_injective _ hb h2⟩

variable {a b : ℂ} {A₁₁ : Matrix m m ℂ} {A₁₂ : Matrix m n ℂ} {A₂₁ : Matrix n m ℂ}
  {A₂₂ : Matrix n n ℂ} {B₁₁ : Matrix m m ℂ} {B₁₂ : Matrix m n ℂ} {B₂₁ : Matrix n m ℂ}
  {B₂₂ : Matrix n n ℂ}

/-- The blocks `A₂₁`, `A₁₂`, `A₁₁` of a point of `Y`, multiplied by `δ = det B₁₁`, in terms of the
other coordinates. -/
theorem IsY.bad (h : IsY a (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) b) :
    B₁₁.det • A₂₁ + A₂₂ * B₂₁ * B₁₁.adjugate = 0 ∧
    B₁₁.det • A₁₂ + B₁₁.adjugate * B₁₂ * A₂₂ = 0 ∧
    B₁₁.det • A₁₁ + ((a * b) • (1 : Matrix m m ℂ) + A₁₂ * B₂₁) * B₁₁.adjugate = 0 := by
  obtain ⟨hl, hr⟩ := h.mul_eq
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_inj] at hl hr
  obtain ⟨hl11, -, hl21, -⟩ := hl
  obtain ⟨-, hr12, -, -⟩ := hr
  rw [smul_zero] at hl21 hr12
  refine ⟨?_, ?_, ?_⟩
  · have e : B₁₁.det • A₂₁ = A₂₁ * B₁₁ * B₁₁.adjugate := by
      rw [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    rw [e, ← Matrix.add_mul, hl21, Matrix.zero_mul]
  · have e : B₁₁.det • A₁₂ = B₁₁.adjugate * (B₁₁ * A₁₂) := by
      rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [e, Matrix.mul_assoc, ← Matrix.mul_add, hr12, Matrix.mul_zero]
  · have e : B₁₁.det • A₁₁ = A₁₁ * B₁₁ * B₁₁.adjugate := by
      rw [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    rw [e, ← Matrix.add_mul]
    have e2 : A₁₁ * B₁₁ + ((a * b) • (1 : Matrix m m ℂ) + A₁₂ * B₂₁) = 0 := by
      rw [add_comm ((a * b) • (1 : Matrix m m ℂ)), ← add_assoc, hl11]
      module
    rw [e2, Matrix.zero_mul]

/- Proof (source). `union_correspondence_note.tex`, proof of Lemma 12.1, which
`ktt_tangent_cones_note.tex` cites as its Lemma 2.2:

Let $S:=B_{22}-B_{21}B_{11}^{-1}B_{12}$. Then $\det B=\det B_{11}\det S$, and the block
of $\adj(B)=\det(B)B^{-1}$ in position $(2,2)$ is $\det(B_{11})\adj(S)$. So for
$b_p\ne0$ the image lies in $Y_{s-\rho}$, with $b_p':=b_p/\det B_{11}$,
$A_{22}=\adj(S)/b_p'$ and $a_p\det B_{11}=-\det(S)/b_p'^2$.

The Lean statement is this one composed with the element of the torus of $Y_n$ that multiplies
$(a_p', A', B', b_p')$ by $(\delta^{n-2}, \delta^{n-2}, \delta, \delta)$, $\delta = \det B_{11}$,
so that the map is polynomial: with $b A_{22} = \delta \operatorname{adj}(S)$ and
$a b^2 = -\delta \det S$, one has
$b\,\delta^{n-2} A_{22} = \delta^{n-1}\operatorname{adj}(S) = \operatorname{adj}(\delta S)$ and
$a\,\delta^{n-1} b^2 = -\delta^n \det S = -\det(\delta S)$. -/
/-- **The Schur complement map on `Y`.** Let `(a, A, B, b)` satisfy `IsY` for block matrices
`A = (A_{ij})`, `B = (B_{ij})`, with `δ = det B₁₁ ≠ 0` and at least two indices in the second
block, of size `k`. Then `(a δ^{k-1}, δ^{k-2} A₂₂, δ B₂₂ - B₂₁ adj(B₁₁) B₁₂, b)` satisfies `IsY`.
The third entry is `δ S` for the Schur complement `S = B₂₂ - B₂₁ B₁₁⁻¹ B₁₂`. -/
theorem IsY.schur (h : IsY a (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) (fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) b)
    (hδ : B₁₁.det ≠ 0) (hn : 2 ≤ Fintype.card n) :
    IsY (a * B₁₁.det ^ (Fintype.card n - 1)) (B₁₁.det ^ (Fintype.card n - 2) • A₂₂)
      (B₁₁.det • B₂₂ - B₂₁ * B₁₁.adjugate * B₁₂) b := by
  haveI : Invertible B₁₁ := invertibleOfIsUnitDet _ (IsUnit.mk0 _ hδ)
  obtain ⟨hb, hA, ha⟩ := h
  have hS : B₁₁.det • B₂₂ - B₂₁ * B₁₁.adjugate * B₁₂ = B₁₁.det • (B₂₂ - B₂₁ * ⅟B₁₁ * B₁₂) := by
    rw [adjugate_eq_det_smul_invOf, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  have hA22 : b • A₂₂ = B₁₁.det • (B₂₂ - B₂₁ * ⅟B₁₁ * B₁₂).adjugate := by
    ext i j
    have h1 := congrFun (congrFun hA (Sum.inr i)) (Sum.inr j)
    rw [adjugate_fromBlocks₂₂, Matrix.smul_apply, fromBlocks_apply₂₂] at h1
    rw [Matrix.smul_apply, Matrix.smul_apply, h1, smul_eq_mul]
  rw [det_fromBlocks₁₁] at ha
  have e1 : Fintype.card n - 1 = Fintype.card n - 2 + 1 := by omega
  have e2 : Fintype.card n = Fintype.card n - 2 + 2 := by omega
  refine ⟨hb, ?_, ?_⟩
  · rw [hS, adjugate_smul, smul_comm, hA22, e1, pow_succ, smul_smul]
  · rw [hS, det_smul]
    conv_rhs => rw [e2]
    rw [e1]
    linear_combination B₁₁.det ^ (Fintype.card n - 2 + 1) * ha

/- Proof (source). `union_correspondence_note.tex`, proof of Lemma 12.1:

The other blocks of $A=\det(B)B^{-1}/b_p$ are
\[
  A_{11}=-a_p'b_p'B_{11}^{-1}+B_{11}^{-1}B_{12}A_{22}B_{21}B_{11}^{-1},\qquad
  A_{12}=-B_{11}^{-1}B_{12}A_{22},\qquad A_{21}=-A_{22}B_{21}B_{11}^{-1},
\]
with $a_p'=a_p\det B_{11}$, which gives the inverse map.

The Lean statement is the inverse map applied to
$(\delta^2 a', \delta A', S', b'/\delta;\ B_{11},\ \delta W_{12},\ W_{21})$, $\delta = \det B_{11}$,
so that it is polynomial: the first four are a point of $Y_n$ when $(a', A', S', b')$ is one, and
$B_{12} = \delta W_{12}$ is a change of coordinates where $\delta \ne 0$. The Lean proof does not
use $B^{-1}$, which need not exist: it determines the blocks of $\operatorname{adj}(B)$ from
block `22` and $\operatorname{adj}(B) B = B \operatorname{adj}(B) = \det B$
(`adjugate_fromBlocks_of`). -/
/-- **The inverse of the Schur complement map.** Let `(a', A', S', b')` satisfy `IsY`, let `B` be
a square matrix with `δ = det B ≠ 0`, and let `W₁₂`, `W₂₁` be matrices of matching sizes. Then
`IsY` holds for `a' δ`, the matrix in blocks
`(-a' b' adj(B) + adj(B) W₁₂ A' W₂₁ adj(B), -δ adj(B) W₁₂ A'; -A' W₂₁ adj(B), δ A')`,
the matrix in blocks `(B, δ W₁₂; W₂₁, S' + W₂₁ adj(B) W₁₂)`, and `b'`. -/
theorem IsY.unschur {a' b' : ℂ} {A' S' : Matrix n n ℂ} (h : IsY a' A' S' b') (B : Matrix m m ℂ)
    (W₁₂ : Matrix m n ℂ) (W₂₁ : Matrix n m ℂ) (hδ : B.det ≠ 0) :
    IsY (a' * B.det)
      (fromBlocks
        ((-(a' * b')) • B.adjugate + B.adjugate * W₁₂ * A' * W₂₁ * B.adjugate)
        (-(B.det • (B.adjugate * W₁₂ * A')))
        (-(A' * W₂₁ * B.adjugate))
        (B.det • A'))
      (fromBlocks B (B.det • W₁₂) W₂₁ (S' + W₂₁ * B.adjugate * W₁₂)) b' := by
  haveI : Invertible B := invertibleOfIsUnitDet _ (IsUnit.mk0 _ hδ)
  obtain ⟨hb, hA, ha⟩ := h
  have hS : S' + W₂₁ * B.adjugate * W₁₂ - W₂₁ * ⅟B * (B.det • W₁₂) = S' := by
    rw [adjugate_eq_det_smul_invOf, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
    abel
  have hdet : (fromBlocks B (B.det • W₁₂) W₂₁ (S' + W₂₁ * B.adjugate * W₁₂)).det =
      B.det * S'.det := by
    rw [det_fromBlocks₁₁, hS]
  have hdS : S'.det = -(a' * b' ^ 2) := by rw [ha, neg_neg]
  refine ⟨hb, ?_, ?_⟩
  · rw [fromBlocks_smul]
    symm
    apply adjugate_fromBlocks_of
    · rw [hS, smul_comm, hA]
    · have e1 : A' * W₂₁ * B.adjugate * B = B.det • (A' * W₂₁) := by
        rw [Matrix.mul_assoc (A' * W₂₁), adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
      rw [Matrix.smul_mul, Matrix.neg_mul, e1, Matrix.smul_mul, Matrix.smul_mul]
      module
    · have e2 : B * (B.adjugate * W₁₂ * A') = B.det • (W₁₂ * A') := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul,
          Matrix.one_mul, Matrix.smul_mul]
      rw [Matrix.mul_smul, Matrix.mul_neg, Matrix.mul_smul, e2, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_smul]
      module
    · have e3 : B.adjugate * W₁₂ * A' * W₂₁ * B.adjugate * B =
          B.det • (B.adjugate * W₁₂ * A' * W₂₁) := by
        rw [Matrix.mul_assoc (B.adjugate * W₁₂ * A' * W₂₁), adjugate_mul, Matrix.mul_smul,
          Matrix.mul_one]
      rw [Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, adjugate_mul, e3, Matrix.smul_mul,
        Matrix.neg_mul, Matrix.smul_mul, hdet, hdS]
      module
  · rw [hdet]
    linear_combination B.det * ha

end Points

end KTT

end UnionCorr
