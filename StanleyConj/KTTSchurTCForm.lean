import StanleyConj.KTTSchurTCBlock
import StanleyConj.KTTYn

/-!
# The Schur complement map on `Y_s`: the formulas, and the points of `Y_s` in blocks

This file writes the Schur complement map of `KTTSchurTCBlock.lean` and its inverse as polynomial
functions of matrices over a commutative ring, and identifies the points of `Y_s` with `b_p ≠ 0`
(`Yset s`) with the solutions of `IsY` for the matrix `B` in blocks. It is used for
`UnionCorr.Zeta.SchurTCw` in `KTTSchurTC.lean`.

**Sources.** Ours, unpublished: `ktt_tangent_cones_note.tex` (version of 8 December 2026),
Lemma 2.2, with the sign `ε`.

The declarations:
* The polynomial formulas of `KTTSchurTCBlock.lean` as functions of matrices over a commutative
  ring (`schurNum`, `bad21`, `bad12`, `bad11`, `unA`, `unB`), and their compatibility with ring
  homomorphisms.
* `mem_Yset_iff_isY_blk`: for two bijections `eR`, `eC` of `Fin s` with `Fin r ⊕ Fin n` (the rows
  and the columns of `B` in blocks) and `ε` the sign of `eR⁻¹ eC`, a point `(a_p, A, B, b_p)` lies
  in the dense subset of `Y_s` exactly when `(ε a_p, A', B', ε b_p)` satisfies `IsY`, with `B'` the
  matrix `B` in blocks and `A'` the matrix `A` in blocks (rows by `eC`, columns by `eR`).
-/

open Matrix MvPolynomial

set_option linter.unusedSectionVars false

namespace UnionCorr

namespace KTT

noncomputable section

/-! ## The formulas -/

section Formulas

variable {R S : Type*} [CommRing R] [CommRing S] {m n : Type*} [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

/-- For a matrix `M = B` in blocks, the matrix `δ B₂₂ - B₂₁ adj(B₁₁) B₁₂` with `δ = det B₁₁`. It is
`δ S` for the Schur complement `S = B₂₂ - B₂₁ B₁₁⁻¹ B₁₂` when `δ ≠ 0`. -/
def schurNum (M : Matrix (m ⊕ n) (m ⊕ n) R) : Matrix n n R :=
  M.toBlocks₁₁.det • M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁.adjugate * M.toBlocks₁₂

/-- `δ A₂₁ + A₂₂ B₂₁ adj(B₁₁)`, which vanishes on `Y`. -/
def bad21 (N M : Matrix (m ⊕ n) (m ⊕ n) R) : Matrix n m R :=
  M.toBlocks₁₁.det • N.toBlocks₂₁ + N.toBlocks₂₂ * M.toBlocks₂₁ * M.toBlocks₁₁.adjugate

/-- `δ A₁₂ + adj(B₁₁) B₁₂ A₂₂`, which vanishes on `Y`. -/
def bad12 (N M : Matrix (m ⊕ n) (m ⊕ n) R) : Matrix m n R :=
  M.toBlocks₁₁.det • N.toBlocks₁₂ + M.toBlocks₁₁.adjugate * M.toBlocks₁₂ * N.toBlocks₂₂

/-- `δ A₁₁ + (a b + A₁₂ B₂₁) adj(B₁₁)`, which vanishes on `Y`. -/
def bad11 (ab : R) (N M : Matrix (m ⊕ n) (m ⊕ n) R) : Matrix m m R :=
  M.toBlocks₁₁.det • N.toBlocks₁₁ +
    (ab • (1 : Matrix m m R) + N.toBlocks₁₂ * M.toBlocks₂₁) * M.toBlocks₁₁.adjugate

/-- The matrix `A` of the inverse of the Schur complement map, in blocks, as in `IsY.unschur`. -/
def unA (a' b' : R) (A' : Matrix n n R) (B : Matrix m m R) (W₁₂ : Matrix m n R)
    (W₂₁ : Matrix n m R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  fromBlocks
    ((-(a' * b')) • B.adjugate + B.adjugate * W₁₂ * A' * W₂₁ * B.adjugate)
    (-(B.det • (B.adjugate * W₁₂ * A')))
    (-(A' * W₂₁ * B.adjugate))
    (B.det • A')

/-- The matrix `B` of the inverse of the Schur complement map, in blocks
`(B, δ W₁₂; W₂₁, S' + W₂₁ adj(B) W₁₂)` with `δ = det B`, as in `IsY.unschur`. -/
def unB (S' : Matrix n n R) (B : Matrix m m R) (W₁₂ : Matrix m n R) (W₂₁ : Matrix n m R) :
    Matrix (m ⊕ n) (m ⊕ n) R :=
  fromBlocks B (B.det • W₁₂) W₂₁ (S' + W₂₁ * B.adjugate * W₁₂)

variable (f : R →+* S)

/-- Applying a ring homomorphism `f` entrywise to a sum of matrices gives the sum of the images. -/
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

/-- A ring homomorphism `f` sends `det A` to the determinant of `A` with `f` applied entrywise. -/
theorem mm_det (A : Matrix m m R) : f A.det = (A.map f).det :=
  RingHom.map_det f A

/-- Applying a ring homomorphism `f` entrywise to the identity matrix gives the identity matrix. -/
theorem mm_one : (1 : Matrix m m R).map f = 1 :=
  Matrix.map_one f (map_zero f) (map_one f)

theorem toBlocks₁₁_map (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    (M.map f).toBlocks₁₁ = M.toBlocks₁₁.map f := rfl

theorem toBlocks₁₂_map (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    (M.map f).toBlocks₁₂ = M.toBlocks₁₂.map f := rfl

theorem toBlocks₂₁_map (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    (M.map f).toBlocks₂₁ = M.toBlocks₂₁.map f := rfl

theorem toBlocks₂₂_map (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    (M.map f).toBlocks₂₂ = M.toBlocks₂₂.map f := rfl

/-- `schurNum` commutes with applying a ring homomorphism `f` entrywise. -/
theorem schurNum_map (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    (schurNum M).map f = schurNum (M.map f) := by
  simp only [schurNum, mm_sub, mm_smul, mm_mul, mm_adj, mm_det, toBlocks₁₁_map, toBlocks₁₂_map,
    toBlocks₂₁_map, toBlocks₂₂_map]

/-- `bad21` commutes with applying a ring homomorphism `f` entrywise to both matrices. -/
theorem bad21_map (N M : Matrix (m ⊕ n) (m ⊕ n) R) :
    (bad21 N M).map f = bad21 (N.map f) (M.map f) := by
  simp only [bad21, mm_add, mm_smul, mm_mul, mm_adj, mm_det, toBlocks₁₁_map, toBlocks₁₂_map,
    toBlocks₂₁_map, toBlocks₂₂_map]

/-- `bad12` commutes with applying a ring homomorphism `f` entrywise to both matrices. -/
theorem bad12_map (N M : Matrix (m ⊕ n) (m ⊕ n) R) :
    (bad12 N M).map f = bad12 (N.map f) (M.map f) := by
  simp only [bad12, mm_add, mm_smul, mm_mul, mm_adj, mm_det, toBlocks₁₁_map, toBlocks₁₂_map,
    toBlocks₂₁_map, toBlocks₂₂_map]

/-- `bad11` commutes with a ring homomorphism `f`: `f` applied entrywise to `bad11 ab N M` is
`bad11 (f ab)` of the images of `N` and `M`. -/
theorem bad11_map (ab : R) (N M : Matrix (m ⊕ n) (m ⊕ n) R) :
    (bad11 ab N M).map f = bad11 (f ab) (N.map f) (M.map f) := by
  simp only [bad11, mm_add, mm_smul, mm_mul, mm_adj, mm_det, mm_one, toBlocks₁₁_map,
    toBlocks₁₂_map, toBlocks₂₁_map, toBlocks₂₂_map]

/-- `unA` commutes with a ring homomorphism `f` applied to all its arguments (entrywise to the
matrices). -/
theorem unA_map (a' b' : R) (A' : Matrix n n R) (B : Matrix m m R) (W₁₂ : Matrix m n R)
    (W₂₁ : Matrix n m R) :
    (unA a' b' A' B W₁₂ W₂₁).map f =
      unA (f a') (f b') (A'.map f) (B.map f) (W₁₂.map f) (W₂₁.map f) := by
  simp only [unA, fromBlocks_map, mm_add, mm_neg, mm_smul, mm_mul, mm_adj, mm_det, map_neg,
    _root_.map_mul]

/-- `unB` commutes with applying a ring homomorphism `f` entrywise to all its matrices. -/
theorem unB_map (S' : Matrix n n R) (B : Matrix m m R) (W₁₂ : Matrix m n R)
    (W₂₁ : Matrix n m R) :
    (unB S' B W₁₂ W₂₁).map f = unB (S'.map f) (B.map f) (W₁₂.map f) (W₂₁.map f) := by
  simp only [unB, fromBlocks_map, mm_add, mm_smul, mm_mul, mm_adj, mm_det]

end Formulas

/-! ## The points of `Y_s` in blocks -/

section Points

variable {s r n : ℕ} (eR eC : Fin s ≃ Fin r ⊕ Fin n)

/-- The sign `ε` of `ktt_tangent_cones_note.tex`, Lemma 2.2: the sign of the permutation
`eR⁻¹ eC`. -/
def epsC : ℂ := ((Equiv.Perm.sign (eR.trans eC.symm) : ℤ) : ℂ)

/-- `ε² = 1` for the sign `ε = epsC eR eC`. -/
theorem epsC_mul_self : epsC eR eC * epsC eR eC = 1 := sign_cast_mul_self _

theorem epsC_ne_zero : epsC eR eC ≠ 0 := by
  intro h
  have := epsC_mul_self eR eC
  rw [h, mul_zero] at this
  exact zero_ne_one this

/-- The matrix `A` at a point `(a_p, A, B, b_p)` of `V'_s ⊕ ℂ`, the space with coordinates
`YCoord s` (`KTTDefs.lean`). -/
def matAY (z : YCoord s → ℂ) : Matrix (Fin s) (Fin s) ℂ := fun i j => z (.c (.A i j))

/-- The matrix `B` of a point of `V'_s ⊕ ℂ` in blocks: rows by `eR`, columns by `eC`. -/
def blkB (z : YCoord s → ℂ) : Matrix (Fin r ⊕ Fin n) (Fin r ⊕ Fin n) ℂ :=
  (matBY z).submatrix eR.symm eC.symm

/-- The matrix `A` in blocks: rows by `eC`, columns by `eR`. -/
def blkA (z : YCoord s → ℂ) : Matrix (Fin r ⊕ Fin n) (Fin r ⊕ Fin n) ℂ :=
  (matAY z).submatrix eC.symm eR.symm

/-- A point `z = (a_p, A, B, b_p)` of `V'_s ⊕ ℂ` lies in `Yset s` (the points of `Y_s` with
`b_p ≠ 0`) if and only if `(a_p, A, B, b_p)` satisfies `IsY`. -/
theorem mem_Yset_iff_isY (z : YCoord s → ℂ) :
    z ∈ Yset s ↔ IsY (z .ap) (matAY z) (matBY z) (z (.c .Bp)) := by
  constructor
  · rintro ⟨hb, hA, ha⟩
    refine ⟨hb, ?_, ?_⟩
    · ext i j
      rw [Matrix.smul_apply, smul_eq_mul]
      show z (.c .Bp) * z (.c (.A i j)) = _
      rw [hA i j, mul_div_cancel₀ _ hb]
    · rw [ha]
      field_simp
  · rintro ⟨hb, hA, ha⟩
    refine ⟨hb, fun i j => ?_, ?_⟩
    · rw [← hA, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hb]
      rfl
    · rw [← ha]
      field_simp

/- Proof (source). `ktt_tangent_cones_note.tex`, the paragraph after Lemma 2.2 (the symmetry of
`Y_s` by two permutation matrices), applied to the bijections `eR`, `eC`:
$\det B' = \epsilon \det B$ and $\operatorname{adj}(B')$ is $\epsilon \operatorname{adj}(B)$ in the
new indices. -/
/-- For bijections `eR`, `eC` of `Fin s` with `Fin r ⊕ Fin n` and `ε` the sign of `eR⁻¹ eC`
(`epsC`), a point `z = (a_p, A, B, b_p)` lies in `Yset s` (the points of `Y_s` with `b_p ≠ 0`) if
and only if `(ε a_p, blkA, blkB, ε b_p)` satisfies `IsY`, where `blkB` is `B` with rows indexed by
`eR` and columns by `eC`, and `blkA` is `A` with rows indexed by `eC` and columns by `eR`. -/
theorem mem_Yset_iff_isY_blk (z : YCoord s → ℂ) :
    z ∈ Yset s ↔
      IsY (epsC eR eC * z .ap) (blkA eR eC z) (blkB eR eC z) (epsC eR eC * z (.c .Bp)) := by
  have hε := epsC_mul_self eR eC
  have hε0 := epsC_ne_zero eR eC
  have hadj : ∀ x y, (blkB eR eC z).adjugate x y =
      epsC eR eC * (matBY z).adjugate (eC.symm x) (eR.symm y) := by
    intro x y
    rw [blkB, adjugate_submatrix_equiv_equiv, sign_symm_trans]
    rfl
  have hdet : (blkB eR eC z).det = epsC eR eC * (matBY z).det := by
    rw [blkB, det_submatrix_equiv_equiv, sign_symm_trans]
    rfl
  rw [mem_Yset_iff_isY]
  constructor
  · rintro ⟨hb, hA, ha⟩
    refine ⟨mul_ne_zero hε0 hb, ?_, ?_⟩
    · ext x y
      rw [hadj, ← hA]
      simp only [Matrix.smul_apply, smul_eq_mul, blkA, Matrix.submatrix_apply]
      ring
    · rw [hdet]
      linear_combination epsC eR eC * ha + z .ap * z (.c .Bp) ^ 2 * epsC eR eC * hε
  · rintro ⟨hb, hA, ha⟩
    refine ⟨fun h0 => hb (by rw [h0, mul_zero]), ?_, ?_⟩
    · ext i j
      have h1 := congrFun (congrFun hA (eC i)) (eR j)
      rw [hadj] at h1
      simp only [Matrix.smul_apply, smul_eq_mul, blkA, Matrix.submatrix_apply,
        Equiv.symm_apply_apply] at h1
      rw [Matrix.smul_apply, smul_eq_mul]
      apply mul_left_cancel₀ hε0
      linear_combination h1
    · rw [hdet] at ha
      linear_combination epsC eR eC * ha -
        (z .ap * z (.c .Bp) ^ 2 * (epsC eR eC ^ 2 + 1) + (matBY z).det) * hε

end Points

end

end KTT

end UnionCorr
