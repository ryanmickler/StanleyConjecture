import StanleyConj.KTTDefs

/-!
# Determinants and adjugates of blocks: `SchurDet`, `SchurAdj`

Proves the statements `SchurDet` and `SchurAdj` of `KTTDefs.lean`, the determinant and the
adjugate of a matrix `B` in terms of the blocks `B₁₁` and `S = B₂₂ - B₂₁ B₁₁⁻¹ B₁₂` of its Schur
complement, and the identities for the blocks of an adjugate with a first block of size `1` that
`YMemA11` uses (`KTTYn.lean`).

**Sources.** `ktt_tangent_cones_note.tex` (version of 8 December 2026), Lemma 2.2, which is
`union_correspondence_note.tex` (version of 7 December 2026), Lemma 12.1, for an arbitrary choice of
rows and columns for the first block. Both are ours and unpublished.
-/

open Matrix

namespace UnionCorr

namespace KTT

section

variable {R : Type*} [CommRing R]

/-! ## Rows and columns reindexed by two bijections -/

/-- `det (M.submatrix e f) = sign (f⁻¹ e) · det M`. -/
theorem det_submatrix_equiv_equiv {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (e f : n ≃ m) (M : Matrix m m R) :
    (M.submatrix e f).det = ((Equiv.Perm.sign (f.symm.trans e) : ℤ) : R) * M.det := by
  have h : M.submatrix e f = (M.submatrix (f.symm.trans e) id).submatrix f f := by
    ext i j
    simp
  rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_permute]

/-- `adj (M.submatrix e f) x y = sign (f⁻¹ e) · adj(M) (f x) (e y)`. -/
theorem adjugate_submatrix_equiv_equiv {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (e f : n ≃ m) (M : Matrix m m R) (x y : n) :
    (M.submatrix e f).adjugate x y =
      ((Equiv.Perm.sign (f.symm.trans e) : ℤ) : R) * M.adjugate (f x) (e y) := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply, ← det_submatrix_equiv_equiv e f]
  congr 1
  ext i j
  simp only [Matrix.updateRow_apply, Matrix.submatrix_apply, Pi.single_apply,
    EmbeddingLike.apply_eq_iff_eq]

/-- The square of the sign of a permutation, as an element of `R`, is `1`. -/
theorem sign_cast_mul_self {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) :
    ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

/-- For bijections `eR`, `eC : Fin s ≃ α`, the permutations `eR⁻¹ ∘ eC` and `eC⁻¹ ∘ eR` of `Fin s`
have the same sign. -/
theorem sign_symm_trans {s : ℕ} {α : Type*} (eR eC : Fin s ≃ α) :
    Equiv.Perm.sign (eC.symm.symm.trans eR.symm) = Equiv.Perm.sign (eR.trans eC.symm) := by
  have h : (eC.symm.symm.trans eR.symm : Equiv.Perm (Fin s)) = (eR.trans eC.symm)⁻¹ := by
    ext x
    simp [Equiv.Perm.inv_def]
  rw [h, Equiv.Perm.sign_inv]

/-! ## Lemma 2.2 -/

/- Proof (source). `ktt_tangent_cones_note.tex`, Lemma 2.2 (cited there from the
union note, Lemma 12.1, with no proof in this note) has the map

  (a_p,A,B,b_p)\ \longmapsto\ \Big(\big(\epsilon\,a_p\det B_{11},\ A_{22},\
  B_{22}-B_{21}B_{11}^{-1}B_{12},\ \epsilon\,b_p/\det B_{11}\big),\ B_{11},\ B_{12},\
  B_{21}\Big),

and `SchurDet` is the determinant identity behind $a_p' = \epsilon a_p \det B_{11}$,
$b_p' = \epsilon b_p/\det B_{11}$. In TeX: let $B'$ be $B$ with the rows $\mathsf R$ and the
columns $\mathsf C$ moved to the first places, so $\det B' = \epsilon \det B$. Then
$\det B' = \det B_{11} \det(B_{22} - B_{21} B_{11}^{-1} B_{12})$ by the factorization
$B' = \begin{pmatrix} 1 & 0 \\ B_{21}B_{11}^{-1} & 1\end{pmatrix}
\begin{pmatrix} B_{11} & 0 \\ 0 & S\end{pmatrix}
\begin{pmatrix} 1 & B_{11}^{-1}B_{12} \\ 0 & 1\end{pmatrix}$.

The Lean proof uses Mathlib's `Matrix.det_fromBlocks₁₁` for the second step. -/
/-- **Lemma 2.2 of `ktt_tangent_cones_note.tex`, the determinant** (`SchurDet`): if the rows `R`
and the columns `C` of `B` are put first and the block `B₁₁` is invertible, then
`ε det B = det B₁₁ det S`, with `ε` the product of the signs of the two permutations and
`S = B₂₂ - B₂₁ B₁₁⁻¹ B₁₂`. -/
theorem schurDet : SchurDet := by
  intro s ϱ t R _ B eR eC _
  have h := det_submatrix_equiv_equiv eR.symm eC.symm B
  rw [sign_symm_trans] at h
  rw [← h]
  have h2 := Matrix.det_fromBlocks₁₁ (B.submatrix eR.symm eC.symm).toBlocks₁₁
    (B.submatrix eR.symm eC.symm).toBlocks₁₂ (B.submatrix eR.symm eC.symm).toBlocks₂₁
    (B.submatrix eR.symm eC.symm).toBlocks₂₂
  rw [Matrix.fromBlocks_toBlocks] at h2
  exact h2

/-- The block `22` of the adjugate of a block matrix with `A` invertible is `det(A) adj(S)`,
`S = D - C A⁻¹ B`. -/
theorem adjugate_fromBlocks₂₂ {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    [Invertible A] (i j : n) :
    (fromBlocks A B C D).adjugate (Sum.inr i) (Sum.inr j) =
      A.det * (D - C * ⅟A * B).adjugate i j := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  have h : (fromBlocks A B C D).updateRow (Sum.inr j) (Pi.single (Sum.inr i) 1) =
      fromBlocks A B (C.updateRow j 0) (D.updateRow j (Pi.single i 1)) := by
    ext (x | x) (y | y)
    · simp [Matrix.updateRow_apply]
    · simp [Matrix.updateRow_apply]
    · by_cases hx : x = j <;> simp [Matrix.updateRow_apply, hx, Pi.single_apply]
    · by_cases hx : x = j <;> simp [Matrix.updateRow_apply, hx, Pi.single_apply]
  rw [h, Matrix.det_fromBlocks₁₁]
  congr 2
  ext x y
  by_cases hx : x = j
  · simp [Matrix.updateRow_apply, hx, Matrix.mul_apply]
  · simp [Matrix.updateRow_apply, hx, Matrix.mul_apply]

/- Proof (source). `ktt_tangent_cones_note.tex`, Lemma 2.2 (cited from the union
note, Lemma 12.1, with no proof in this note): the component $A_{22}$ of the map, with
$b_p A = \operatorname{adj}(B)$ on $Y_s$ and $b_p' A_{22} = \operatorname{adj}(S)$ on
$Y_{s-\varrho}$, $b_p' = \epsilon b_p/\det B_{11}$. In TeX: the entry $(x, y)$ of
$\operatorname{adj}(M)$ is the determinant of $M$ with the row $y$ replaced by $e_x$. For
$B' = \begin{pmatrix} B_{11} & B_{12} \\ B_{21} & B_{22}\end{pmatrix}$ and $x$, $y$ in the second
block, the replaced matrix has the same $B_{11}$, $B_{12}$, and its Schur complement is $S$ with
the row $y$ replaced by $e_x$. So $\operatorname{adj}(B')_{22} = \det(B_{11}) \operatorname{adj}(S)$.
Moving the rows $\mathsf R$ and the columns $\mathsf C$ to the first places multiplies each
determinant by $\epsilon$, so the block of $\operatorname{adj}(B)$ in the rows $\bar{\mathsf C}$
and the columns $\bar{\mathsf R}$ is $\epsilon \operatorname{adj}(B')_{22}$. -/
/-- **Lemma 2.2 of `ktt_tangent_cones_note.tex`, the adjugate** (`SchurAdj`): with the notation of
`SchurDet`, the block of `adj(B)` in the rows `C̄` and the columns `R̄` is `ε det(B₁₁) adj(S)`. -/
theorem schurAdj : SchurAdj := by
  intro s ϱ t R _ B eR eC _
  ext i j
  have h1 := adjugate_submatrix_equiv_equiv eR.symm eC.symm B (Sum.inr i) (Sum.inr j)
  rw [sign_symm_trans] at h1
  have h2 := adjugate_fromBlocks₂₂ (B.submatrix eR.symm eC.symm).toBlocks₁₁
    (B.submatrix eR.symm eC.symm).toBlocks₁₂ (B.submatrix eR.symm eC.symm).toBlocks₂₁
    (B.submatrix eR.symm eC.symm).toBlocks₂₂ i j
  rw [Matrix.fromBlocks_toBlocks] at h2
  have hε := sign_cast_mul_self (R := R) (eR.trans eC.symm)
  rw [h2] at h1
  simp only [Matrix.submatrix_apply, Function.comp_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (-((Equiv.Perm.sign (eR.trans eC.symm) : ℤ) : R)) * h1 -
    B.adjugate (eC.symm (Sum.inr i)) (eR.symm (Sum.inr j)) * hε

/-! ## A first block of size `1` -/

/-- For a square matrix `B` of size `t + 1`, the entry `(0, 0)` of `adj(B)` is `det B₂₂`, with
`B₂₂` the submatrix of the rows and columns `1, …, t`. -/
theorem adjugate_zero_zero {t : ℕ} (B : Matrix (Fin (t + 1)) (Fin (t + 1)) R) :
    B.adjugate 0 0 = (B.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp [Fin.succAbove_zero]

/-- The block `12` of the adjugate: `adj(B)_{0, j+1} = -(B₁₂ adj(B₂₂))_j` (the expansion of a
minor along the row `0`). -/
theorem adjugate_zero_succ {t : ℕ} (B : Matrix (Fin (t + 1)) (Fin (t + 1)) R) (j : Fin t) :
    B.adjugate 0 j.succ =
      -∑ k, B 0 k.succ * (B.submatrix Fin.succ Fin.succ).adjugate k j := by
  cases t with
  | zero => exact j.elim0
  | succ t =>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_succ_row_zero, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    have hsub : (B.submatrix j.succ.succAbove (0 : Fin (t + 2)).succAbove).submatrix Fin.succ
        k.succAbove = (B.submatrix Fin.succ Fin.succ).submatrix j.succAbove k.succAbove := by
      ext a b
      simp [Fin.succ_succAbove_succ, Fin.succAbove_zero]
    rw [hsub]
    simp only [Matrix.submatrix_apply, Fin.succ_succAbove_zero, Fin.succAbove_zero, Fin.val_succ,
      Fin.val_zero, add_zero]
    ring

/-- **Jacobi's identity for the minors of size 2 of the adjugate that contain the entry
`(0, 0)`**: `adj(B)_{00} adj(B)_{i+1, j+1} - adj(B)_{i+1, 0} adj(B)_{0, j+1} = det(B) adj(B₂₂)_{ij}`.
From `adj(B) B = det B`, `B₂₂ adj(B₂₂) = det B₂₂`, `adjugate_zero_zero` and `adjugate_zero_succ`;
no division. -/
theorem adjugate_jacobi_zero {t : ℕ} (B : Matrix (Fin (t + 1)) (Fin (t + 1)) R) (i j : Fin t) :
    B.adjugate 0 0 * B.adjugate i.succ j.succ - B.adjugate i.succ 0 * B.adjugate 0 j.succ =
      B.det * (B.submatrix Fin.succ Fin.succ).adjugate i j := by
  have h1 : ∀ k : Fin t, B.adjugate i.succ 0 * B 0 k.succ +
      ∑ l : Fin t, B.adjugate i.succ l.succ * (B.submatrix Fin.succ Fin.succ) l k =
        if i = k then B.det else 0 := by
    intro k
    have h := congrFun (congrFun (Matrix.adjugate_mul B) i.succ) k.succ
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
    simpa [Matrix.smul_apply, Matrix.one_apply] using h
  have h2 : ∀ l : Fin t, ∑ k, (B.submatrix Fin.succ Fin.succ) l k *
      (B.submatrix Fin.succ Fin.succ).adjugate k j =
        if l = j then (B.submatrix Fin.succ Fin.succ).det else 0 := by
    intro l
    have h := congrFun (congrFun (Matrix.mul_adjugate (B.submatrix Fin.succ Fin.succ)) l) j
    rw [Matrix.mul_apply] at h
    simpa [Matrix.smul_apply, Matrix.one_apply] using h
  have key : ∑ k, (B.adjugate i.succ 0 * B 0 k.succ +
      ∑ l : Fin t, B.adjugate i.succ l.succ * (B.submatrix Fin.succ Fin.succ) l k) *
        (B.submatrix Fin.succ Fin.succ).adjugate k j =
      B.det * (B.submatrix Fin.succ Fin.succ).adjugate i j := by
    simp_rw [h1]
    simp
  have key2 : ∑ k, (B.adjugate i.succ 0 * B 0 k.succ +
      ∑ l : Fin t, B.adjugate i.succ l.succ * (B.submatrix Fin.succ Fin.succ) l k) *
        (B.submatrix Fin.succ Fin.succ).adjugate k j =
      B.adjugate i.succ 0 * ∑ k, B 0 k.succ * (B.submatrix Fin.succ Fin.succ).adjugate k j +
        ∑ l : Fin t, B.adjugate i.succ l.succ * ∑ k, (B.submatrix Fin.succ Fin.succ) l k *
          (B.submatrix Fin.succ Fin.succ).adjugate k j := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    congr 1
    exact Finset.sum_comm
  rw [key2] at key
  simp_rw [h2] at key
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
  rw [adjugate_zero_zero, adjugate_zero_succ]
  linear_combination key

end

end KTT

end UnionCorr
