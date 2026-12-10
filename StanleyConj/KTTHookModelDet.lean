import StanleyConj.KTTHookModelDefs

/-!
# `KTT.HookModel`: the characteristic polynomial of `𝖸`

Proves the formula for the characteristic polynomial of the model matrix `𝖸` and for
`det(𝖸 - e)`, for `s = k + 2`.

**Sources.** `hook_model_algebraic.tex` (version of 8 December 2026, called the note below, ours,
unpublished and not refereed), Step 2, the proof of the identity with label `eq:char` and of the
second identity with label `eq:adj` of Lemma 2.1 there: the equations (2.4) and (2.6) of the
compiled note.

* `companion c`: the companion matrix of `ψ(y) = y^{n+1} + Σ_{i ≤ n} c_i y^i`, that is, the
  matrix on `R^{n+1}` with `e_i ↦ e_{i+1}` for `i < n` and `e_n ↦ -Σ_i c_i e_i`.
* `det_smul_one_sub_companion`: `det(w - companion c) = w^{n+1} + Σ_i c_i w^i`.
* `det_smul_one_sub_Ym` (`eq:char`): `det(w - 𝖸) = (w - e) ψ(w) - a b²`.
* `charpoly_Ym_sub`: the characteristic polynomial of `𝖸 - e` is `w ψ(w + e) - a b²`.
* `det_Ym_sub` (`eq:adj`, second identity): `det(𝖸 - e) = (-1)^{k+3} a b²`.
-/

open Polynomial

namespace UnionCorr

namespace KTT

namespace Hook

noncomputable section

variable {R : Type*} [CommRing R] {k : ℕ}

/-! ## The companion matrix of `ψ` -/

/-- The companion matrix of `y^{n+1} + Σ_{i ≤ n} c_i y^i`: the column of index `j < n` is
`e_{j+1}`, and the column of index `n` is `-Σ_i c_i e_i`. -/
def companion {n : ℕ} (c : Fin (n + 1) → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j => if (j : ℕ) < n then (if (i : ℕ) = j + 1 then 1 else 0) else -c i

theorem companion_apply {n : ℕ} (c : Fin (n + 1) → R) (i j : Fin (n + 1)) :
    companion c i j = if (j : ℕ) < n then (if (i : ℕ) = j + 1 then 1 else 0) else -c i := rfl

/-- The entry `(i, j)` of `w - M` is `w - M_{ij}` on the diagonal and `-M_{ij}` off it. -/
theorem smul_one_sub_apply {m : Type*} [Fintype m] [DecidableEq m] (w : R) (M : Matrix m m R)
    (i j : m) : (w • (1 : Matrix m m R) - M) i j = (if i = j then w else 0) - M i j := by
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]

/- Proof (source). `hook_model_algebraic.tex`, Step 2, proof of `eq:char`, the identity
$\det(w - C) = \psi(w)$. The note expands along the last column. The Lean proof is by induction
on $n$ instead. For $n = 0$, $w - C$ is the $1 \times 1$ matrix $(w + c_0)$. For the size
$n + 2$, the first row of $w - C$ is $(w, 0, \dots, 0, c_0)$, and the expansion along it gives
\[
  \det(w - C) = w\,\det(w - C') + (-1)^{n+1}\,c_0\,\det T .
\]
Here $C'$, the matrix of the rows and columns $1, \dots, n+1$ of $C$, is the companion matrix of
$y^{n+1} + \sum_{i \le n} c_{i+1} y^i$, and $T$, the matrix of the rows $1, \dots, n+1$ and the
columns $0, \dots, n$ of $w - C$, is upper triangular with diagonal entries $-1$, so
$\det T = (-1)^{n+1}$. By induction $\det(w - C') = w^{n+1} + \sum_{i \le n} c_{i+1} w^i$, and
\[
  w\,\Big(w^{n+1} + \sum_{i \le n} c_{i+1} w^i\Big) + c_0 = w^{n+2} + \sum_{i \le n+1} c_i w^i .
\]
-/
/-- `det(w - companion c) = w^{n+1} + Σ_i c_i w^i`. -/
theorem det_smul_one_sub_companion :
    ∀ {n : ℕ} (c : Fin (n + 1) → R) (w : R),
      (w • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) - companion c).det =
        w ^ (n + 1) + ∑ i : Fin (n + 1), c i * w ^ (i : ℕ)
  | 0, c, w => by
    rw [Matrix.det_fin_one, smul_one_sub_apply, companion_apply]
    simp
  | n + 1, c, w => by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    -- the minor of the entry `(0, 0)`
    have h0 : (w • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R) - companion c).submatrix Fin.succ
        (Fin.succAbove 0) = w • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) -
          companion (fun i => c i.succ) := by
      ext i j
      rw [Fin.succAbove_zero, Matrix.submatrix_apply, smul_one_sub_apply, smul_one_sub_apply,
        companion_apply, companion_apply]
      simp only [Fin.succ_inj, Fin.val_succ, add_lt_add_iff_right, add_left_inj]
    -- the minor of the entry `(0, n + 1)`
    have hT : ((w • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R) - companion c).submatrix Fin.succ
        (Fin.last (n + 1)).succAbove).det = (-1) ^ (n + 1) := by
      rw [Fin.succAbove_last, Matrix.det_of_upperTriangular]
      · have hd : ∀ i : Fin (n + 1),
            ((w • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R) - companion c).submatrix Fin.succ
              Fin.castSucc) i i = -1 := by
          intro i
          rw [Matrix.submatrix_apply, smul_one_sub_apply, companion_apply,
            if_neg (by rw [Fin.ext_iff]; simp), if_pos (by simp <;> omega),
            if_pos (by simp <;> omega)]
          simp
        simp only [hd, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · intro i j hij
        have hij' : (j : ℕ) < i := hij
        rw [Matrix.submatrix_apply, smul_one_sub_apply, companion_apply,
          if_neg (by rw [Fin.ext_iff]; simp; omega), if_pos (by simp <;> omega),
          if_neg (by simp; omega)]
        simp
    -- the other entries of the first row vanish
    have hrow : ∀ j : Fin (n + 1), j ≠ Fin.last n →
        (w • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R) - companion c) 0 j.succ = 0 := by
      intro j hj
      have hj' : (j : ℕ) < n := by
        have := j.isLt
        have : (j : ℕ) ≠ n := fun h => hj (Fin.ext h)
        omega
      rw [smul_one_sub_apply, companion_apply, if_neg (Fin.succ_ne_zero j).symm,
        if_pos (by simp; omega), if_neg (by simp)]
      simp
    rw [Finset.sum_eq_single (Fin.last n) (fun j _ hj => by rw [hrow j hj]; ring)
      (fun h => absurd (Finset.mem_univ _) h), Fin.succ_last, hT, h0,
      det_smul_one_sub_companion]
    have h00 : (w • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R) - companion c) 0 0 = w := by
      rw [smul_one_sub_apply, companion_apply, if_pos rfl, if_pos (by simp), if_neg (by simp)]
      simp
    have h0l : (w • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R) - companion c) 0 (Fin.last (n + 1))
        = c 0 := by
      rw [smul_one_sub_apply, companion_apply, if_neg (by rw [Fin.ext_iff]; simp),
        if_neg (by simp)]
      simp
    have hs : ∑ i : Fin (n + 2), c i * w ^ (i : ℕ) =
        c 0 + w * ∑ i : Fin (n + 1), c i.succ * w ^ (i : ℕ) := by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.val_succ, pow_succ]
        ring
    have hsq : (-1 : R) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by
      rw [← mul_pow]; simp
    rw [h00, h0l, hs, Fin.val_zero, Fin.val_last, pow_zero, one_mul]
    simp only [Nat.succ_eq_add_one]
    linear_combination c 0 * hsq

/-! ## The two minors of the last column of `w - 𝖸` -/

/-- The matrix of the rows and columns `0, …, k` of `w - 𝖸` is `w - C`, where `C` is the
companion matrix of `ψ`. -/
theorem submatrix_castSucc_smul_one_sub_Ym (u : PVar k → R) (w : R) :
    (w • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) R) - Ym u).submatrix Fin.castSucc Fin.castSucc =
      w • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) - companion (fun i => u (.ψ i)) := by
  ext i j
  rw [Matrix.submatrix_apply, smul_one_sub_apply, smul_one_sub_apply, Ym_apply, companion_apply]
  simp only [Fin.castSucc_inj, Fin.coe_castSucc]
  by_cases hj : (j : ℕ) < k
  · simp only [hj, if_true]
  · have hj' : (j : ℕ) = k := by have := j.isLt; omega
    simp only [hj, hj', if_false, if_true, dif_pos i.isLt]

/-- The minor of `w - 𝖸` in the rows `1, …, k + 1` and the columns `0, …, k` is `(-1)^k (-b)`: the
submatrix is upper triangular with diagonal entries `-1, …, -1, -b`. -/
theorem det_submatrix_succ_castSucc_smul_one_sub_Ym (u : PVar k → R) (w : R) :
    ((w • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) R) - Ym u).submatrix Fin.succ
      Fin.castSucc).det = (-1) ^ k * (-u .b) := by
  rw [Matrix.det_of_upperTriangular, Fin.prod_univ_castSucc]
  · have hd : ∀ i : Fin k,
        ((w • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) R) - Ym u).submatrix Fin.succ
          Fin.castSucc) i.castSucc i.castSucc = -1 := by
      intro i
      rw [Matrix.submatrix_apply, smul_one_sub_apply, Ym_apply,
        if_neg (by rw [Fin.ext_iff]; simp), if_pos (by simp), if_pos (by simp)]
      simp
    have hl : ((w • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) R) - Ym u).submatrix Fin.succ
          Fin.castSucc) (Fin.last k) (Fin.last k) = -u .b := by
      rw [Matrix.submatrix_apply, smul_one_sub_apply, Ym_apply,
        if_neg (by rw [Fin.ext_iff]; simp), if_neg (by simp), if_pos (by simp),
        dif_neg (by simp)]
      simp
    simp only [hd, hl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro i j hij
    have hij' : (j : ℕ) < i := hij
    have hi := i.isLt
    rw [Matrix.submatrix_apply, smul_one_sub_apply, Ym_apply,
      if_neg (by rw [Fin.ext_iff]; simp; omega), if_pos (by simp; omega),
      if_neg (by simp; omega)]
    simp

/-! ## The determinant and the characteristic polynomial of `𝖸` -/

theorem eval_ψP (u : PVar k → R) (w : R) :
    (ψP u).eval w = w ^ (k + 1) + ∑ i : Fin (k + 1), u (.ψ i) * w ^ (i : ℕ) := by
  simp [ψP, eval_finset_sum]

/- Proof (source). `hook_model_algebraic.tex`, Step 2, proof of `eq:char` ((2.4) of the compiled
note). Expand $\det(w - \mathsf Y)$ along the last column, of index $k+1$ (the cell $c_x$). Its
entries are $-ab$ in row $0$, $w - e$ in row $k+1$ and $0$ elsewhere, so
\[
  \det(w - \mathsf Y) = (-1)^{0 + (k+1)}\,(-ab)\,\det T + (-1)^{(k+1)+(k+1)}\,(w - e)\,\det(w - C).
\]
Here $C$, the matrix of the rows and columns $0, \dots, k$ of $\mathsf Y$, is the companion
matrix of $\psi$, so $\det(w - C) = \psi(w)$ (`det_smul_one_sub_companion`). The matrix $T$ of
the rows $1, \dots, k+1$ and the columns $0, \dots, k$ of $w - \mathsf Y$ is upper triangular
with diagonal entries $-1, \dots, -1, -b$, so $\det T = (-1)^k\,(-b)$. Hence
\[
  \det(w - \mathsf Y) = (-1)^{2k+1}\,(-ab)(-b) + (w - e)\,\psi(w) = (w - e)\,\psi(w) - ab^2 .
\]
The Lean proof departs from the note in two places. It proves $\det(w - C) = \psi(w)$ by
induction on the size and expansion along the first row, where the note expands along the last
column. It computes $\det T$ as the product of the diagonal entries of $T$, where the note first
expands along the last row $(0, \dots, 0, -b)$. -/
/-- **(2.4) of the note** (label `eq:char`):
`det(w - 𝖸) = (w - e) ψ(w) - a b²`. -/
theorem det_smul_one_sub_Ym (u : PVar k → R) (w : R) :
    (w • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) R) - Ym u).det =
      (w - u .e) * (ψP u).eval w - u .a * u .b ^ 2 := by
  have h0l : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by rw [Ne, Fin.ext_iff]; simp
  rw [Matrix.det_succ_column _ (Fin.last (k + 1)),
    Fintype.sum_eq_add 0 (Fin.last (k + 1)) h0l ?_]
  · rw [Fin.succAbove_zero, Fin.succAbove_last, det_submatrix_succ_castSucc_smul_one_sub_Ym,
      submatrix_castSucc_smul_one_sub_Ym, det_smul_one_sub_companion, eval_ψP,
      smul_one_sub_apply, smul_one_sub_apply, Ym_apply, Ym_apply, if_neg h0l, if_pos rfl,
      Fin.val_zero, Fin.val_last, if_neg (by omega), if_neg (by omega), if_pos rfl,
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    have hsq : (-1 : R) ^ k * (-1) ^ k = 1 := by
      rw [← mul_pow]; simp
    linear_combination
      ((w - u .e) * (w ^ (k + 1) + ∑ i : Fin (k + 1), u (.ψ i) * w ^ (i : ℕ)) -
        u .a * u .b ^ 2) * hsq
  · rintro i ⟨hi0, hil⟩
    have hi0' : (i : ℕ) ≠ 0 := fun h => hi0 (Fin.ext h)
    have hil' : (i : ℕ) ≠ k + 1 := fun h => hil (Fin.ext h)
    rw [smul_one_sub_apply, Ym_apply, if_neg hil, Fin.val_last, if_neg (by omega),
      if_neg (by omega), if_neg hi0', if_neg hil']
    ring

/- Proof (source). `hook_model_algebraic.tex`, Step 13, the last identity of `eq:atA` ((4.3) of
the compiled note), $\det(w - B) = w\,\psi(w + e) - ab^2$ for $B = h\,(\mathsf Y - e)\,h^{-1}$,
before the conjugation by $h$. The characteristic polynomial of a matrix $M$ is
$\det(X - M)$ over $R[X]$. The entries of $\mathsf Y$ over $R[X]$ are the constant polynomials
of its entries over $R$ (`Ym_map`), so $X - (\mathsf Y - e) = (X + e) - \mathsf Y$ over $R[X]$,
and `eq:char` (`det_smul_one_sub_Ym`) over $R[X]$ at $w = X + e$ gives
$X\,\psi(X + e) - ab^2$. -/
/-- The characteristic polynomial of `𝖸 - e`: `w ψ(w + e) - a b²`. -/
theorem charpoly_Ym_sub (u : PVar k → R) :
    (Ym u - u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) R)).charpoly =
      X * (ψP u).comp (X + C (u .e)) - C (u .a * u .b ^ 2) := by
  have hM : (Ym u - u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) R)).charmatrix =
      (X + C (u .e)) • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) R[X]) - Ym (C ∘ u) := by
    ext i j
    rw [Matrix.charmatrix_apply, smul_one_sub_apply, ← Ym_map, Matrix.map_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
    ring
  have hψ : (ψP (C ∘ u)).eval (X + C (u .e)) = (ψP u).comp (X + C (u .e)) := by
    simp [ψP, eval_finset_sum, sum_comp]
  rw [Matrix.charpoly, hM, det_smul_one_sub_Ym, hψ]
  simp only [Function.comp_apply, C_mul, C_pow]
  ring

/- Proof (source). `hook_model_algebraic.tex`, Step 2, proof of the second identity of `eq:adj`
((2.6) of the compiled note), as in the note: `eq:char` at $w = e$ gives
$\det(e - \mathsf Y) = -ab^2$, and
$\det(\mathsf Y - e) = (-1)^{k+2} \det(e - \mathsf Y) = (-1)^{k+3}\,ab^2$. -/
/-- `det(𝖸 - e) = (-1)^{k+3} a b²` (the second identity of (2.6) of the note, label `eq:adj`,
`s = k + 2`). -/
theorem det_Ym_sub (u : PVar k → R) :
    (Ym u - u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) R)).det =
      (-1) ^ (k + 3) * (u .a * u .b ^ 2) := by
  rw [← neg_sub, Matrix.det_neg, det_smul_one_sub_Ym, Fintype.card_fin, sub_self, zero_mul]
  ring

end

end Hook

end KTT

end UnionCorr
