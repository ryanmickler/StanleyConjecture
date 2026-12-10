import StanleyConj.KTTYn

/-!
# The point `y_T` of a vertical strip: `YPtZero`

This file proves the statement `YPtZero` of `KTTDefs.lean`: for a vertical strip `λ/μ` with `s`
boxes, the point `y_T = (0, X_T, Y_T, 0)` is a zero of `Yideal s` exactly when the strip has at
least two columns. Here `X_T`, `Y_T` are the matrices of multiplication by `x` and `y` on the
boxes of `λ/μ`.

**Sources.** Ours, unpublished: `ktt_tangent_cones_note.tex` (version of 8 December 2026),
Theorem 2.3 (i) and its proof, by a different argument (see the comment before `yPtZero`).
-/

open MvPolynomial Geo

namespace UnionCorr

namespace KTT

noncomputable section

/-- A matrix with two zero rows has the adjugate `0`. -/
theorem adjugate_eq_zero_of_two_rows {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) {p q : n} (hpq : p ≠ q) (hp : ∀ j, M p j = 0) (hq : ∀ j, M q j = 0) :
    M.adjugate = 0 := by
  ext i j
  rw [Matrix.adjugate_apply, Matrix.zero_apply]
  by_cases hj : p = j
  · apply Matrix.det_eq_zero_of_row_eq_zero q
    intro k
    rw [Matrix.updateRow_ne fun h => hpq (hj.trans h.symm)]
    exact hq k
  · apply Matrix.det_eq_zero_of_row_eq_zero p
    intro k
    rw [Matrix.updateRow_ne hj]
    exact hp k

/-- The matrix `B` of the point `y_T` is the matrix `Y_T` of multiplication by `y` on the boxes of
`λ/μ`, with rows and columns numbered by `ι`. -/
theorem matBY_yPtY (μ lam : YoungDiagram) {s : ℕ} (ι : Window.Skew μ lam ≃ Fin s) :
    matBY (yPtY μ lam ι) = (Window.skewMat μ lam .y).submatrix ι.symm ι.symm := by
  ext j i
  simp [matBY, yPtY]

/-- For a column `c` that contains boxes of `λ/μ`, its first box `(μ'_c, c)` lies in `λ/μ`. -/
theorem firstBox_mem (μ lam : YoungDiagram) {c : ℕ} (hc : c ∈ stripCols μ lam) :
    (μ.colLen c, c) ∈ lam.cells \ μ.cells := by
  obtain ⟨⟨r, c'⟩, hrc, rfl⟩ := Finset.mem_image.1 hc
  rw [mem_skew_iff] at hrc
  show (μ.colLen c', c') ∈ lam.cells \ μ.cells
  rw [mem_skew_iff]
  omega

/-- The row of `Y_T` of the first box of a column is `0`. -/
theorem skewMat_y_firstRow (μ lam : YoungDiagram) (k : Window.Skew μ lam)
    (hk : k.1.1 = μ.colLen k.1.2) (l : Window.Skew μ lam) : Window.skewMat μ lam .y k l = 0 := by
  simp only [Window.skewMat]
  rw [if_neg]
  intro h
  exact (skew_step_iff μ lam k).1 ⟨l, h⟩ hk

/-- The restriction of a polynomial to the line through `y` in the direction of `b_p`. -/
def bpLine {s : ℕ} (y : YCoord s → ℂ) : MvPolynomial (YCoord s) ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval fun m => if m = .c .Bp then Polynomial.X else Polynomial.C (y m)

/-- The polynomial `bpLine y f` at `b` is the value of `f` at `y` with the coordinate `b_p`
replaced by `b`. -/
theorem eval_bpLine {s : ℕ} (y : YCoord s → ℂ) (b : ℂ) (f : MvPolynomial (YCoord s) ℂ) :
    (bpLine y f).eval b = eval (Function.update y (.c .Bp) b) f := by
  have h : (Polynomial.evalRingHom b).comp (bpLine y).toRingHom =
      eval (Function.update y (.c .Bp) b) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [bpLine]
    · intro m
      by_cases hm : m = .c .Bp <;> simp [bpLine, hm, Function.update_apply]
  exact RingHom.congr_fun h f

/-- With at least two columns, `y_T` is a zero of `Yideal s`. -/
theorem yPtY_mem_of_two_le (μ lam : YoungDiagram) {s : ℕ} (ι : Window.Skew μ lam ≃ Fin s)
    (hs : IsVerticalStrip μ lam) (h2 : 2 ≤ (stripCols μ lam).card) :
    yPtY μ lam ι ∈ zeroLocus ℂ (Yideal s) := by
  intro f hf
  obtain ⟨c1, hc1, c2, hc2, hne⟩ := Finset.one_lt_card.1 h2
  let k1 : Window.Skew μ lam := ⟨(μ.colLen c1, c1), firstBox_mem μ lam hc1⟩
  let k2 : Window.Skew μ lam := ⟨(μ.colLen c2, c2), firstBox_mem μ lam hc2⟩
  have hk : ι k1 ≠ ι k2 := by
    intro h
    exact hne (congrArg (fun k : Window.Skew μ lam => k.1.2) (ι.injective h))
  have hrow1 : ∀ j, ((Window.skewMat μ lam .y).submatrix ι.symm ι.symm) (ι k1) j = 0 := by
    intro j
    rw [Matrix.submatrix_apply, Equiv.symm_apply_apply]
    exact skewMat_y_firstRow μ lam k1 rfl _
  have hrow2 : ∀ j, ((Window.skewMat μ lam .y).submatrix ι.symm ι.symm) (ι k2) j = 0 := by
    intro j
    rw [Matrix.submatrix_apply, Equiv.symm_apply_apply]
    exact skewMat_y_firstRow μ lam k2 rfl _
  have hadj : (matBY (yPtY μ lam ι)).adjugate = 0 := by
    rw [matBY_yPtY]
    exact adjugate_eq_zero_of_two_rows _ hk hrow1 hrow2
  have hdet : (matBY (yPtY μ lam ι)).det = 0 := by
    rw [matBY_yPtY]
    exact Matrix.det_eq_zero_of_row_eq_zero (ι k1) hrow1
  have hroot : ∀ b : ℂ, b ≠ 0 → (bpLine (yPtY μ lam ι) f).eval b = 0 := by
    intro b hb
    rw [eval_bpLine]
    apply (mem_Yideal_iff f).1 hf
    have hM : matBY (Function.update (yPtY μ lam ι) (.c .Bp) b) = matBY (yPtY μ lam ι) := by
      ext j i
      simp [matBY, Function.update_apply]
    refine ⟨by simpa using hb, fun i j => ?_, ?_⟩
    · rw [hM, hadj]
      simp [Function.update_apply, yPtY, skewXZero μ lam hs]
    · rw [hM, hdet]
      simp [Function.update_apply, yPtY]
  have hzero : bpLine (yPtY μ lam ι) f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro x hx
    exact hroot x hx
  have hy : Function.update (yPtY μ lam ι) (.c .Bp) 0 = yPtY μ lam ι := by
    funext m
    by_cases hm : m = .c .Bp
    · subst hm
      simp [yPtY]
    · simp [hm]
  have h := eval_bpLine (yPtY μ lam ι) 0 f
  rw [hzero, Polynomial.eval_zero, hy] at h
  exact h.symm

/-- With at most one column, `y_T` is not a zero of `Yideal s`. -/
theorem yPtY_not_mem_of_le_one (μ lam : YoungDiagram) {s : ℕ} (ι : Window.Skew μ lam ≃ Fin s)
    (h1 : (stripCols μ lam).card ≤ 1) : yPtY μ lam ι ∉ zeroLocus ℂ (Yideal s) := by
  intro hy
  cases s with
  | zero =>
    have h := hy _ (yMem21 0).2.2.2
    rw [map_add, map_mul, map_pow, aeval_eq_eval, eval_det_Bb, eval_apV, eval_bpV,
      Matrix.det_isEmpty] at h
    simp [yPtY] at h
  | succ t =>
    have hadj : (matBY (yPtY μ lam ι)).adjugate = 0 := by
      ext i j
      have h := hy _ ((yMem21 (t + 1)).1 i j)
      rw [map_sub, map_mul, aeval_eq_eval, eval_bpV, eval_Ab, eval_adj_Bb] at h
      simpa [yPtY] using h
    have hadjY : (Window.skewMat μ lam .y).adjugate = 0 := by
      rw [matBY_yPtY, Matrix.adjugate_submatrix_equiv_self] at hadj
      ext k l
      have h := congrFun (congrFun hadj (ι k)) (ι l)
      simpa using h
    have hne : (stripCols μ lam).Nonempty :=
      ⟨(ι.symm 0).1.2, Finset.mem_image_of_mem _ (ι.symm 0).2⟩
    obtain ⟨c0, hc0⟩ := Finset.card_eq_one.1 (le_antisymm h1 (Finset.card_pos.2 hne))
    have hcardS : Fintype.card (Window.Skew μ lam) = t + 1 :=
      (Fintype.card_congr ι).trans (Fintype.card_fin _)
    have hcard : lam.colLen c0 - μ.colLen c0 = t + 1 := by
      have h := card_skew_eq_sum μ lam
      rw [hc0, Finset.sum_singleton] at h
      rw [← h, ← hcardS]
      exact (Fintype.card_of_subtype (lam.cells \ μ.cells) fun _ => Iff.rfl).symm
    let g : Fin (t + 1) → Window.Skew μ lam := fun i =>
      ⟨(μ.colLen c0 + i, c0), by rw [mem_skew_iff]; have := i.2; omega⟩
    have hg : Function.Injective g := by
      intro a b hab
      have h := congrArg (fun k : Window.Skew μ lam => k.1.1) hab
      simp only [g] at h
      exact Fin.ext (by omega)
    have hbij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).2 ⟨hg, by rw [Fintype.card_fin, hcardS]⟩
    have hJ : (Window.skewMat μ lam .y).submatrix (Equiv.ofBijective g hbij)
        (Equiv.ofBijective g hbij) =
        Matrix.of fun i j : Fin (t + 1) => if (i : ℕ) = j + 1 then (1 : ℂ) else 0 := by
      ext i j
      simp only [Matrix.submatrix_apply, Window.skewMat, Matrix.of_apply, Equiv.ofBijective_apply,
        g, step, Prod.mk.injEq, and_true]
      congr 1
      apply propext
      omega
    have h0 : ((Window.skewMat μ lam .y).submatrix (Equiv.ofBijective g hbij)
        (Equiv.ofBijective g hbij)).adjugate (Fin.last t) 0 = 0 := by
      rw [Matrix.adjugate_submatrix_equiv_self, hadjY]
      rfl
    rw [hJ, Matrix.adjugate_fin_succ_eq_det_submatrix] at h0
    have hone : (Matrix.of fun i j : Fin (t + 1) => if (i : ℕ) = j + 1 then (1 : ℂ) else 0).submatrix
        (0 : Fin (t + 1)).succAbove (Fin.last t).succAbove = 1 := by
      ext a b
      simp [Fin.succAbove_zero, Fin.succAbove_last, Matrix.one_apply, Fin.ext_iff]
    rw [hone, Matrix.det_one, mul_one] at h0
    exact absurd h0 (pow_ne_zero _ (by norm_num))

/- Proof (source). `ktt_tangent_cones_note.tex`, proof of Theorem 2.3 (i):

If $\varrho=0$, then $n=s$, $Y_T=0$ and $y_T=0\in Y_s$. If $\varrho\ge1$, apply
Lemma~\ref{lem:schur} with $\mathsf R$, $\mathsf C$: the point $y_T$ has
$\det B_{11}=\pm1$, and its image is $(0,B_{11},0,0)$ with $0\in\CC^{2n^2+2}$, because
$A=0$, $a_p=b_p=0$ and $B_{12},B_{21},B_{22}$ vanish. For $n=1$ this point does not lie in
$Y_1$, so $y_T\notin Y_s$, which is (i) in that case. For $n\ge2$ it lies in $Y_n$, so
$y_T\in Y_s$

The Lean proof departs from this: it does not use Lemma 2.2. For $n \ge 2$ the rows of $Y_T$ of
the first boxes of two columns are $0$, so $\operatorname{adj}(Y_T) = 0$ and $\det Y_T = 0$. The
points $(0, 0, Y_T, b)$ with $b \ne 0$ then satisfy $A = \operatorname{adj}(B)/b_p$ and
$a_p = -\det(B)/b_p^2$, and a polynomial that vanishes at them for all $b \ne 0$ vanishes at
$b = 0$. For $n \le 1$ and $s \ge 1$ there is one column, $Y_T$ is in the order of the rows the
matrix with the entries $1$ at the places $(i + 1, i)$, and its minor without the first row and
the last column is $1$, so $b_p A - \operatorname{adj}(B)$, which is in the ideal of $Y_s$, does
not vanish at $y_T$. For $s = 0$ the element $\det B + a_p b_p^2 = 1 + a_p b_p^2$ of the ideal has
the value $1$ at $y_T$. (The statement includes $s = 0$ and $s = 1$, which
`ktt_tangent_cones_note.tex` excludes by $s \ge 2$.) -/
/-- `YPtZero` holds: for a vertical strip `λ/μ` with `s` boxes, the point `y_T = (0, X_T, Y_T, 0)`
is a zero of `Yideal s` if and only if the strip has at least two columns. -/
theorem yPtZero : YPtZero := by
  intro μ lam s ι hs
  constructor
  · intro hy
    by_contra h
    exact yPtY_not_mem_of_le_one μ lam ι (by omega) hy
  · exact yPtY_mem_of_two_le μ lam ι hs

end

end KTT

end UnionCorr
