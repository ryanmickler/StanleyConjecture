import StanleyConj.KTTSchurTCMaps
import StanleyConj.ZetaLinkTableA

/-!
# The point `y_T` of a vertical strip, in blocks

This file puts the point `y_T = (0, X_T, Y_T, 0)` of a vertical strip `λ/μ` in blocks and proves
that it is a base point in the sense of `KTTSchurTCMaps.lean` (`basePt_yPtY`). It is used for
`UnionCorr.Zeta.SchurTCw` in `KTTSchurTC.lean`. With `R` the boxes of `λ/μ` that are not first in
their column and `C` those that are not last, the block of `Y_T` in the rows `R` and the columns
`C` is a permutation matrix, and the other three blocks are `0`.

**Sources.** Ours, unpublished: `ktt_tangent_cones_note.tex` (version of 8 December 2026),
proof of Theorem 2.3.

The declarations:
* `eRow`, `eCol`: bijections of `Fin s` with `Fin (s - n) ⊕ Fin n`. `eCol` sends the boxes that
  are not last to the first summand, in some order, and the last box of the `i`-th column of the
  strip (the order of `stripCol`) to `i` in the second. `eRow` sends the box `y · b` (`boxUp`)
  to the place of the box `b` in the first summand, and the first box of the `i`-th column to `i`
  in the second.
  With these the block `B₁₁` of `Y_T` is the identity matrix.
* `basePt_yPtY`: `y_T` is a `BasePt` for `eRow`, `eCol`.
-/

open Matrix MvPolynomial Geo

namespace UnionCorr

namespace KTT

noncomputable section

open Classical

section Boxes

variable (μ lam : YoungDiagram)

/-- The box is the first box of its column of `λ/μ`. -/
def IsFirstBox (b : Window.Skew μ lam) : Prop := b.1.1 = μ.colLen b.1.2

/-- The box is the last box of its column of `λ/μ`. -/
def IsLastBox (b : Window.Skew μ lam) : Prop := b.1.1 + 1 = lam.colLen b.1.2

theorem skew_bounds (b : Window.Skew μ lam) :
    μ.colLen b.1.2 ≤ b.1.1 ∧ b.1.1 < lam.colLen b.1.2 :=
  (mem_skew_iff μ lam b.1.1 b.1.2).1 b.2

/-- The bijection `b ↦ y · b` from the boxes of `λ/μ` that are not last in their column to those
that are not first. Here `y · b` is the box of the same column as `b` with row index one larger. -/
def boxUp : {b : Window.Skew μ lam // ¬ IsLastBox μ lam b} ≃
    {b : Window.Skew μ lam // ¬ IsFirstBox μ lam b} where
  toFun b := ⟨⟨(b.1.1.1 + 1, b.1.1.2), (mem_skew_iff μ lam _ _).2 (by
      have h1 := skew_bounds μ lam b.1
      have h2 : ¬ (b.1.1.1 + 1 = lam.colLen b.1.1.2) := b.2
      omega)⟩, by
      have h1 := skew_bounds μ lam b.1
      show ¬ (b.1.1.1 + 1 = μ.colLen b.1.1.2)
      omega⟩
  invFun b := ⟨⟨(b.1.1.1 - 1, b.1.1.2), (mem_skew_iff μ lam _ _).2 (by
      have h1 := skew_bounds μ lam b.1
      have h2 : ¬ (b.1.1.1 = μ.colLen b.1.1.2) := b.2
      omega)⟩, by
      have h1 := skew_bounds μ lam b.1
      have h2 : ¬ (b.1.1.1 = μ.colLen b.1.1.2) := b.2
      show ¬ (b.1.1.1 - 1 + 1 = lam.colLen b.1.1.2)
      omega⟩
  left_inv b := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (by simp) rfl
  right_inv b := by
    have h1 := skew_bounds μ lam b.1
    have h2 : ¬ (b.1.1.1 = μ.colLen b.1.1.2) := b.2
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (by show b.1.1.1 - 1 + 1 = b.1.1.1; omega) rfl

theorem boxUp_val (b : {b : Window.Skew μ lam // ¬ IsLastBox μ lam b}) :
    (boxUp μ lam b).1.1 = step .y b.1.1 := rfl

variable {n : ℕ} (hn : (stripCols μ lam).card = n)

/-- For the `i`-th column `c` of the strip, `μ'_c < λ'_c`: the column has a box of `λ/μ`. -/
theorem stripCol_lt (i : Fin n) :
    μ.colLen (stripCol μ lam hn i) < lam.colLen (stripCol μ lam hn i) :=
  (Zeta.mem_stripCols_iff μ lam _).1 (stripCol_mem μ lam hn i)

theorem stripCol_injective : Function.Injective (stripCol μ lam hn) :=
  fun _ _ h => Fin.rev_injective (((stripCols μ lam).orderEmbOfFin hn).injective h)

theorem exists_stripCol {c : ℕ} (hc : c ∈ stripCols μ lam) : ∃ i, stripCol μ lam hn i = c := by
  obtain ⟨a, ha⟩ := Zeta.exists_compCol μ lam hn hc
  refine ⟨a.rev, ?_⟩
  rw [← ha, stripCol, Fin.rev_rev]
  rfl

theorem snd_mem_stripCols (b : Window.Skew μ lam) : b.1.2 ∈ stripCols μ lam :=
  Finset.mem_image_of_mem _ b.2

/-- The first box of the `i`-th column of the strip. -/
def firstBox (i : Fin n) : Window.Skew μ lam :=
  ⟨(μ.colLen (stripCol μ lam hn i), stripCol μ lam hn i),
    firstBox_mem μ lam (stripCol_mem μ lam hn i)⟩

/-- The last box of the `i`-th column of the strip. -/
def lastBox (i : Fin n) : Window.Skew μ lam :=
  ⟨(lam.colLen (stripCol μ lam hn i) - 1, stripCol μ lam hn i), (mem_skew_iff μ lam _ _).2 (by
    have := stripCol_lt μ lam hn i
    omega)⟩

/-- The first boxes of the columns, numbered by the columns. -/
def firstEquiv : Fin n ≃ {b : Window.Skew μ lam // IsFirstBox μ lam b} :=
  Equiv.ofBijective (fun i => ⟨firstBox μ lam hn i, rfl⟩) (by
    constructor
    · intro i j h
      have h2 := congrArg (fun b : {b : Window.Skew μ lam // IsFirstBox μ lam b} => b.1.1.2) h
      exact stripCol_injective μ lam hn h2
    · rintro ⟨b, hb⟩
      obtain ⟨i, hi⟩ := exists_stripCol μ lam hn (snd_mem_stripCols μ lam b)
      refine ⟨i, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      have hb' : b.1.1 = μ.colLen b.1.2 := hb
      exact Prod.ext (by show μ.colLen (stripCol μ lam hn i) = b.1.1; rw [hi, hb']) hi)

/-- The last boxes of the columns, numbered by the columns. -/
def lastEquiv : Fin n ≃ {b : Window.Skew μ lam // IsLastBox μ lam b} :=
  Equiv.ofBijective (fun i => ⟨lastBox μ lam hn i, by
      have := stripCol_lt μ lam hn i
      show lam.colLen (stripCol μ lam hn i) - 1 + 1 = lam.colLen (stripCol μ lam hn i)
      omega⟩) (by
    constructor
    · intro i j h
      have h2 := congrArg (fun b : {b : Window.Skew μ lam // IsLastBox μ lam b} => b.1.1.2) h
      exact stripCol_injective μ lam hn h2
    · rintro ⟨b, hb⟩
      obtain ⟨i, hi⟩ := exists_stripCol μ lam hn (snd_mem_stripCols μ lam b)
      refine ⟨i, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      have hb' : b.1.1 + 1 = lam.colLen b.1.2 := hb
      exact Prod.ext (by show lam.colLen (stripCol μ lam hn i) - 1 = b.1.1; rw [hi]; omega) hi)

variable {s : ℕ} (ι : Window.Skew μ lam ≃ Fin s)

/-- The boxes that are not last, numbered in some order. -/
def nlEquiv : {b : Window.Skew μ lam // ¬ IsLastBox μ lam b} ≃ Fin (s - n) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_congr ι, Fintype.card_fin,
      Fintype.card_congr (lastEquiv μ lam hn).symm, Fintype.card_fin])

/-- The columns of `B` in blocks: the boxes that are not last, then the last boxes. -/
def eCol : Fin s ≃ Fin (s - n) ⊕ Fin n :=
  ι.symm.trans ((Equiv.sumCompl (IsLastBox μ lam)).symm.trans ((Equiv.sumComm _ _).trans
    (Equiv.sumCongr (nlEquiv μ lam hn ι) (lastEquiv μ lam hn).symm)))

/-- The rows of `B` in blocks: the boxes that are not first, then the first boxes. -/
def eRow : Fin s ≃ Fin (s - n) ⊕ Fin n :=
  ι.symm.trans ((Equiv.sumCompl (IsFirstBox μ lam)).symm.trans ((Equiv.sumComm _ _).trans
    (Equiv.sumCongr ((boxUp μ lam).symm.trans (nlEquiv μ lam hn ι)) (firstEquiv μ lam hn).symm)))

theorem eCol_symm_inl (a : Fin (s - n)) :
    ι.symm ((eCol μ lam hn ι).symm (Sum.inl a)) = ((nlEquiv μ lam hn ι).symm a).1 := by
  simp [eCol]

/-- The index `i` of the second block of columns corresponds under `eCol` to the last box of the
`i`-th column of the strip. -/
theorem eCol_symm_inr (i : Fin n) :
    ι.symm ((eCol μ lam hn ι).symm (Sum.inr i)) = lastBox μ lam hn i := by
  simp [eCol, lastEquiv]
  rfl

theorem eRow_symm_inl (a : Fin (s - n)) :
    ι.symm ((eRow μ lam hn ι).symm (Sum.inl a)) =
      (boxUp μ lam ((nlEquiv μ lam hn ι).symm a)).1 := by
  simp [eRow]

/-- The index `i` of the second block of rows corresponds under `eRow` to the first box of the
`i`-th column of the strip. -/
theorem eRow_symm_inr (i : Fin n) :
    ι.symm ((eRow μ lam hn ι).symm (Sum.inr i)) = firstBox μ lam hn i := by
  simp [eRow, firstEquiv]
  rfl

/- Proof (source). `ktt_tangent_cones_note.tex`, proof of Theorem 2.3:

A box of $\lambda/\mu$ is alone in its row, so $x$ maps it into $I_\lambda$: $X_T=0$.
[...] In the basis of the boxes, $Y_T$ has the
entry $1$ in the row of $yb$ and the column of $b$ for every box $b$ that is not a last
box, and no other entries. Let $\mathsf R$ be the set of the boxes that are not first
boxes and $\mathsf C$ the set of those that are not last boxes; both have $\varrho$
elements. The block of $Y_T$ in the rows $\mathsf R$ and the columns $\mathsf C$ is a
permutation matrix, and the other three blocks are $0$.

In Lean the rows $\mathsf R$ are numbered so that $yb$ has the number of $b$, and the block is
the identity matrix. -/
/-- For a vertical strip `λ/μ`, the point `y_T` (`yPtY`) is a `BasePt` for the bijections `eRow`,
`eCol`: its coordinates `a_p`, `b_p` and `A` are `0`, and its matrix `B` in blocks is
`(1, 0; 0, 0)`. -/
theorem basePt_yPtY (hs : IsVerticalStrip μ lam) :
    BasePt (eRow μ lam hn ι) (eCol μ lam hn ι) (yPtY μ lam ι) where
  ap := rfl
  bp := rfl
  A i j := by
    show Window.skewMat μ lam .x (ι.symm i) (ι.symm j) = 0
    rw [skewXZero μ lam hs]
    rfl
  B := by
    ext x y
    show matBY (yPtY μ lam ι) ((eRow μ lam hn ι).symm x) ((eCol μ lam hn ι).symm y) = _
    rw [matBY_yPtY, Matrix.submatrix_apply]
    rcases x with a | i
    · rw [eRow_symm_inl]
      rcases y with b | j
      · rw [eCol_symm_inl, fromBlocks_apply₁₁, Matrix.one_apply]
        simp only [Window.skewMat, boxUp_val]
        have key : (step .y ((nlEquiv μ lam hn ι).symm a).1.1 =
            step .y ((nlEquiv μ lam hn ι).symm b).1.1) ↔ a = b := by
          constructor
          · intro h
            have h1 : ((nlEquiv μ lam hn ι).symm a).1.1 = ((nlEquiv μ lam hn ι).symm b).1.1 := by
              simp only [step, Prod.mk.injEq, add_left_inj] at h
              exact Prod.ext h.1 h.2
            exact (nlEquiv μ lam hn ι).symm.injective (Subtype.ext (Subtype.ext h1))
          · rintro rfl
            rfl
        by_cases hab : a = b
        · exact (if_pos (key.2 hab)).trans (if_pos hab).symm
        · exact (if_neg (fun h => hab (key.1 h))).trans (if_neg hab).symm
      · rw [eCol_symm_inr, fromBlocks_apply₁₂, Matrix.zero_apply]
        simp only [Window.skewMat, boxUp_val]
        refine if_neg ?_
        intro h
        have h1 : ((nlEquiv μ lam hn ι).symm a).1.1 = (lastBox μ lam hn j).1 := by
          simp only [step, Prod.mk.injEq, add_left_inj] at h
          exact Prod.ext h.1 h.2
        apply ((nlEquiv μ lam hn ι).symm a).2
        have h2 := stripCol_lt μ lam hn j
        show ((nlEquiv μ lam hn ι).symm a).1.1.1 + 1 = lam.colLen ((nlEquiv μ lam hn ι).symm a).1.1.2
        rw [h1]
        show lam.colLen (stripCol μ lam hn j) - 1 + 1 = lam.colLen (stripCol μ lam hn j)
        omega
    · rw [eRow_symm_inr, skewMat_y_firstRow μ lam (firstBox μ lam hn i) rfl]
      rcases y with b | j
      · rw [fromBlocks_apply₂₁, Matrix.zero_apply]
      · rw [fromBlocks_apply₂₂, Matrix.zero_apply]

end Boxes

end

end KTT

end UnionCorr
