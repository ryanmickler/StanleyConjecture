import StanleyConj.KTTDefs

/-!
# Vertical strips: `StripOrder`, `SkewXZero`, `SkewYRank`, `StripHookLp`, `StripHomCorner`

This file proves five combinatorial statements of `KTTDefs.lean` about a vertical strip `λ/μ`
with `s` boxes in `n` columns: the order of the column lengths (`StripOrder`), `X_T = 0`
(`SkewXZero`), `rank Y_T = s - n` (`SkewYRank`), and the values of the character map `stripHom` on
the lower hook of the pivot (`StripHookLp`) and in the case of one box per column
(`StripHomCorner`). Here `X_T`, `Y_T` are the matrices of multiplication by `x` and `y` on the
boxes of `λ/μ`, and `μ'_c`, `λ'_c` are the lengths of column `c`.

**Sources.** Ours, unpublished: `ktt_tangent_cones_note.tex` (version of 8 December 2026), §2
(proof of Theorem 2.3 and (2.2)).
-/

open MvPolynomial Geo

namespace UnionCorr

namespace KTT

/-! ## Boxes and columns -/

/-- The box `(r, c)` lies in `λ/μ` exactly when `μ'_c ≤ r < λ'_c`, where `μ'_c`, `λ'_c` are the
lengths of column `c`. -/
theorem mem_skew_iff (μ lam : YoungDiagram) (r c : ℕ) :
    (r, c) ∈ lam.cells \ μ.cells ↔ μ.colLen c ≤ r ∧ r < lam.colLen c := by
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen]
  omega

/-- If `μ ⊆ λ`, then `μ'_c ≤ λ'_c` for every column `c`. -/
theorem colLen_le_of_le {μ lam : YoungDiagram} (h : μ ≤ lam) (c : ℕ) :
    μ.colLen c ≤ lam.colLen c := by
  by_contra hlt
  push_neg at hlt
  have h1 : (lam.colLen c, c) ∈ μ := YoungDiagram.mem_iff_lt_colLen.2 hlt
  have h2 : (lam.colLen c, c) ∈ lam := h h1
  rw [YoungDiagram.mem_iff_lt_colLen] at h2
  exact lt_irrefl _ h2

/-- The `i`-th column `stripCol i` of the strip contains a box of `λ/μ`. -/
theorem stripCol_mem (μ lam : YoungDiagram) {n : ℕ} (hn : (stripCols μ lam).card = n)
    (i : Fin n) : stripCol μ lam hn i ∈ stripCols μ lam :=
  Finset.orderEmbOfFin_mem _ hn _

/-- The sum of `f` over the `n` columns of the strip in the order of `stripCol` equals the sum of
`f` over the set `stripCols μ λ` of columns that contain boxes of `λ/μ`. -/
theorem sum_stripCol {M : Type*} [AddCommMonoid M] (μ lam : YoungDiagram) {n : ℕ}
    (hn : (stripCols μ lam).card = n) (f : ℕ → M) :
    ∑ i : Fin n, f (stripCol μ lam hn i) = ∑ c ∈ stripCols μ lam, f c := by
  have himg : (Finset.univ : Finset (Fin n)).image ((stripCols μ lam).orderEmbOfFin hn) =
      stripCols μ lam := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin]
  have h1 : ∑ i : Fin n, f (stripCol μ lam hn i) =
      ∑ i : Fin n, f ((stripCols μ lam).orderEmbOfFin hn i) :=
    Fintype.sum_equiv Fin.revPerm _ _ fun i => rfl
  have h2 : ∑ c ∈ (Finset.univ : Finset (Fin n)).image ((stripCols μ lam).orderEmbOfFin hn), f c =
      ∑ i : Fin n, f ((stripCols μ lam).orderEmbOfFin hn i) :=
    Finset.sum_image fun x _ y _ hxy => ((stripCols μ lam).orderEmbOfFin hn).injective hxy
  rw [h1, ← h2, himg]

/-- The number of boxes of `λ/μ` is the sum of the heights of its columns. -/
theorem card_skew_eq_sum (μ lam : YoungDiagram) :
    (lam.cells \ μ.cells).card = ∑ c ∈ stripCols μ lam, (lam.colLen c - μ.colLen c) := by
  unfold stripCols
  rw [Finset.card_eq_sum_card_image Prod.snd]
  apply Finset.sum_congr rfl
  intro c _
  have h : (lam.cells \ μ.cells).filter (fun a => a.2 = c) =
      (Finset.Ico (μ.colLen c) (lam.colLen c)).image fun r => (r, c) := by
    ext ⟨r, c'⟩
    simp only [Finset.mem_filter, mem_skew_iff, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨r, h1, rfl, rfl⟩
    · rintro ⟨r', h1, rfl, rfl⟩
      exact ⟨h1, rfl⟩
  rw [h, Finset.card_image_of_injective _ fun a b hab => (Prod.mk.inj hab).1, Nat.card_Ico]

/-! ## `StripOrder`, `SkewXZero` -/

/- Proof (source). Not a step of `ktt_tangent_cones_note.tex`. In TeX:

Let $c' < c$ and suppose $r := \mu'_{c'} < \lambda'_{c}$. Then $(r, c) \in \lambda$ and
$(r, c') \notin \mu$, so $\mu_r \le c' < c < \lambda_r$ and $\lambda_r \ge \mu_r + 2$, against the
definition of a vertical strip.

The Lean proof is this one. It does not use that $c$, $c'$ are columns of the strip. -/
/-- `StripOrder` holds: in a vertical strip `λ/μ`, for columns `c' < c` of the strip,
`λ'_c ≤ μ'_{c'}`. -/
theorem stripOrder : StripOrder := by
  intro μ lam hs c _ c' _ hcc
  by_contra hlt
  push_neg at hlt
  have h1 : (μ.colLen c', c) ∈ lam := YoungDiagram.mem_iff_lt_colLen.2 hlt
  have h2 : (μ.colLen c', c') ∉ μ := by
    rw [YoungDiagram.mem_iff_lt_colLen]
    exact lt_irrefl _
  rw [YoungDiagram.mem_iff_lt_rowLen] at h1 h2
  have := hs.2 (μ.colLen c')
  omega

/- Proof (source). `ktt_tangent_cones_note.tex`, proof of Theorem 2.3:

A box of $\lambda/\mu$ is alone in its row, so $x$ maps it into $I_\lambda$: $X_T=0$.

In TeX, with the rows and columns written out:

A nonzero entry of $X_T$ joins two boxes $(r, c)$, $(r, c + 1)$ of $\lambda/\mu$. Then
$\mu_r \le c$ and $c + 1 < \lambda_r \le \mu_r + 1$, a contradiction.

The Lean proof is this one. -/
/-- `SkewXZero` holds: for a vertical strip `λ/μ`, the matrix `X_T` of multiplication by `x` on
the boxes of `λ/μ` is `0`. -/
theorem skewXZero : SkewXZero := by
  intro μ lam hs
  ext k l
  simp only [Window.skewMat, Matrix.zero_apply]
  rw [if_neg]
  intro hkl
  have hk := k.2
  have hl := l.2
  rw [hkl] at hk
  rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hk hl
  have h1 : (l.1.1, l.1.2 + 1) ∈ lam := hk.1
  have h2 : (l.1.1, l.1.2) ∉ μ := hl.2
  rw [YoungDiagram.mem_iff_lt_rowLen] at h1 h2
  have := hs.2 l.1.1
  omega

/-! ## `SkewYRank` -/

/-- A box of `λ/μ` is `y` times a box of `λ/μ` exactly when it is not the first box of its
column. -/
theorem skew_step_iff (μ lam : YoungDiagram) (k : Window.Skew μ lam) :
    (∃ l : Window.Skew μ lam, k.1 = step .y l.1) ↔ k.1.1 ≠ μ.colLen k.1.2 := by
  obtain ⟨⟨r, c⟩, hk⟩ := k
  rw [mem_skew_iff] at hk
  constructor
  · rintro ⟨⟨⟨r', c'⟩, hl⟩, hkl⟩
    rw [mem_skew_iff] at hl
    simp only [step, Prod.mk.injEq] at hkl
    obtain ⟨rfl, rfl⟩ := hkl
    simp only
    omega
  · intro hne
    simp only at hne
    refine ⟨⟨(r - 1, c), ?_⟩, ?_⟩
    · rw [mem_skew_iff]
      omega
    · show (r, c) = (r - 1 + 1, c)
      rw [Nat.sub_add_cancel (by omega)]

/-- If the box `y · b_l` (the box of the same column as `b_l` with row index one larger) is the box
`b_k` of `λ/μ`, then the column `l` of `Y_T` is the basis vector of `b_k`. -/
theorem skewMat_y_transpose (μ lam : YoungDiagram) (k l : Window.Skew μ lam)
    (hk : k.1 = step .y l.1) :
    (Window.skewMat μ lam .y).transpose l = Pi.single k 1 := by
  funext k'
  simp only [Matrix.transpose_apply, Window.skewMat, Pi.single_apply]
  rw [← hk]
  simp only [Subtype.ext_iff]

/- Proof (source). `ktt_tangent_cones_note.tex`, proof of Theorem 2.3:

Two boxes of a column of a skew shape that are not adjacent have the boxes between them
in the shape, so the boxes of the strip in one column are in consecutive rows, and $y$
maps a box to the box above it in the strip, or into $I_\lambda$. Call $f_i:=x^{c_i}y^{r_i}$ the first and
$l_i:=x^{c_i}y^{r_i+k_i-1}$ the last box of the $i$-th column. In the basis of the boxes, $Y_T$ has the
entry $1$ in the row of $yb$ and the column of $b$ for every box $b$ that is not a last
box, and no other entries. Let $\mathsf R$ be the set of the boxes that are not first
boxes and $\mathsf C$ the set of those that are not last boxes; both have $\varrho$
elements. The block of $Y_T$ in the rows $\mathsf R$ and the columns $\mathsf C$ is a
permutation matrix, and the other three blocks are $0$.

`ktt_tangent_cones_note.tex` does not state the rank. It is $\varrho = s - n$ by this
description. In TeX, as the
Lean proof goes:

$Y_T e_l = e_k$ when the box $b_k = y \cdot b_l$ lies in $\lambda/\mu$ and $Y_T e_l = 0$
otherwise. The image of $Y_T$ is spanned by the $e_k$ with $b_k$ not the first box of its column,
and there are $s - n$ of them, one for each box except the $n$ first boxes of the columns.

The Lean proof is this one. It does not use that $\lambda/\mu$ is a vertical strip. -/
/-- `SkewYRank` holds: for a vertical strip `λ/μ` with `s` boxes in `n` columns, the matrix `Y_T`
of multiplication by `y` on the boxes of `λ/μ` has rank `s - n`. -/
theorem skewYRank : SkewYRank := by
  classical
  intro μ lam _
  let S := {k : Window.Skew μ lam // k.1.1 ≠ μ.colLen k.1.2}
  let b : S → (Window.Skew μ lam → ℂ) := fun k => Pi.single k.1 1
  have hb : LinearIndependent ℂ b := by
    have h := (Pi.basisFun ℂ (Window.Skew μ lam)).linearIndependent.comp
      (Subtype.val : S → Window.Skew μ lam) Subtype.val_injective
    convert h using 1
    funext k
    simp [b]
  have hspan : Submodule.span ℂ (Set.range (Window.skewMat μ lam .y).transpose) =
      Submodule.span ℂ (Set.range b) := by
    apply le_antisymm
    · apply Submodule.span_le.2
      rintro _ ⟨l, rfl⟩
      by_cases h : ∃ k : Window.Skew μ lam, k.1 = step .y l.1
      · obtain ⟨k, hk⟩ := h
        have hkS : k.1.1 ≠ μ.colLen k.1.2 := (skew_step_iff μ lam k).1 ⟨l, hk⟩
        rw [skewMat_y_transpose μ lam k l hk]
        exact Submodule.subset_span ⟨⟨k, hkS⟩, rfl⟩
      · have h0 : (Window.skewMat μ lam .y).transpose l = 0 := by
          funext k'
          simp only [Matrix.transpose_apply, Window.skewMat, Pi.zero_apply]
          rw [if_neg]
          intro hk'
          exact h ⟨k', hk'⟩
        rw [h0]
        exact Submodule.zero_mem _
    · apply Submodule.span_le.2
      rintro _ ⟨⟨k, hkS⟩, rfl⟩
      obtain ⟨l, hl⟩ := (skew_step_iff μ lam k).2 hkS
      apply Submodule.subset_span
      exact ⟨l, skewMat_y_transpose μ lam k l hl⟩
  rw [Matrix.rank, Matrix.range_mulVecLin,
    show Set.range (Window.skewMat μ lam .y).col = Set.range (Window.skewMat μ lam .y).transpose
      from rfl, hspan, finrank_span_eq_card hb]
  have hcard : (Finset.univ.filter fun k : Window.Skew μ lam => ¬ k.1.1 ≠ μ.colLen k.1.2).card =
      (stripCols μ lam).card := by
    apply Finset.card_bij (fun k _ => k.1.2)
    · intro k _
      exact Finset.mem_image_of_mem _ k.2
    · rintro ⟨⟨r, c⟩, hk⟩ h1 ⟨⟨r', c'⟩, hk'⟩ h2 hcc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1 h2
      simp only at hcc
      subst hcc
      apply Subtype.ext
      simp only [Prod.mk.injEq, and_true]
      omega
    · intro c hc
      obtain ⟨⟨r, c'⟩, hrc, rfl⟩ := Finset.mem_image.1 hc
      rw [mem_skew_iff] at hrc
      refine ⟨⟨(μ.colLen c', c'), ?_⟩, ?_, rfl⟩
      · rw [mem_skew_iff]
        omega
      · simp
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Window.Skew μ lam))) (fun k => k.1.1 ≠ μ.colLen k.1.2)
  rw [Fintype.card_subtype]
  rw [hcard, Finset.card_univ] at hsum
  omega

/-! ## `StripHookLp`, `StripHomCorner` -/

/-- `gHom rw cw bw` sends `row_i` to `rw i`. -/
theorem gHom_row {n : ℕ} (rw cw : Fin n → TBasis →₀ ℤ) (bw : TBasis →₀ ℤ) (i : Fin n) :
    gHom rw cw bw (row i) = rw i := by
  simp [gHom, row]

/-- `gHom rw cw bw` sends `col_j` to `cw j`. -/
theorem gHom_col {n : ℕ} (rw cw : Fin n → TBasis →₀ ℤ) (bw : TBasis →₀ ℤ) (j : Fin n) :
    gHom rw cw bw (col j) = cw j := by
  simp [gHom, col]

/-- `gHom rw cw bw` sends `β` to `bw`. -/
theorem gHom_bet {n : ℕ} (rw cw : Fin n → TBasis →₀ ℤ) (bw : TBasis →₀ ℤ) :
    gHom rw cw bw (bet : Wt n) = bw := by
  simp [gHom, bet]

/-- `(a ε₁ + b ε₂) + (c ε₁ + d ε₂) = (a + c) ε₁ + (b + d) ε₂` for the weights `wt2`. -/
theorem wt2_add (a b c d : ℤ) : wt2 a b + wt2 c d = wt2 (a + c) (b + d) := by
  simp only [wt2, Finsupp.single_add]
  abel

/-- `-(a ε₁ + b ε₂) = (-a) ε₁ + (-b) ε₂` for the weights `wt2`. -/
theorem wt2_neg (a b : ℤ) : -wt2 a b = wt2 (-a) (-b) := by
  simp only [wt2, Finsupp.single_neg]
  abel

/-- `k (a ε₁ + b ε₂) = (k a) ε₁ + (k b) ε₂` for an integer `k` and the weights `wt2`. -/
theorem wt2_zsmul (k a b : ℤ) : k • wt2 a b = wt2 (k * a) (k * b) := by
  simp only [wt2, smul_add, Finsupp.smul_single, smul_eq_mul]

theorem wt2_sum {ι : Type*} (s : Finset ι) (a b : ι → ℤ) :
    ∑ i ∈ s, wt2 (a i) (b i) = wt2 (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  simp only [wt2, Finset.sum_add_distrib, Finsupp.single_finset_sum]

/- Proof (source). `ktt_tangent_cones_note.tex`, the paragraph on the degrees in the proof of
Theorem 2.3, stated there without proof:

$b_p/\det B_{11}$ has the degree $(-1,s-1)$ of $b_p$; this is $-h_p$ at the characters
\eqref{eq:tij}, because $\sum_it_{ii}(T)-(n-1)(\eo+\et)=\eo-(s-1)\et$.

with (2.2):
$t_{ij}(T):=(1+c_j-c_i)\,\eo+(r_j-r_i-k_i+1)\,\et,\qquad\beta\mapsto\eo+\et .$
In TeX: $\sum_i t_{ii}(T) = n \varepsilon_1 + (n - \sum_i k_i)\varepsilon_2$ and
$\sum_i k_i = s$.

The Lean proof is this computation, with $k_i = \lambda'_{c_i} - \mu'_{c_i}$ and
$s = |\lambda| - |\mu|$. It uses $\mu \subseteq \lambda$ only. -/
/-- `StripHookLp` holds: for a vertical strip `λ/μ` with `s = |λ| - |μ|` boxes in `n` columns,
`stripHom` sends the lower hook of the pivot `hookLp n = Σ_i t_ii - (n - 1) β` to
`ε₁ - (s - 1) ε₂`. -/
theorem stripHookLp : StripHookLp := by
  intro μ lam n hn hs
  have hsize : ((lam.size - μ.size : ℕ) : ℤ) =
      ∑ i : Fin n, ((lam.colLen (stripCol μ lam hn i) : ℤ) - μ.colLen (stripCol μ lam hn i)) := by
    rw [sum_stripCol μ lam hn fun c => ((lam.colLen c : ℤ) - μ.colLen c)]
    have h1 : lam.size - μ.size = (lam.cells \ μ.cells).card :=
      (Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hs.1)).symm
    rw [h1, card_skew_eq_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [Nat.cast_sub (colLen_le_of_le hs.1 c)]
  have hterm : ∀ i : Fin n, stripHom μ lam hn (tt i i) =
      wt2 1 (1 - ((lam.colLen (stripCol μ lam hn i) : ℤ) - μ.colLen (stripCol μ lam hn i))) := by
    intro i
    rw [tt, map_add, stripHom, gHom_row, gHom_col, wt2_neg, wt2_add]
    congr 1 <;> ring
  rw [hookLp, map_sub, map_sum, map_zsmul]
  simp only [hterm]
  rw [stripHom, gHom_bet, wt2_sum, wt2_zsmul, sub_eq_add_neg, wt2_neg, wt2_add, hsize]
  congr 1
  · simp
  · rw [Finset.sum_sub_distrib]
    simp

/- Proof (source). Not a step of `ktt_tangent_cones_note.tex`. It compares (2.2) of
`ktt_tangent_cones_note.tex` with the
characters of the corner triples of `UnionGerm.lean`. In TeX: when $k_i = 1$ for every column,
$\mathrm{row}_i \mapsto -(c_i \varepsilon_1 + (r_i + k_i - 1)\varepsilon_2)
 = -(c_i \varepsilon_1 + r_i \varepsilon_2)$, and the values on $\mathrm{col}_j$ and $\beta$ are
the same in both definitions. -/
/-- `StripHomCorner` holds: for a vertical strip `λ/μ` in which every column has one box,
`stripHom` equals `cornerHom` of the columns `c_i` and the rows `μ'_{c_i}` of these boxes. -/
theorem stripHomCorner : StripHomCorner := by
  intro μ lam n hn _ hcol
  apply Finsupp.addHom_ext
  intro b y
  simp only [stripHom, cornerHom, gHom, LinearMap.toAddMonoidHom_coe,
    Finsupp.linearCombination_single]
  congr 1
  cases b with
  | row i =>
    simp only
    rw [hcol _ (stripCol_mem μ lam hn i)]
    congr 2
    push_cast
    ring
  | col j => rfl
  | beta => rfl

end KTT

end UnionCorr
