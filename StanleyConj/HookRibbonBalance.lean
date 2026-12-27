import StanleyConj.HookRibbonNormal
import StanleyConj.HookRibbonModel

/-!
# The balance of the weights of a hook triple

For a hook `μ = (r+1, 1^l)` and `ν ⊆ λ` with `λ/ν` without squares, `r = a + e_h`,
`l = b + e_v`, this file computes the characters of the block data `rankBlockData`
(`HookRibbonRank`) and proves the identity of characters `rank_balance_char`:

`ch T_μ + ch T_λ + Q_W conj Q_W =
  (1 - (1-u)(1-v) Q_ν) conj Q_W + ch(residual) + ch(smooth) + ch(normal)`,

where `W = λ/ν`, the residual weights are those of the coordinates of `Y_{a,b}` at the
endpoints, the smooth weights are those of the chart changes and of the free coordinates of the
rank reduction, and the normal weights are `hookNormalWts r l ν lam`: the weights `i ε₁`
(`1 ≤ i ≤ r`), `j ε₂` (`1 ≤ j ≤ l`) and `ribbonNormalWts ν lam` (`HookRibbonNormal`). With the
tangent weights of `ν` on both sides this compares the characters of the full weight lists.

The characters are

* `tanChar_hookShape`: `ch T_μ = u^{r+1} v^{-l} + u^{-r} v^{l+1}
  + Σ_{i<r} (u^{i+1} + u^{-i} v) + Σ_{j<l} (u v^{-j} + v^{j+1})`;
* `rank_residual_char`: `u Q_S conj Q_T + v Q_T conj Q_S + u^{r+1} v^{-l} + u^{-r} v^{l+1}` for
  the characters `Q_S`, `Q_T` of the two sets of endpoints;
* `smooth_char`: `Σ_{j<l} u v^{-j} + Σ_{i<r} u^{-i} v` and the free weights;
* `freeWt_char`: the free weights in terms of the characters of the blocks of rows and columns;
* `colE_char_inl`, …, `rowE_char_last`: the characters of the blocks, `Q_H`, `v Q_V`,
  `Q_S = Q_W - Q_H - v Q_V` for the columns and `u Q_H`, `Q_V`, `Q_T = Q_W - u Q_H - Q_V` for the
  rows, where `Q_H`, `Q_V` are the characters of the boxes of `W` with a right and with an upper
  neighbour.

The identity then follows from `ribbonNormal_char` and the formula `tanChar_eq` for `ch T_λ`.
The statement and the proof are ours.

`normalSign_hook` is the sign condition on the normal weights: every weight `α ε₁ + β ε₂` of
`hookNormalWts r l ν lam` has `α > 0`, `β ≤ 0` or `α ≤ 0`, `β > 0`.
-/

open MvPolynomial Geo

noncomputable section

namespace SymFun.HookRibbon

open UnionCorr StairTC Window WGA.Onto UnionCorr.Table UnionCorr.TanChar

open Classical

/-! ## Characters -/

/-- `e^0 = 1`. -/
theorem ex_zero : ex (0 : TBasis →₀ ℤ) = 1 := rfl

/-- `e^w conj(e^w χ) = conj χ`. -/
theorem ex_mul_conj (w : TBasis →₀ ℤ) (χ : UnionCorr.Char) : ex w * conj (ex w * χ) = conj χ := by
  rw [conj_ex_mul, ← mul_assoc, ex_mul, add_neg_cancel, ex_zero, one_mul]

/-- The character of the weights `d + f(j) - g(i)` over the pairs `(i, j)`. -/
theorem sum_ex_pair {α β : Type*} [Fintype α] [Fintype β] (d : TBasis →₀ ℤ)
    (f : β → TBasis →₀ ℤ) (g : α → TBasis →₀ ℤ) :
    ∑ q : α × β, ex (d + f q.2 - g q.1) =
      ex d * ((∑ j, ex (f j)) * conj (∑ i, ex (g i))) := by
  rw [Fintype.sum_prod_type_right, ← conjHom_apply, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjHom_apply, conj_ex, ex_mul, ex_mul]
  refine congrArg ex ?_
  show d + f j - g i = d + (f j + -g i)
  abel

/-- `Q_λ = Q_ν + Q_{λ/ν}` for `ν ⊆ λ`. -/
theorem qChar_skew {ν lam : YoungDiagram} (hle : ν ≤ lam) :
    qChar lam.cells = qChar ν.cells + qChar (skewCells ν lam) := by
  rw [qChar, qChar, qChar, skewCells, add_comm]
  exact (Finset.sum_sdiff (YoungDiagram.cells_subset_iff.2 hle)).symm

/-- The character of the coordinates of `GL_n` near `1` is `Q_W conj Q_W` for `W = λ/ν`. The
same statement is `Zeta.Balance.gl_char` (`ZetaCharBalance.lean`), in a family file. -/
theorem skew_gl_char (ν lam : YoungDiagram) :
    ∑ p : Skew ν lam × Skew ν lam, ex (glWt ν lam p) =
      qChar (skewCells ν lam) * conj (qChar (skewCells ν lam)) := by
  have h := sum_ex_pair (0 : TBasis →₀ ℤ) (fun c : Skew ν lam => cellWt c.val)
    (fun c : Skew ν lam => cellWt c.val)
  have hq : ∑ c : Skew ν lam, ex (cellWt c.val) = qChar (skewCells ν lam) :=
    Finset.sum_coe_sort (lam.cells \ ν.cells) (fun c => ex (cellWt c))
  rw [hq, ex_zero, one_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [glWt, zero_add]

/-- Every multiset is the list of values of a function on some `Fin e`. -/
theorem exists_fin_enum {α : Type*} (s : Multiset α) :
    ∃ (e : ℕ) (w : Fin e → α), Finset.univ.val.map w = s :=
  ⟨s.toList.length, fun i => s.toList.get i, by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩

/-! ## The tangent character of a hook -/

/-- A row whose boxes are those with column index less than `n` has length `n`. -/
theorem rowLen_eq_of_mem {μ : YoungDiagram} {i n : ℕ} (h : ∀ j, (i, j) ∈ μ ↔ j < n) :
    μ.rowLen i = n := by
  rcases lt_trichotomy (μ.rowLen i) n with h1 | h1 | h1
  · exact absurd (YoungDiagram.mem_iff_lt_rowLen.1 ((h _).2 h1)) (lt_irrefl _)
  · exact h1
  · exact absurd ((h _).1 (YoungDiagram.mem_iff_lt_rowLen.2 h1)) (lt_irrefl _)

/-- A column whose boxes are those with row index less than `n` has length `n`. -/
theorem colLen_eq_of_mem {μ : YoungDiagram} {j n : ℕ} (h : ∀ i, (i, j) ∈ μ ↔ i < n) :
    μ.colLen j = n := by
  rcases lt_trichotomy (μ.colLen j) n with h1 | h1 | h1
  · exact absurd (YoungDiagram.mem_iff_lt_colLen.1 ((h _).2 h1)) (lt_irrefl _)
  · exact h1
  · exact absurd ((h _).1 (YoungDiagram.mem_iff_lt_colLen.2 h1)) (lt_irrefl _)

/-- The boxes of the hook `(r+1, 1^l)`: the first row with `r+1` boxes and the first column
with `l+1` boxes. -/
theorem mem_hookShape {r l : ℕ} {c : ℕ × ℕ} :
    c ∈ hookShape r l ↔ (c.1 < l + 1 ∧ c.2 < r + 1) ∧ (c.1 = 0 ∨ c.2 = 0) := by
  rw [← YoungDiagram.mem_cells]
  simp [hookShape]

/-- The first row of the hook `(r+1, 1^l)` has `r+1` boxes. -/
theorem hookShape_rowLen_zero (r l : ℕ) : (hookShape r l).rowLen 0 = r + 1 :=
  rowLen_eq_of_mem fun j => by
    rw [mem_hookShape]
    dsimp only
    omega

/-- The rows `1, …, l` of the hook `(r+1, 1^l)` have one box. -/
theorem hookShape_rowLen_succ {r l j : ℕ} (hj : j < l) : (hookShape r l).rowLen (j + 1) = 1 :=
  rowLen_eq_of_mem fun c => by
    rw [mem_hookShape]
    dsimp only
    omega

/-- The first column of the hook `(r+1, 1^l)` has `l+1` boxes. -/
theorem hookShape_colLen_zero (r l : ℕ) : (hookShape r l).colLen 0 = l + 1 :=
  colLen_eq_of_mem fun i => by
    rw [mem_hookShape]
    dsimp only
    omega

/-- The columns `1, …, r` of the hook `(r+1, 1^l)` have one box. -/
theorem hookShape_colLen_succ {r l c : ℕ} (hc : c < r) : (hookShape r l).colLen (c + 1) = 1 :=
  colLen_eq_of_mem fun i => by
    rw [mem_hookShape]
    dsimp only
    omega

/-- **The tangent character of the hook `(r+1, 1^l)`**: the two weights of the corner, of
the `r` other boxes of the first row and of the `l` other boxes of the first column. -/
theorem tanChar_hookShape (r l : ℕ) :
    tanChar (hookShape r l) =
      M ((r : ℤ) + 1) (-(l : ℤ)) + M (-(r : ℤ)) ((l : ℤ) + 1) +
        (∑ j ∈ Finset.range l, M 1 (-(j : ℤ)) + ∑ i ∈ Finset.range r, M (-(i : ℤ)) 1) +
        (∑ i ∈ Finset.range r, M ((i : ℤ) + 1) 0 + ∑ j ∈ Finset.range l, M 0 ((j : ℤ) + 1)) := by
  have hcorner : ex (uW (hookShape r l) (0, 0)) + ex (lW (hookShape r l) (0, 0)) =
      M ((r : ℤ) + 1) (-(l : ℤ)) + M (-(r : ℤ)) ((l : ℤ) + 1) := by
    have ea : (hookShape r l).arm (0, 0) = r := by
      simp [YoungDiagram.arm, hookShape_rowLen_zero]
    have el : (hookShape r l).leg (0, 0) = l := by
      simp [YoungDiagram.leg, hookShape_colLen_zero]
    rw [uW, lW, ea, el]
    rfl
  have harm : ∀ c ∈ Finset.range r,
      ex (uW (hookShape r l) (0, c + 1)) + ex (lW (hookShape r l) (0, c + 1)) =
        (fun k : ℕ => M ((k : ℤ) + 1) 0 + M (-(k : ℤ)) 1) (r - 1 - c) := by
    intro c hc
    have hc' := Finset.mem_range.1 hc
    have ea : (hookShape r l).arm (0, c + 1) = r - 1 - c := by
      simp only [YoungDiagram.arm, hookShape_rowLen_zero]
      omega
    have el : (hookShape r l).leg (0, c + 1) = 0 := by
      simp [YoungDiagram.leg, hookShape_colLen_succ hc']
    rw [uW, lW, ea, el]
    simp only [Nat.cast_zero, neg_zero, zero_add]
    rfl
  have hleg : ∀ j ∈ Finset.range l,
      ∑ c ∈ Finset.range ((hookShape r l).rowLen (j + 1)),
          (ex (uW (hookShape r l) (j + 1, c)) + ex (lW (hookShape r l) (j + 1, c))) =
        (fun k : ℕ => M 1 (-(k : ℤ)) + M 0 ((k : ℤ) + 1)) (l - 1 - j) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have ea : (hookShape r l).arm (j + 1, 0) = 0 := by
      simp [YoungDiagram.arm, hookShape_rowLen_succ hj']
    have el : (hookShape r l).leg (j + 1, 0) = l - 1 - j := by
      simp only [YoungDiagram.leg, hookShape_colLen_zero]
      omega
    rw [hookShape_rowLen_succ hj', Finset.sum_range_one, uW, lW, ea, el]
    simp only [Nat.cast_zero, neg_zero, zero_add]
    rfl
  rw [tanChar, sum_cells_rows (hookShape r l) (R := l + 1) (by rw [hookShape_colLen_zero]),
    Finset.sum_range_succ', hookShape_rowLen_zero, Finset.sum_range_succ', hcorner,
    Finset.sum_congr rfl hleg, Finset.sum_congr rfl harm,
    Finset.sum_range_reflect (fun k : ℕ => M 1 (-(k : ℤ)) + M 0 ((k : ℤ) + 1)) l,
    Finset.sum_range_reflect (fun k : ℕ => M ((k : ℤ) + 1) 0 + M (-(k : ℤ)) 1) r,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-! ## The normal weights of a hook triple -/

/-- **The weights normal to the chart of a hook triple** `(ν, (r+1, 1^l), λ)`: `i ε₁` for
`1 ≤ i ≤ r`, `j ε₂` for `1 ≤ j ≤ l`, and the weights `ribbonNormalWts ν lam` of the skew
shape. -/
def hookNormalWts (r l : ℕ) (ν lam : YoungDiagram) : Multiset (TBasis →₀ ℤ) :=
  (Multiset.range r).map (fun i : ℕ => wt2 ((i : ℤ) + 1) 0) +
    (Multiset.range l).map (fun j : ℕ => wt2 0 ((j : ℤ) + 1)) + ribbonNormalWts ν lam

/-- The character of `hookNormalWts`: `Σ_{i<r} u^{i+1} + Σ_{j<l} v^{j+1}` and the character of
`ribbonNormalWts`. -/
theorem hookNormalWts_char (r l : ℕ) (ν lam : YoungDiagram) :
    ((hookNormalWts r l ν lam).map ex).sum =
      (∑ i ∈ Finset.range r, M ((i : ℤ) + 1) 0 + ∑ j ∈ Finset.range l, M 0 ((j : ℤ) + 1)) +
        ((ribbonNormalWts ν lam).map ex).sum := by
  simp only [hookNormalWts, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
  rfl

/-- **The signs of the normal weights of a hook triple.** For `ν ⊆ λ` and `λ/ν` without
squares, every weight `α ε₁ + β ε₂` of `hookNormalWts r l ν lam` has `α > 0`, `β ≤ 0` or
`α ≤ 0`, `β > 0` (`NormalSign`). -/
theorem normalSign_hook {r l : ℕ} {ν lam : YoungDiagram} (hle : ν ≤ lam) (hsq : NoSquare ν lam)
    {w : TBasis →₀ ℤ} (hw : w ∈ hookNormalWts r l ν lam) : NormalSign w := by
  simp only [hookNormalWts, Multiset.mem_add, Multiset.mem_map, Multiset.mem_range] at hw
  rcases hw with (⟨i, -, rfl⟩ | ⟨j, -, rfl⟩) | hw
  · refine Or.inl ⟨?_, ?_⟩
    · rw [wt2_e1]
      omega
    · rw [wt2_e2]
  · refine Or.inr ⟨?_, ?_⟩
    · rw [wt2_e1]
    · rw [wt2_e2]
      omega
  · exact normalSign_ribbon hle hsq hw

/-! ## The coordinates of `Y_{a,b}` -/

/-- The coordinates of `Y_{a,b}`: two matrices and two pivots. -/
def yCoordEquiv (p : ℕ) : (Fin p × Fin p) ⊕ ((Fin p × Fin p) ⊕ Bool) ≃ YCoord p where
  toFun
    | .inl q => .A q.1 q.2
    | .inr (.inl q) => .B q.1 q.2
    | .inr (.inr true) => .U
    | .inr (.inr false) => .V
  invFun
    | .A i j => .inl (i, j)
    | .B j i => .inr (.inl (j, i))
    | .U => .inr (.inr true)
    | .V => .inr (.inr false)
  left_inv := by rintro (q | q | (_ | _)) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

/-- A sum over the coordinates of `Y_{a,b}`. -/
theorem sum_yCoord {A : Type*} [AddCommMonoid A] (p : ℕ) (f : YCoord p → A) :
    ∑ m, f m = ∑ q : Fin p × Fin p, f (.A q.1 q.2) +
      (∑ q : Fin p × Fin p, f (.B q.1 q.2) + (f .U + f .V)) := by
  rw [← Equiv.sum_comp (yCoordEquiv p) f, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_bool]
  rfl

/-! ## The characters of the blocks -/

section Blocks

variable {ν lam : YoungDiagram}

/-- `Q_H` as a sum over the type `HEdge` of the boxes with a right neighbour. -/
theorem wSum_nxt_x_eq :
    wSum ν lam (nxt ν lam .x) = ∑ c : HEdge ν lam, ex (cellWt c.val) := by
  rw [Finset.sum_coe_sort
    ((skewCells ν lam).filter fun c => (c.1, c.2 + 1) ∈ skewCells ν lam) (fun c => ex (cellWt c)),
    Finset.sum_filter, wSum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [nxt, ite_smul, one_smul, zero_smul]
  exact if_congr Iff.rfl rfl rfl

/-- `Q_V` as a sum over the type `VEdge` of the boxes with an upper neighbour. -/
theorem wSum_nxt_y_eq :
    wSum ν lam (nxt ν lam .y) = ∑ c : VEdge ν lam, ex (cellWt c.val) := by
  rw [Finset.sum_coe_sort
    ((skewCells ν lam).filter fun c => (c.1 + 1, c.2) ∈ skewCells ν lam) (fun c => ex (cellWt c)),
    Finset.sum_filter, wSum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [nxt, ite_smul, one_smul, zero_smul]
  exact if_congr Iff.rfl rfl rfl

variable (hsq : NoSquare ν lam) {p : ℕ} (src : Fin p ≃ SourceEnd ν lam)
  (tgt : Fin p ≃ TargetEnd ν lam)

/-- The first block of columns: the boxes with a right neighbour, `Q_H`. -/
theorem colE_char_inl :
    ∑ j : Fin (skewHEdges ν lam), ex (cellWt ((colE hsq src).symm (.inl j)).val) =
      wSum ν lam (nxt ν lam .x) := by
  rw [wSum_nxt_x_eq]
  exact Equiv.sum_comp (hEquiv ν lam).symm (fun c : HEdge ν lam => ex (cellWt c.val))

/-- The second block of columns: the boxes with a lower neighbour, `v Q_V`. -/
theorem colE_char_mid :
    ∑ j : Fin (skewVEdges ν lam), ex (cellWt ((colE hsq src).symm (.inr (.inl j))).val) =
      ex (wt2 0 1) * wSum ν lam (nxt ν lam .y) := by
  rw [wSum_nxt_y_eq, Finset.mul_sum, ← Equiv.sum_comp (vEquiv ν lam).symm
    (fun c : VEdge ν lam => ex (wt2 0 1) * ex (cellWt c.val))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [colE_symm_mid, UnionCorr.cellWt_step, dirWt_y, ← ex_mul]

/-- All columns: `Q_W`. -/
theorem colE_char :
    ∑ y, ex (cellWt ((colE hsq src).symm y).val) = qChar (skewCells ν lam) := by
  rw [Equiv.sum_comp (colE hsq src).symm (fun c : Skew ν lam => ex (cellWt c.val))]
  exact Finset.sum_coe_sort (lam.cells \ ν.cells) (fun c => ex (cellWt c))

/-- The last block of columns: `Q_S = Q_W - Q_H - v Q_V`. -/
theorem colE_char_last :
    ∑ n : Fin p, ex (cellWt ((colE hsq src).symm (.inr (.inr n))).val) =
      qChar (skewCells ν lam) - wSum ν lam (nxt ν lam .x) -
        ex (wt2 0 1) * wSum ν lam (nxt ν lam .y) := by
  have h := colE_char hsq src
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, colE_char_inl, colE_char_mid] at h
  linear_combination h

/-- The first block of rows: the boxes with a left neighbour, `u Q_H`. -/
theorem rowE_char_inl :
    ∑ i : Fin (skewHEdges ν lam), ex (cellWt ((rowE hsq tgt).symm (.inl i)).val) =
      ex (wt2 1 0) * wSum ν lam (nxt ν lam .x) := by
  rw [wSum_nxt_x_eq, Finset.mul_sum, ← Equiv.sum_comp (hEquiv ν lam).symm
    (fun c : HEdge ν lam => ex (wt2 1 0) * ex (cellWt c.val))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rowE_symm_inl, UnionCorr.cellWt_step, dirWt_x, ← ex_mul]

/-- The second block of rows: the boxes with an upper neighbour, `Q_V`. -/
theorem rowE_char_mid :
    ∑ j : Fin (skewVEdges ν lam), ex (cellWt ((rowE hsq tgt).symm (.inr (.inl j))).val) =
      wSum ν lam (nxt ν lam .y) := by
  rw [wSum_nxt_y_eq]
  exact Equiv.sum_comp (vEquiv ν lam).symm (fun c : VEdge ν lam => ex (cellWt c.val))

/-- All rows: `Q_W`. -/
theorem rowE_char :
    ∑ x, ex (cellWt ((rowE hsq tgt).symm x).val) = qChar (skewCells ν lam) := by
  rw [Equiv.sum_comp (rowE hsq tgt).symm (fun c : Skew ν lam => ex (cellWt c.val))]
  exact Finset.sum_coe_sort (lam.cells \ ν.cells) (fun c => ex (cellWt c))

/-- The last block of rows: `Q_T = Q_W - u Q_H - Q_V`. -/
theorem rowE_char_last :
    ∑ n : Fin p, ex (cellWt ((rowE hsq tgt).symm (.inr (.inr n))).val) =
      qChar (skewCells ν lam) - ex (wt2 1 0) * wSum ν lam (nxt ν lam .x) -
        wSum ν lam (nxt ν lam .y) := by
  have h := rowE_char hsq tgt
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, rowE_char_inl, rowE_char_mid] at h
  linear_combination h

end Blocks

/-! ## The free weights -/

/-- **The character of the free weights** `freeWt` in terms of the characters of the three
blocks of rows and of columns. -/
theorem freeWt_char {a b m₁ m₂ : ℕ} (dx dy : TBasis →₀ ℤ)
    (cR cC : Blk m₁ m₂ (a + b + 1) → TBasis →₀ ℤ) :
    ∑ f : FreeIdx m₁ m₂ (a + b + 1), ex (freeWt dx dy cR cC f) =
      ex dx * ((∑ j, ex (cC (.inl j))) * conj (∑ i, ex (cR (.inl i)))) +
        (ex dx * ((∑ j, ex (cC (.inr (.inl j))) + ∑ n, ex (cC (.inr (.inr n)))) *
            conj (∑ i, ex (cR (.inl i)))) +
          ex dx * ((∑ j, ex (cC (.inl j))) *
            conj (∑ j, ex (cR (.inr (.inl j))) + ∑ n, ex (cR (.inr (.inr n)))))) +
      (ex dy * ((∑ j, ex (cR (.inr (.inl j)))) * conj (∑ i, ex (cC (.inr (.inl i))))) +
        (ex dy * ((∑ n, ex (cR (.inr (.inr n)))) * conj (∑ i, ex (cC (.inr (.inl i))))) +
          ex dy * ((∑ j, ex (cR (.inr (.inl j)))) * conj (∑ n, ex (cC (.inr (.inr n))))))) := by
  have e1 : ∑ q : Fin m₁ × Fin m₁, ex (freeWt dx dy cR cC (.inl (.inl q))) =
      ex dx * ((∑ j, ex (cC (.inl j))) * conj (∑ i, ex (cR (.inl i)))) :=
    sum_ex_pair dx (fun j => cC (.inl j)) (fun i => cR (.inl i))
  have e2 : ∑ q : Fin m₁ × (Fin m₂ ⊕ Fin (a + b + 1)),
      ex (freeWt dx dy cR cC (.inl (.inr (.inl q)))) =
      ex dx * ((∑ j, ex (cC (.inr (.inl j))) + ∑ n, ex (cC (.inr (.inr n)))) *
        conj (∑ i, ex (cR (.inl i)))) :=
    (sum_ex_pair dx (fun y => cC (.inr y)) (fun i => cR (.inl i))).trans
      (by rw [Fintype.sum_sum_type])
  have e3 : ∑ q : (Fin m₂ ⊕ Fin (a + b + 1)) × Fin m₁,
      ex (freeWt dx dy cR cC (.inl (.inr (.inr q)))) =
      ex dx * ((∑ j, ex (cC (.inl j))) *
        conj (∑ j, ex (cR (.inr (.inl j))) + ∑ n, ex (cR (.inr (.inr n))))) :=
    (sum_ex_pair dx (fun j => cC (.inl j)) (fun x => cR (.inr x))).trans
      (by rw [Fintype.sum_sum_type])
  have e4 : ∑ q : Fin m₂ × Fin m₂, ex (freeWt dx dy cR cC (.inr (.inl q))) =
      ex dy * ((∑ j, ex (cR (.inr (.inl j)))) * conj (∑ i, ex (cC (.inr (.inl i))))) :=
    sum_ex_pair dy (fun j => cR (.inr (.inl j))) (fun i => cC (.inr (.inl i)))
  have e5 : ∑ q : Fin m₂ × Fin (a + b + 1), ex (freeWt dx dy cR cC (.inr (.inr (.inl q)))) =
      ex dy * ((∑ n, ex (cR (.inr (.inr n)))) * conj (∑ i, ex (cC (.inr (.inl i))))) :=
    sum_ex_pair dy (fun n => cR (.inr (.inr n))) (fun i => cC (.inr (.inl i)))
  have e6 : ∑ q : Fin (a + b + 1) × Fin m₂, ex (freeWt dx dy cR cC (.inr (.inr (.inr q)))) =
      ex dy * ((∑ j, ex (cR (.inr (.inl j)))) * conj (∑ n, ex (cC (.inr (.inr n))))) :=
    sum_ex_pair dy (fun j => cR (.inr (.inl j))) (fun n => cC (.inr (.inr n)))
  rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6]
  simp only [FreeIdx, Fintype.sum_sum_type]

/-! ## The characters of the block data of the rank reduction -/

section Rank

variable {r l a b : ℕ} {ν lam : YoungDiagram}

/-- The chart changes and the free weights. -/
theorem smooth_char (D : BlockData r l a b ν lam) :
    ∑ i, ex (D.smooth i) =
      (∑ j ∈ Finset.range l, M 1 (-(j : ℤ)) + ∑ i ∈ Finset.range r, M (-(i : ℤ)) 1) +
        ∑ j, ex (D.free j) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
    ← Fin.sum_univ_eq_sum_range (fun j => M 1 (-(j : ℤ))) l,
    ← Fin.sum_univ_eq_sum_range (fun i => M (-(i : ℤ)) 1) r]
  rfl

/-- The difference of the sums of the degrees of the two sets of endpoints is
`e_h ε₁ - e_v ε₂`. -/
theorem sum_src_sub_tgt (hsq : NoSquare ν lam) (src : Fin (a + b + 1) ≃ SourceEnd ν lam)
    (tgt : Fin (a + b + 1) ≃ TargetEnd ν lam) :
    ∑ i, cellWt (src i).val.val - ∑ i, cellWt (tgt i).val.val =
      wt2 (skewHEdges ν lam) (-(skewVEdges ν lam : ℤ)) := by
  let cR : Blk (skewHEdges ν lam) (skewVEdges ν lam) (a + b + 1) → TBasis →₀ ℤ :=
    fun x => cellWt ((rowE hsq tgt).symm x).val
  let cC : Blk (skewHEdges ν lam) (skewVEdges ν lam) (a + b + 1) → TBasis →₀ ℤ :=
    fun y => cellWt ((colE hsq src).symm y).val
  have h1 : ∀ i, cR (.inl i) = dirWt .x + cC (.inl i) := fun i => UnionCorr.cellWt_step .x _
  have h2 : ∀ j, cC (.inr (.inl j)) = dirWt .y + cR (.inr (.inl j)) :=
    fun j => UnionCorr.cellWt_step .y _
  have hs : ∑ x, cR x = ∑ y, cC y :=
    (Equiv.sum_comp (rowE hsq tgt).symm (fun c => cellWt c.val)).trans
      (Equiv.sum_comp (colE hsq src).symm (fun c => cellWt c.val)).symm
  refine (sum_ends h1 h2 hs).trans ?_
  rw [dirWt_x, dirWt_y, wt2_nsmul, wt2_nsmul, wt2_sub]
  congr 1 <;> ring

variable (hh : r = a + skewHEdges ν lam) (hv : l = b + skewVEdges ν lam) (hsq : NoSquare ν lam)
  (src : Fin (a + b + 1) ≃ SourceEnd ν lam) (tgt : Fin (a + b + 1) ≃ TargetEnd ν lam)

/-- **The character of the residual weights** of `rankBlockData`: the entries of the two
matrices at the endpoints, and the two pivots with the weights `(r+1) ε₁ - l ε₂` and
`-r ε₁ + (l+1) ε₂` of the corner of the hook. -/
theorem rank_residual_char :
    ∑ m, ex ((rankBlockData hh hv hsq src tgt).residual m) =
      ex (wt2 1 0) * ((∑ n, ex (cellWt (src n).val.val)) *
          conj (∑ n, ex (cellWt (tgt n).val.val))) +
        (ex (wt2 0 1) * ((∑ n, ex (cellWt (tgt n).val.val)) *
            conj (∑ n, ex (cellWt (src n).val.val))) +
          (M ((r : ℤ) + 1) (-(l : ℤ)) + M (-(r : ℤ)) ((l : ℤ) + 1))) := by
  subst hh hv
  have hA := sum_ex_pair (dirWt .x) (fun j : Fin (a + b + 1) => cellWt (src j).val.val)
    (fun i : Fin (a + b + 1) => cellWt (tgt i).val.val)
  have hB := sum_ex_pair (dirWt .y) (fun i : Fin (a + b + 1) => cellWt (tgt i).val.val)
    (fun j : Fin (a + b + 1) => cellWt (src j).val.val)
  have hp := matrixHom_pivots (a := a) (b := b) (fun i => cellWt (src i).val.val)
    (fun i => cellWt (tgt i).val.val)
  rw [sum_src_sub_tgt hsq src tgt] at hp
  have hU : (rankBlockData rfl rfl hsq src tgt).residual .U =
      wt2 (((a + skewHEdges ν lam : ℕ) : ℤ) + 1) (-((b + skewVEdges ν lam : ℕ) : ℤ)) := by
    refine hp.1.trans ?_
    rw [wt2_add]
    congr 1 <;> push_cast <;> ring
  have hV : (rankBlockData rfl rfl hsq src tgt).residual .V =
      wt2 (-((a + skewHEdges ν lam : ℕ) : ℤ)) (((b + skewVEdges ν lam : ℕ) : ℤ) + 1) := by
    refine hp.2.trans ?_
    rw [wt2_sub]
    congr 1 <;> push_cast <;> ring
  rw [sum_yCoord, hU, hV, ← dirWt_x, ← dirWt_y, ← hA, ← hB]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ => ?_)
    (congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ => ?_) rfl)
  · exact congrArg ex (matrixHom_weights _ _ q.1 q.2).1
  · exact congrArg ex (matrixHom_weights _ _ q.2 q.1).2

/-- **The character of the free weights** of `rankBlockData`, in terms of the characters `Q_H`,
`Q_V` of the boxes of `W = λ/ν` with a right and with an upper neighbour and of `Q_W`. -/
theorem rank_free_char :
    ∑ j, ex ((rankBlockData hh hv hsq src tgt).free j) =
      ex (wt2 1 0) * (wSum ν lam (nxt ν lam .x) *
          conj (ex (wt2 1 0) * wSum ν lam (nxt ν lam .x))) +
        (ex (wt2 1 0) * ((ex (wt2 0 1) * wSum ν lam (nxt ν lam .y) +
              (qChar (skewCells ν lam) - wSum ν lam (nxt ν lam .x) -
                ex (wt2 0 1) * wSum ν lam (nxt ν lam .y))) *
            conj (ex (wt2 1 0) * wSum ν lam (nxt ν lam .x))) +
          ex (wt2 1 0) * (wSum ν lam (nxt ν lam .x) *
            conj (wSum ν lam (nxt ν lam .y) +
              (qChar (skewCells ν lam) - ex (wt2 1 0) * wSum ν lam (nxt ν lam .x) -
                wSum ν lam (nxt ν lam .y))))) +
      (ex (wt2 0 1) * (wSum ν lam (nxt ν lam .y) *
          conj (ex (wt2 0 1) * wSum ν lam (nxt ν lam .y))) +
        (ex (wt2 0 1) * ((qChar (skewCells ν lam) - ex (wt2 1 0) * wSum ν lam (nxt ν lam .x) -
              wSum ν lam (nxt ν lam .y)) *
            conj (ex (wt2 0 1) * wSum ν lam (nxt ν lam .y))) +
          ex (wt2 0 1) * (wSum ν lam (nxt ν lam .y) *
            conj (qChar (skewCells ν lam) - wSum ν lam (nxt ν lam .x) -
              ex (wt2 0 1) * wSum ν lam (nxt ν lam .y))))) := by
  refine (Equiv.sum_comp (freeEquiv hh hv).symm fun f => ex (freeWt (dirWt .x) (dirWt .y)
    (fun x => cellWt ((rowE hsq tgt).symm x).val)
    (fun y => cellWt ((colE hsq src).symm y).val) f)).trans ?_
  rw [freeWt_char, colE_char_inl, colE_char_mid, colE_char_last, rowE_char_inl, rowE_char_mid,
    rowE_char_last, dirWt_x, dirWt_y]

/-- **The balance of the weights of a hook triple.** Let `ν ⊆ λ`, let `W = λ/ν` have no
`2 × 2` square, and let `r = a + e_h`, `l = b + e_v`. Then

`ch T_{(r+1, 1^l)} + ch T_λ + Q_W conj Q_W =
  (1 - (1-u)(1-v) Q_ν) conj Q_W + ch(residual) + ch(smooth) + ch(hookNormalWts)`

for the residual and smooth weights of `rankBlockData`. -/
theorem rank_balance_char (hle : ν ≤ lam) :
    tanChar (hookShape r l) + tanChar lam +
        qChar (skewCells ν lam) * conj (qChar (skewCells ν lam)) =
      (1 - (1 - ex (wt2 1 0)) * (1 - ex (wt2 0 1)) * qChar ν.cells) *
          conj (qChar (skewCells ν lam)) +
        (∑ m, ex ((rankBlockData hh hv hsq src tgt).residual m)) +
        (∑ i, ex ((rankBlockData hh hv hsq src tgt).smooth i)) +
        ((hookNormalWts r l ν lam).map ex).sum := by
  have hS := colE_char_last hsq src
  have hT := rowE_char_last hsq tgt
  simp only [colE_symm_last] at hS
  simp only [rowE_symm_last] at hT
  have hP := ex_mul_conj (wt2 1 0) (wSum ν lam (nxt ν lam .x))
  have hQ := ex_mul_conj (wt2 0 1) (wSum ν lam (nxt ν lam .y))
  have huv : ex (wt2 1 1) = ex (wt2 1 0) * ex (wt2 0 1) := by
    rw [ex_mul, wt2_add]
    rfl
  rw [tanChar_hookShape, tanChar_eq lam, rank_residual_char, smooth_char, rank_free_char,
    hookNormalWts_char, ribbonNormal_char hle hsq, hS, hT, qChar_skew hle, huv]
  simp only [conj_add, conj_sub]
  rw [← hP, ← hQ]
  ring

end Rank

end SymFun.HookRibbon
