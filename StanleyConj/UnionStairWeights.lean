import StanleyConj.UnionStairDefs
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Weights at the staircase triples

This file computes the weights of the torus `𝕋` on the tangent space `V_{T_n}` at the staircase
triple `T_n`, and identifies them with the weights of `Y_n × ℂ^{n-1}` together with the weights
of the equations of the Zariski tangent space (`vtWts_stair`). `UnionStaircaseTC.lean` uses it.
Notation (`δ_m`, `T_n`, `Y_n`, `A`, `B`, `B_p`, `a_p`, `stairHom n`) as in the module docstring
of `UnionStairDefs.lean`.

**Sources.** `union_correspondence_note.tex` (version of 7 December 2026), Theorem 6.1 and
Corollary 6.3 (ii) (ours, unpublished).

* `wW_ne_zero`, `wW_deg`: the weights of `Y_n × ℂ^{n-1}` at `T_n` are nonzero, with no
  total-degree part.
* `vtWts_stair`: the weights of `V_{T_n}` are the weights of `Y_n × ℂ^{n-1}` (through `stairHom n`
  and `stairL n`) together with `ε₁, ε₂, 2ε₂, …, (n-2)ε₂` (`stairEq n`). The tangent weights of
  `δ_{n-1}` and `δ_n` are those of the entries of `A` and `B`, and those of `(2, 1^{n-2})` are
  those of `a_p`, `B_p`, the factor `ℂ^{n-1}` and `stairEq n`.

The auxiliary lemmas are in the namespace `StairTC.WeightsAux`: the values of `wW n` on the
coordinates (`wW_A`, `wW_B`, `wW_Bp`, `wW_ap`), the arms and legs of `δ_m` and `(2, 1^k)`, and the
bijections between the entries of `A`, `B` and the boxes of `δ_{n-1}`, `δ_n` (`A_split`,
`B_split`). The general lemmas (`wt2_*`, `chartWt_deg`, `chartWt_ne_zero`, `wT_ne_zero`, `wT_deg`,
`chartIdealT_homogeneous` with `isHomogeneousIdeal_span`, `cellWt_step`, `genMat_hom`, `comm_hom`)
are in `GenTangentConeDefs.lean`.
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

namespace StairTC

namespace WeightsAux

/-! ## The weights of `Y_n × ℂ^{n-1}` -/

/-- `stairHom n (row_i) = -((n - 1 - i) ε₁ + i ε₂)`. -/
theorem stairHom_row (n : ℕ) (i : Fin n) :
    stairHom n (row i) = wt2 (-((n : ℤ) - 1 - i)) (-(i : ℤ)) := by
  simp [stairHom, cornerHom, row, Finsupp.linearCombination_single, wt2_neg]

/-- `stairHom n (col_j) = (n - j) ε₁ + j ε₂`. -/
theorem stairHom_col (n : ℕ) (j : Fin n) :
    stairHom n (col j) = wt2 ((n : ℤ) - 1 - j + 1) (j : ℤ) := by
  simp [stairHom, cornerHom, col, Finsupp.linearCombination_single]

/-- `stairHom n β = ε₁ + ε₂`. -/
theorem stairHom_bet (n : ℕ) : stairHom n bet = wt2 1 1 := by
  simp [stairHom, cornerHom, bet, Finsupp.linearCombination_single]

/-- `stairHom n (t_ij) = (i - j + 1) ε₁ + (j - i) ε₂`. -/
theorem stairHom_tt (n : ℕ) (i j : Fin n) :
    stairHom n (tt i j) = wt2 ((i : ℤ) - j + 1) ((j : ℤ) - i) := by
  rw [tt, map_add, stairHom_row, stairHom_col, wt2_add]; congr 1 <;> ring

/-- `stairHom n (hookLp n) = ε₁ + (1 - n) ε₂`. -/
theorem stairHom_hookLp (n : ℕ) : stairHom n (hookLp n) = wt2 1 (1 - (n : ℤ)) := by
  rw [hookLp, map_sub, map_sum, map_zsmul, stairHom_bet]
  simp only [stairHom_tt, sub_self, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    wt2_zsmul, wt2_sub]
  rw [wt2_nsmul, wt2_sub]
  congr 1 <;> ring

/-- The weight of `A_ij` is `(i - j + 1) ε₁ + (j - i) ε₂`. -/
theorem wW_A (n : ℕ) (i j : Fin n) :
    wW n (Sum.inl (.c (.A i j))) = wt2 ((i : ℤ) - j + 1) ((j : ℤ) - i) := by
  simp [wW, wYL, wY, wP, stairHom_tt]

/-- The weight of `B_ji` is `(j - i) ε₁ + (1 + i - j) ε₂`. -/
theorem wW_B (n : ℕ) (j i : Fin n) :
    wW n (Sum.inl (.c (.B j i))) = wt2 ((j : ℤ) - i) (1 + (i : ℤ) - j) := by
  simp only [wW, wYL, wY, wP, Sum.elim_inl, map_sub, stairHom_bet, stairHom_tt, wt2_sub]
  congr 1 <;> ring

/-- The weight of `B_p` is `-ε₁ + (n - 1) ε₂`. -/
theorem wW_Bp (n : ℕ) : wW n (Sum.inl (.c .Bp)) = wt2 (-1) ((n : ℤ) - 1) := by
  simp only [wW, wYL, wY, wP, Sum.elim_inl, map_neg, stairHom_hookLp, wt2_neg]
  congr 1; ring

/-- The weight of `a_p` is `2 ε₁ + (2 - n) ε₂`. -/
theorem wW_ap (n : ℕ) : wW n (Sum.inl .ap) = wt2 2 (2 - (n : ℤ)) := by
  simp only [wW, wYL, wY, Sum.elim_inl, map_add, stairHom_hookLp, stairHom_bet, wt2_add]
  congr 1; ring

/-- The weights of the factor `ℂ^{n-1}` are `stairL n`. -/
theorem wW_inr (n : ℕ) (i : Fin (n - 1)) : wW n (Sum.inr i) = stairL n i := rfl

/-! ## Rows, columns, arms and legs -/

/-- A row length is determined by the cells of the row. -/
theorem rowLen_eq {μ : YoungDiagram} {i L : ℕ} (h : ∀ j, (i, j) ∈ μ ↔ j < L) : μ.rowLen i = L :=
  eq_of_forall_lt_iff fun j => by rw [← YoungDiagram.mem_iff_lt_rowLen, h]

/-- A column length is determined by the cells of the column. -/
theorem colLen_eq {μ : YoungDiagram} {j L : ℕ} (h : ∀ i, (i, j) ∈ μ ↔ i < L) : μ.colLen j = L :=
  eq_of_forall_lt_iff fun i => by rw [← YoungDiagram.mem_iff_lt_colLen, h]

/-- The cells of the staircase `δ_m` are the `(i, j)` with `i + j < m`. -/
theorem mem_stair {m : ℕ} {c : ℕ × ℕ} : c ∈ (stair m).cells ↔ c.1 + c.2 < m := by
  simp only [stair, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- Row `r` of the staircase `δ_m` has length `m - r` (and `0` for `r ≥ m`). -/
theorem rowLen_stair (m r : ℕ) : (stair m).rowLen r = m - r :=
  rowLen_eq fun j => by rw [← YoungDiagram.mem_cells, mem_stair]; omega

/-- Column `c` of the staircase `δ_m` has length `m - c` (and `0` for `c ≥ m`). -/
theorem colLen_stair (m c : ℕ) : (stair m).colLen c = m - c :=
  colLen_eq fun i => by rw [← YoungDiagram.mem_cells, mem_stair]; omega

/-- The arm of the box `(r, c)` of `δ_m` is `m - 1 - r - c`. -/
theorem arm_stair {m : ℕ} {c : ℕ × ℕ} (hc : c ∈ (stair m).cells) :
    ((stair m).arm c : ℤ) = m - 1 - c.1 - c.2 := by
  rw [mem_stair] at hc
  rw [YoungDiagram.arm, rowLen_stair]; omega

/-- The leg of the box `(r, c)` of `δ_m` is `m - 1 - r - c`. -/
theorem leg_stair {m : ℕ} {c : ℕ × ℕ} (hc : c ∈ (stair m).cells) :
    ((stair m).leg c : ℤ) = m - 1 - c.1 - c.2 := by
  rw [mem_stair] at hc
  rw [YoungDiagram.leg, colLen_stair]; omega

/-- A cell `(i, j)` lies in `(2, 1^k)` exactly when `i ≤ k`, `j < 2`, and `i = 0` or `j = 0`. -/
theorem mem_hook21 {k : ℕ} {c : ℕ × ℕ} :
    c ∈ (hook21 k).cells ↔ c.1 ≤ k ∧ c.2 < 2 ∧ (c.1 = 0 ∨ c.2 = 0) := by
  simp only [hook21, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- The cells of `(2, 1^k)` listed: `(0, 0)`, `(0, 1)` and `(i, 0)` for `1 ≤ i ≤ k`. -/
theorem hook21_cells_val (k : ℕ) : (hook21 k).cells.val =
    (0, 0) ::ₘ (0, 1) ::ₘ (Finset.Icc 1 k).val.map (fun i => (i, 0)) := by
  refine (Multiset.Nodup.ext (hook21 k).cells.nodup ?_).mpr ?_
  · refine Multiset.nodup_cons.mpr ⟨?_, Multiset.nodup_cons.mpr ⟨?_, ?_⟩⟩
    · simp [Prod.ext_iff]
    · simp
    · exact (Finset.Icc 1 k).nodup.map fun a b h => by simpa using h
  · rintro ⟨a, b⟩
    simp only [Finset.mem_val, mem_hook21, Multiset.mem_cons, Multiset.mem_map, Finset.mem_Icc,
      Prod.mk.injEq]
    constructor
    · intro h
      by_cases ha : a = 0
      · subst ha; omega
      · exact Or.inr (Or.inr ⟨a, ⟨by omega, by omega⟩, rfl, by omega⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, ⟨h1, h2⟩, rfl, rfl⟩) <;> omega

/-- The row lengths of `(2, 1^k)`. -/
theorem rowLen_hook21 (k i : ℕ) :
    (hook21 k).rowLen i = if i = 0 then 2 else if i ≤ k then 1 else 0 :=
  rowLen_eq fun j => by
    rw [← YoungDiagram.mem_cells, mem_hook21]; split_ifs <;> simp only <;> omega

/-- The column lengths of `(2, 1^k)`. -/
theorem colLen_hook21 (k j : ℕ) :
    (hook21 k).colLen j = if j = 0 then k + 1 else if j = 1 then 1 else 0 :=
  colLen_eq fun i => by
    rw [← YoungDiagram.mem_cells, mem_hook21]; split_ifs <;> simp only <;> omega

/-! ## Tangent weights -/

/-- The tangent weights `(arm c + 1) ε₁ - leg c ε₂` of the boxes `c` of `μ`. -/
def tw1 (μ : YoungDiagram) : Multiset (TBasis →₀ ℤ) :=
  μ.cells.val.map fun c => wt2 ((μ.arm c : ℤ) + 1) (-(μ.leg c : ℤ))

/-- The tangent weights `-arm c ε₁ + (leg c + 1) ε₂` of the boxes `c` of `μ`. -/
def tw2 (μ : YoungDiagram) : Multiset (TBasis →₀ ℤ) :=
  μ.cells.val.map fun c => wt2 (-(μ.arm c : ℤ)) ((μ.leg c : ℤ) + 1)

/-- The tangent weights of `H_{|μ|}` at `I_μ` split into the two weights of each box. -/
theorem tangentWts_eq (μ : YoungDiagram) : tangentWts μ = tw1 μ + tw2 μ := by
  simp only [tangentWts, tw1, tw2, Multiset.insert_eq_cons, Multiset.bind_cons,
    Multiset.bind_singleton]

/-- The weights of the entries `A_ij` are the first tangent weights of `δ_n` (for `i ≥ j`, the
box `(j, n - 1 - i)`) and the second tangent weights of `δ_{n-1}` (for `i < j`, the box
`(i, n - 1 - j)`). -/
theorem A_split (n : ℕ) :
    (Finset.univ : Finset (Fin n × Fin n)).val.map
      (fun p => wt2 ((p.1 : ℤ) - p.2 + 1) ((p.2 : ℤ) - p.1)) =
      tw1 (stair n) + tw2 (stair (n - 1)) := by
  rw [← Multiset.filter_add_not (fun p : Fin n × Fin n => p.2 ≤ p.1) Finset.univ.val,
    Multiset.map_add, tw1, tw2]
  congr 1
  · refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Finset.univ.nodup.filter _)
      (stair n).cells.nodup (fun p _ => ((p.2 : ℕ), n - 1 - (p.1 : ℕ))) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ h
      simp only [Multiset.mem_filter, Fin.le_iff_val_le_val, Finset.mem_val, Finset.mem_univ,
        true_and, mem_stair] at h ⊢
      omega
    · rintro ⟨i, j⟩ h1 ⟨i', j'⟩ h2 e
      simp only [Prod.mk.injEq, Fin.ext_iff] at e ⊢
      omega
    · rintro ⟨r, c⟩ h
      simp only [Finset.mem_val, mem_stair] at h
      refine ⟨(⟨n - 1 - c, by omega⟩, ⟨r, by omega⟩), ?_, ?_⟩
      · simp only [Multiset.mem_filter, Fin.le_iff_val_le_val, Finset.mem_val, Finset.mem_univ,
          true_and]
        omega
      · simp only [Prod.mk.injEq, true_and, and_true]; omega
    · rintro ⟨i, j⟩ h
      simp only [Multiset.mem_filter, Fin.le_iff_val_le_val, Finset.mem_val, Finset.mem_univ,
        true_and] at h
      have hc : ((j : ℕ), n - 1 - (i : ℕ)) ∈ (stair n).cells := by rw [mem_stair]; omega
      dsimp only
      rw [arm_stair hc, leg_stair hc]
      congr 1 <;> omega
  · refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Finset.univ.nodup.filter _)
      (stair (n - 1)).cells.nodup (fun p _ => ((p.1 : ℕ), n - 1 - (p.2 : ℕ))) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ h
      simp only [Multiset.mem_filter, Fin.le_iff_val_le_val, Finset.mem_val, Finset.mem_univ,
        true_and, mem_stair] at h ⊢
      omega
    · rintro ⟨i, j⟩ h1 ⟨i', j'⟩ h2 e
      simp only [Prod.mk.injEq, Fin.ext_iff] at e ⊢
      omega
    · rintro ⟨r, c⟩ h
      simp only [Finset.mem_val, mem_stair] at h
      refine ⟨(⟨r, by omega⟩, ⟨n - 1 - c, by omega⟩), ?_, ?_⟩
      · simp only [Multiset.mem_filter, Fin.le_iff_val_le_val, Finset.mem_val, Finset.mem_univ,
          true_and]
        omega
      · simp only [Prod.mk.injEq, true_and, and_true]; omega
    · rintro ⟨i, j⟩ h
      simp only [Multiset.mem_filter, Fin.le_iff_val_le_val, Finset.mem_val, Finset.mem_univ,
        true_and] at h
      have hc : ((i : ℕ), n - 1 - (j : ℕ)) ∈ (stair (n - 1)).cells := by rw [mem_stair]; omega
      dsimp only
      rw [arm_stair hc, leg_stair hc]
      congr 1 <;> omega

/-- The weights of the entries `B_ji` are the second tangent weights of `δ_n` (for `j ≤ i`, the
box `(j, n - 1 - i)`) and the first tangent weights of `δ_{n-1}` (for `j > i`, the box
`(i, n - 1 - j)`). -/
theorem B_split (n : ℕ) :
    (Finset.univ : Finset (Fin n × Fin n)).val.map
      (fun p => wt2 ((p.1 : ℤ) - p.2) (1 + (p.2 : ℤ) - p.1)) =
      tw2 (stair n) + tw1 (stair (n - 1)) := by
  rw [← Multiset.filter_add_not (fun p : Fin n × Fin n => p.1 ≤ p.2) Finset.univ.val,
    Multiset.map_add, tw1, tw2]
  congr 1
  · refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Finset.univ.nodup.filter _)
      (stair n).cells.nodup (fun p _ => ((p.1 : ℕ), n - 1 - (p.2 : ℕ))) ?_ ?_ ?_ ?_
    · rintro ⟨j, i⟩ h
      simp only [Multiset.mem_filter, Fin.le_iff_val_le_val, Finset.mem_val, Finset.mem_univ,
        true_and, mem_stair] at h ⊢
      omega
    · rintro ⟨j, i⟩ h1 ⟨j', i'⟩ h2 e
      simp only [Prod.mk.injEq, Fin.ext_iff] at e ⊢
      omega
    · rintro ⟨r, c⟩ h
      simp only [Finset.mem_val, mem_stair] at h
      refine ⟨(⟨r, by omega⟩, ⟨n - 1 - c, by omega⟩), ?_, ?_⟩
      · simp only [Multiset.mem_filter, Fin.le_iff_val_le_val, Finset.mem_val, Finset.mem_univ,
          true_and]
        omega
      · simp only [Prod.mk.injEq, true_and, and_true]; omega
    · rintro ⟨j, i⟩ h
      simp only [Multiset.mem_filter, Fin.le_iff_val_le_val, Finset.mem_val, Finset.mem_univ,
        true_and] at h
      have hc : ((j : ℕ), n - 1 - (i : ℕ)) ∈ (stair n).cells := by rw [mem_stair]; omega
      dsimp only
      rw [arm_stair hc, leg_stair hc]
      congr 1 <;> omega
  · refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Finset.univ.nodup.filter _)
      (stair (n - 1)).cells.nodup (fun p _ => ((p.2 : ℕ), n - 1 - (p.1 : ℕ))) ?_ ?_ ?_ ?_
    · rintro ⟨j, i⟩ h
      simp only [Multiset.mem_filter, Fin.le_iff_val_le_val, Finset.mem_val, Finset.mem_univ,
        true_and, mem_stair] at h ⊢
      omega
    · rintro ⟨j, i⟩ h1 ⟨j', i'⟩ h2 e
      simp only [Prod.mk.injEq, Fin.ext_iff] at e ⊢
      omega
    · rintro ⟨r, c⟩ h
      simp only [Finset.mem_val, mem_stair] at h
      refine ⟨(⟨n - 1 - c, by omega⟩, ⟨r, by omega⟩), ?_, ?_⟩
      · simp only [Multiset.mem_filter, Fin.le_iff_val_le_val, Finset.mem_val, Finset.mem_univ,
          true_and]
        omega
      · simp only [Prod.mk.injEq, true_and, and_true]; omega
    · rintro ⟨j, i⟩ h
      simp only [Multiset.mem_filter, Fin.le_iff_val_le_val, Finset.mem_val, Finset.mem_univ,
        true_and] at h
      have hc : ((i : ℕ), n - 1 - (j : ℕ)) ∈ (stair (n - 1)).cells := by rw [mem_stair]; omega
      dsimp only
      rw [arm_stair hc, leg_stair hc]
      congr 1 <;> omega

/-- The coordinates of `V'_n ⊕ ℂ` listed: `a_p`, `B_p`, the `A_ij` and the `B_ji`. -/
theorem univ_YCoord (n : ℕ) : (Finset.univ : Finset (YCoord n)).val =
    YCoord.ap ::ₘ (YCoord.c .Bp ::ₘ
      ((Finset.univ : Finset (Fin n × Fin n)).val.map (fun p => YCoord.c (.A p.1 p.2)) +
        (Finset.univ : Finset (Fin n × Fin n)).val.map (fun p => YCoord.c (.B p.1 p.2)))) := by
  refine (Multiset.Nodup.ext Finset.univ.nodup ?_).mpr ?_
  · refine Multiset.nodup_cons.mpr ⟨by simp, Multiset.nodup_cons.mpr ⟨by simp, ?_⟩⟩
    refine Multiset.nodup_add.mpr ⟨?_, ?_, ?_⟩
    · exact Finset.univ.nodup.map fun p q h => by
        simp only [YCoord.c.injEq, Coord.A.injEq] at h; exact Prod.ext h.1 h.2
    · exact Finset.univ.nodup.map fun p q h => by
        simp only [YCoord.c.injEq, Coord.B.injEq] at h; exact Prod.ext h.1 h.2
    · simp only [Multiset.disjoint_left, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
        true_and, not_exists]
      rintro _ ⟨p, rfl⟩ q h
      simp at h
  · rintro (_ | (⟨i, j⟩ | ⟨j, i⟩ | _)) <;> simp

/-- The weights of `Y_n × ℂ^{n-1}` at `T_n`: those of `a_p`, `B_p`, the `A_ij`, the `B_ji` and
the factor `ℂ^{n-1}`. -/
theorem univ_wW (n : ℕ) :
    (Finset.univ : Finset (YCoord n ⊕ Fin (n - 1))).val.map (wW n) =
      wt2 2 (2 - (n : ℤ)) ::ₘ (wt2 (-1) ((n : ℤ) - 1) ::ₘ
        ((Finset.univ : Finset (Fin n × Fin n)).val.map
            (fun p => wt2 ((p.1 : ℤ) - p.2 + 1) ((p.2 : ℤ) - p.1)) +
          (Finset.univ : Finset (Fin n × Fin n)).val.map
            (fun p => wt2 ((p.1 : ℤ) - p.2) (1 + (p.2 : ℤ) - p.1)))) +
      (Finset.univ : Finset (Fin (n - 1))).val.map (stairL n) := by
  rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add,
    Multiset.map_map, Multiset.map_map, univ_YCoord]
  simp only [Multiset.map_cons, Multiset.map_add, Multiset.map_map, Function.comp_def, wW_ap,
    wW_Bp, wW_A, wW_B]
  rfl

/-- For `n ≥ 2`, the weights of the factor `ℂ^{n-1}` are `ε₂` and `ε₁ - (i - 1) ε₂` for
`1 ≤ i ≤ n - 2`. -/
theorem stairL_univ (n : ℕ) (hn : 2 ≤ n) :
    (Finset.univ : Finset (Fin (n - 1))).val.map (stairL n) =
      wt2 0 1 ::ₘ (Finset.Icc 1 (n - 2)).val.map (fun i : ℕ => wt2 1 (-((i : ℤ) - 1))) := by
  have e : wt2 0 1 ::ₘ (Finset.Icc 1 (n - 2)).val.map (fun i : ℕ => wt2 1 (-((i : ℤ) - 1))) =
      (0 ::ₘ (Finset.Icc 1 (n - 2)).val).map
        (fun i : ℕ => if i = 0 then wt2 0 1 else wt2 1 (-((i : ℤ) - 1))) := by
    rw [Multiset.map_cons, if_pos rfl]
    congr 1
    refine Multiset.map_congr rfl fun i hi => ?_
    rw [Finset.mem_val, Finset.mem_Icc] at hi
    rw [if_neg (by omega)]
  rw [e]
  refine Multiset.map_eq_map_of_bij_of_nodup _ _ Finset.univ.nodup
    (Multiset.nodup_cons.mpr ⟨by simp, (Finset.Icc 1 (n - 2)).nodup⟩) (fun i _ => (i : ℕ))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    simp only [Multiset.mem_cons, Finset.mem_val, Finset.mem_Icc]
    omega
  · intro a _ b _ h
    exact Fin.ext h
  · intro b hb
    simp only [Multiset.mem_cons, Finset.mem_val, Finset.mem_Icc] at hb
    exact ⟨⟨b, by omega⟩, by simp, rfl⟩

/-- Reflection `i ↦ k + 1 - i` of the interval `[1, k]`. -/
theorem Icc_reflect (k : ℕ) (g : ℕ → TBasis →₀ ℤ) :
    (Finset.Icc 1 k).val.map (fun i => g (k + 1 - i)) = (Finset.Icc 1 k).val.map g := by
  refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Finset.Icc 1 k).nodup (Finset.Icc 1 k).nodup
    (fun i _ => k + 1 - i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    simp only [Finset.mem_val, Finset.mem_Icc] at hi ⊢
    omega
  · intro a ha b hb h
    simp only [Finset.mem_val, Finset.mem_Icc] at ha hb h
    omega
  · intro b hb
    simp only [Finset.mem_val, Finset.mem_Icc] at hb
    exact ⟨k + 1 - b, by simp only [Finset.mem_val, Finset.mem_Icc]; omega, by
      omega⟩

/-- The first tangent weights of the boxes `(0, 0)`, `(0, 1)`, `(i, 0)` of `(2, 1^k)`. -/
theorem tw1_hook21 (k : ℕ) : tw1 (hook21 k) = wt2 2 (-(k : ℤ)) ::ₘ (wt2 1 0 ::ₘ
    (Finset.Icc 1 k).val.map (fun i : ℕ => wt2 1 (-(((k + 1 - i : ℕ) : ℤ) - 1)))) := by
  rw [tw1, hook21_cells_val, Multiset.map_cons, Multiset.map_cons, Multiset.map_map]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (Multiset.map_congr rfl fun i hi => ?_))
  · simp only [YoungDiagram.arm, YoungDiagram.leg, rowLen_hook21, colLen_hook21]
    congr 1
  · simp only [YoungDiagram.arm, YoungDiagram.leg, rowLen_hook21, colLen_hook21]
    congr 1
  · rw [Finset.mem_val, Finset.mem_Icc] at hi
    simp only [Function.comp, YoungDiagram.arm, YoungDiagram.leg, rowLen_hook21, colLen_hook21]
    congr 1 <;> split_ifs <;> omega

/-- The second tangent weights of the boxes `(0, 0)`, `(0, 1)`, `(i, 0)` of `(2, 1^k)`. -/
theorem tw2_hook21 (k : ℕ) : tw2 (hook21 k) = wt2 (-1) ((k : ℤ) + 1) ::ₘ (wt2 0 1 ::ₘ
    (Finset.Icc 1 k).val.map (fun i : ℕ => wt2 0 ((k + 1 - i : ℕ) : ℤ))) := by
  rw [tw2, hook21_cells_val, Multiset.map_cons, Multiset.map_cons, Multiset.map_map]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (Multiset.map_congr rfl fun i hi => ?_))
  · simp only [YoungDiagram.arm, YoungDiagram.leg, rowLen_hook21, colLen_hook21]
    congr 1
  · simp only [YoungDiagram.arm, YoungDiagram.leg, rowLen_hook21, colLen_hook21]
    congr 1
  · rw [Finset.mem_val, Finset.mem_Icc] at hi
    simp only [Function.comp, YoungDiagram.arm, YoungDiagram.leg, rowLen_hook21, colLen_hook21]
    congr 1 <;> split_ifs <;> omega

/-- The tangent weights of `H_{k+2}` at `I_{(2, 1^k)}`: `2 ε₁ - k ε₂`, `-ε₁ + (k + 1) ε₂`, `ε₂`,
`ε₁ - (i - 1) ε₂`, `ε₁` and `i ε₂` for `1 ≤ i ≤ k`. -/
theorem tangentWts_hook21 (k : ℕ) :
    tangentWts (hook21 k) =
      wt2 2 (-(k : ℤ)) ::ₘ (wt2 (-1) ((k : ℤ) + 1) ::ₘ
        ((wt2 0 1 ::ₘ (Finset.Icc 1 k).val.map (fun i : ℕ => wt2 1 (-((i : ℤ) - 1)))) +
          (wt2 1 0 ::ₘ (Finset.Icc 1 k).val.map (fun i : ℕ => wt2 0 (i : ℤ))))) := by
  rw [tangentWts_eq, tw1_hook21, tw2_hook21,
    ← Icc_reflect k (fun i : ℕ => wt2 1 (-((i : ℤ) - 1))),
    ← Icc_reflect k (fun i : ℕ => wt2 0 (i : ℤ))]
  simp only [← Multiset.singleton_add]
  abel

end WeightsAux

open WeightsAux

/-- For `n ≥ 2`, every weight of `Y_n × ℂ^{n-1}` at `T_n` (`wW n`) is nonzero. -/
theorem wW_ne_zero (n : ℕ) (hn : 2 ≤ n) (v : YCoord n ⊕ Fin (n - 1)) : wW n v ≠ 0 := by
  rcases v with ((_ | (⟨i, j⟩ | ⟨j, i⟩ | _)) | i)
  · rw [wW_ap, Ne, wt2_eq_zero]; omega
  · rw [wW_A, Ne, wt2_eq_zero]; omega
  · rw [wW_B, Ne, wt2_eq_zero]; omega
  · rw [wW_Bp, Ne, wt2_eq_zero]; omega
  · rw [wW_inr, stairL]; split_ifs <;> rw [Ne, wt2_eq_zero] <;> omega

/-- Every weight of `Y_n × ℂ^{n-1}` at `T_n` (`wW n`) has total-degree coefficient `0`. -/
theorem wW_deg (n : ℕ) (v : YCoord n ⊕ Fin (n - 1)) : wW n v TBasis.deg = 0 := by
  rcases v with ((_ | (⟨i, j⟩ | ⟨j, i⟩ | _)) | i)
  · rw [wW_ap, wt2_deg]
  · rw [wW_A, wt2_deg]
  · rw [wW_B, wt2_deg]
  · rw [wW_Bp, wt2_deg]
  · rw [wW_inr, stairL]; split_ifs <;> rw [wt2_deg]

/-- For `n ≥ 3`, the multiset of tangent weights of `V_{T_n}`, `T_n = (δ_{n-1}, (2, 1^{n-2}); δ_n)`,
is the multiset of the weights `wW n` of `Y_n × ℂ^{n-1}` plus the weights `ε₁`, `k ε₂`,
`k = 1, …, n - 2`, of `stairEq n`. -/
theorem vtWts_stair (n : ℕ) (hn : 3 ≤ n) :
    vtWts (stair (n - 1)) (hook21 (n - 2)) (stair n) =
      (Finset.univ : Finset (YCoord n ⊕ Fin (n - 1))).val.map (wW n) + stairEq n := by
  rw [univ_wW, A_split, B_split, stairL_univ n (by omega), stairEq, vtWts, tangentWts_hook21,
    tangentWts_eq, tangentWts_eq]
  have e1 : -(((n - 2 : ℕ) : ℤ)) = 2 - (n : ℤ) := by omega
  have e2 : ((n - 2 : ℕ) : ℤ) + 1 = (n : ℤ) - 1 := by omega
  rw [e1, e2]
  simp only [← Multiset.singleton_add]
  abel

end StairTC

end

end UnionCorr
