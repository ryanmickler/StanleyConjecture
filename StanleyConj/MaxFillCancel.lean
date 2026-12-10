import StanleyConj.MaximalFilling

/-!
# The cancellation of hooks in the maximal filling case

This file proves the identity of Steps 3 and 4 of the proof of Proposition 8.6 in
`lean/stanley/maximal_filling_proof.md`, for abstract hooks `hU a l` and `hL a l`, indexed by an arm
`a` and a leg `l`, with values in a commutative group `G`. No symmetric functions occur. The
identity is the combinatorial part of `macdonald_maximal_filling_diagram_formula`
(`MaximalFilling.lean`).

**Sources.** `lean/stanley/maximal_filling_proof.md` (version of 5 December 2026), ours and
unpublished, which follows R. P. Stanley, *Some combinatorial properties of Jack symmetric
functions*, Adv. Math. 77 (1989), proof of Proposition 8.6. I. G. Macdonald, *Symmetric functions
and Hall polynomials*, 2nd ed. (1995), VI (6.20), p. 340, and (6.24)(i), p. 340.

Rows and columns are numbered from `0`. For partitions `μ ⊆ λ`, `c_j = colDiff λ μ j` is the
length of column `j` of `λ/μ`, and `r_i = rowMax λ μ i` is the largest entry of row `i` of the
maximal filling of `λ/μ`. In this file `μ'_j` and `λ'_j` are the lengths of column `j` of `μ` and
of `λ`, with columns numbered from `0` (`μ'_{j+1}` in the numbering from `1` of
`MaximalFilling.lean`).

* `bRatio hU hL σ s` is `b_σ(s) = hL/hU` at a cell `s ∈ σ`, and `1` at a cell `s ∉ σ`
  (Macdonald VI (6.20)).
* `phi hU hL κ κ'` is the product of `b_κ(s)/b_{κ'}(s)` over the cells `s` of `κ` in the columns
  in which `κ'` is shorter than `κ`. For a horizontal strip `κ/κ'` this is `φ_{κ/κ'}` of
  Macdonald VI (6.24)(i).
* `stage λ μ k` is the shape `λ^k` of Step 1: the cells `(i, j)` of `λ` with `i < μ'_j + k`, that
  is, `μ` together with the cells of the maximal filling of `λ/μ` with entry at most `k`.

Main results, for `μ ⊆ λ` and the Stanley diagram `D = maxFillDiagram μ ν λ` with value `[D]`:
* `maxFill_cancellation`:
  `[D] = Π_{c ∈ μ} hL · Π_{c ∈ ν} hU · Π_{c ∈ λ} hU · Π_{k < ℓ(λ)} φ_{λ^{k+1}/λ^k}`.
* `weight_maxFillDiagram`: `wt(D) = 0`.

Neither uses `IsMaximalFilling` or `c^λ_{μν} = 1`.

The proof follows Steps 3 and 4. The product over `k` telescopes in each column to
`b_{λ^{c_j}}(s) / b_μ(s)` (`prod_phi_stage`). At a cell `s = (i, j)` of `λ` with `0 < c_j`,
`b_{λ^{c_j}}(s) = b_λ(s)` if `r_i ≤ c_j` (case (G), `bRatio_stage_of_rowMax_le`), and
`b_{λ^{c_j}}(s) = b_μ(i - c_j, j)` if `c_j < r_i` (case (B), `bRatio_stage_of_lt_rowMax`).
The map `(i, j) ↦ (i + c_j, j)` is a bijection from the cells of `μ` onto the cells `(i, j)` of
`λ` with `c_j ≤ i` (`prod_cells_shift`).
-/

open YoungDiagram StanleyDiagram

namespace MaxFill

variable {G : Type*} [CommGroup G]

/-- The hook of state `U` or `L` at a cell `c` of `σ`: `hU (a_σ(c)) (l_σ(c))` for `U`, and
`hL (a_σ(c)) (l_σ(c))` for `L`. -/
def hookOf (hU hL : ℕ → ℕ → G) : HookState → YoungDiagram → ℕ × ℕ → G
  | .U, σ, c => hU (σ.arm c) (σ.leg c)
  | .L, σ, c => hL (σ.arm c) (σ.leg c)

/-- `b_σ(s) = hL (a_σ(s)) (l_σ(s)) / hU (a_σ(s)) (l_σ(s))` for a cell `s ∈ σ`, and `b_σ(s) = 1`
for `s ∉ σ` (Macdonald VI (6.20)). -/
def bRatio (hU hL : ℕ → ℕ → G) (σ : YoungDiagram) (s : ℕ × ℕ) : G :=
  if s ∈ σ then hL (σ.arm s) (σ.leg s) / hU (σ.arm s) (σ.leg s) else 1

/-- `φ_{κ/κ'}`: the product of `b_κ(s) / b_{κ'}(s)` over the cells `s` of `κ` in the columns in
which `κ'` is shorter than `κ` (Macdonald VI (6.24)(i)). -/
def phi (hU hL : ℕ → ℕ → G) (κ κ' : YoungDiagram) : G :=
  ∏ s ∈ κ.cells.filter (fun s => κ'.colLen s.2 < κ.colLen s.2),
    bRatio hU hL κ s / bRatio hU hL κ' s

/-- The shape `λ^k` of maximal_filling_proof.md, Step 1: the cells `(i, j)` of `λ` with
`i < μ'_j + k`. These are the cells of `μ` together with the cells of the maximal filling of
`λ/μ` with entry at most `k`. -/
def stage (lam μ : YoungDiagram) (k : ℕ) : YoungDiagram where
  cells := lam.cells.filter fun s => s.1 < μ.colLen s.2 + k
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe] at ha ⊢
    exact ⟨lam.isLowerSet hba ha.1,
      lt_of_le_of_lt hba.1 (lt_of_lt_of_le ha.2 (Nat.add_le_add_right (μ.colLen_anti _ _ hba.2) k))⟩

section Diagrams

/-- If `μ ⊆ λ`, every cell of `μ` is a cell of `λ`. -/
theorem mem_of_le {μ lam : YoungDiagram} (h : μ ≤ lam) {s : ℕ × ℕ} (hs : s ∈ μ) : s ∈ lam :=
  cells_subset_iff.2 h hs

/-- If `μ ⊆ λ`, each column of `μ` is at most as long as the same column of `λ`. -/
theorem colLen_le_of_le {μ lam : YoungDiagram} (h : μ ≤ lam) (j : ℕ) :
    μ.colLen j ≤ lam.colLen j := by
  by_contra hlt
  push_neg at hlt
  exact lt_irrefl _ (mem_iff_lt_colLen.1 (mem_of_le h (mem_iff_lt_colLen.2 hlt)))

theorem colLen_le_length (lam : YoungDiagram) (j : ℕ) : lam.colLen j ≤ lam.length :=
  lam.colLen_anti 0 j (Nat.zero_le j)

theorem rowLen_eq_of_forall {σ : YoungDiagram} {i n : ℕ} (h : ∀ j, (i, j) ∈ σ ↔ j < n) :
    σ.rowLen i = n := by
  have h1 := h (σ.rowLen i)
  have h2 := h n
  rw [mem_iff_lt_rowLen] at h1 h2
  simp only [lt_self_iff_false, false_iff, iff_false, not_lt] at h1 h2
  omega

theorem colLen_eq_of_forall {σ : YoungDiagram} {j n : ℕ} (h : ∀ i, (i, j) ∈ σ ↔ i < n) :
    σ.colLen j = n := by
  have h1 := h (σ.colLen j)
  have h2 := h n
  rw [mem_iff_lt_colLen] at h1 h2
  simp only [lt_self_iff_false, false_iff, iff_false, not_lt] at h1 h2
  omega

@[simp] theorem mem_stage {lam μ : YoungDiagram} {k : ℕ} {s : ℕ × ℕ} :
    s ∈ stage lam μ k ↔ s ∈ lam ∧ s.1 < μ.colLen s.2 + k :=
  Finset.mem_filter

/-- Column `j` of `λ^k` has length `min(λ'_j, μ'_j + k)`. -/
theorem stage_colLen (lam μ : YoungDiagram) (k j : ℕ) :
    (stage lam μ k).colLen j = min (lam.colLen j) (μ.colLen j + k) :=
  colLen_eq_of_forall fun i => by rw [mem_stage, mem_iff_lt_colLen, lt_min_iff]

/-- Column `j` meets `λ^{k+1}/λ^k` exactly when `k < c_j`. -/
theorem stage_colLen_lt_iff (lam μ : YoungDiagram) (k j : ℕ) :
    (stage lam μ k).colLen j < (stage lam μ (k + 1)).colLen j ↔ k < colDiff lam μ j := by
  rw [stage_colLen, stage_colLen, colDiff]
  omega

theorem mem_stage_succ {lam μ : YoungDiagram} {k : ℕ} {s : ℕ × ℕ} (hs : s ∈ stage lam μ k) :
    s ∈ stage lam μ (k + 1) := by
  rw [mem_stage] at hs ⊢
  exact ⟨hs.1, by omega⟩

/-- `λ^0` has the cells of `μ` when `μ ⊆ λ`. -/
theorem stage_zero_cells {lam μ : YoungDiagram} (hsub : μ ≤ lam) :
    (stage lam μ 0).cells = μ.cells := by
  ext ⟨i, j⟩
  rw [mem_cells, mem_cells, mem_stage, add_zero]
  exact ⟨fun h => mem_iff_lt_colLen.2 h.2, fun h => ⟨mem_of_le hsub h, mem_iff_lt_colLen.1 h⟩⟩

/-- `λ^0 = μ` when `μ ⊆ λ`. -/
theorem stage_zero {lam μ : YoungDiagram} (hsub : μ ≤ lam) : stage lam μ 0 = μ :=
  YoungDiagram.ext (stage_zero_cells hsub)

/-- `λ^k` has the cells of `λ` when `ℓ(λ) ≤ k`. -/
theorem stage_cells_of_length_le {lam μ : YoungDiagram} {k : ℕ} (hk : lam.length ≤ k) :
    (stage lam μ k).cells = lam.cells := by
  ext ⟨i, j⟩
  rw [mem_cells, mem_cells, mem_stage]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  have h1 := mem_iff_lt_colLen.1 h
  have h2 := colLen_le_length lam j
  dsimp only
  omega

/-- `λ^k = λ` when `ℓ(λ) ≤ k`. -/
theorem stage_of_length_le {lam μ : YoungDiagram} {k : ℕ} (hk : lam.length ≤ k) :
    stage lam μ k = lam :=
  YoungDiagram.ext (stage_cells_of_length_le hk)

theorem rowMax_le (lam μ : YoungDiagram) (i : ℕ) : rowMax lam μ i ≤ i + 1 := by
  unfold rowMax
  split_ifs <;> omega

theorem maxFillState_eq_U_iff {lam μ : YoungDiagram} {t : ℕ × ℕ} :
    maxFillState lam μ t = .U ↔
      0 < colDiff lam μ t.2 ∧ rowMax lam μ t.1 ≤ colDiff lam μ t.2 := by
  unfold maxFillState
  split_ifs with h
  · exact iff_of_true rfl h
  · constructor
    · intro h'
      exact absurd h' (by simp)
    · intro h'
      exact absurd h' h

/-- A cell `(i, j)` of `λ` in state `L` has `c_j ≤ i`: either `c_j = 0`, or `c_j < r_i ≤ i + 1`. -/
theorem colDiff_le_of_maxFillState_ne_U {lam μ : YoungDiagram} {t : ℕ × ℕ}
    (h : maxFillState lam μ t ≠ .U) : colDiff lam μ t.2 ≤ t.1 := by
  rw [Ne, maxFillState_eq_U_iff] at h
  have := rowMax_le lam μ t.1
  omega

end Diagrams

section Ratios

variable (hU hL : ℕ → ℕ → G)

theorem bRatio_of_mem {σ : YoungDiagram} {s : ℕ × ℕ} (hs : s ∈ σ) :
    bRatio hU hL σ s = hL (σ.arm s) (σ.leg s) / hU (σ.arm s) (σ.leg s) :=
  if_pos hs

theorem bRatio_of_not_mem {σ : YoungDiagram} {s : ℕ × ℕ} (hs : s ∉ σ) :
    bRatio hU hL σ s = 1 :=
  if_neg hs

theorem bRatio_congr {σ τ : YoungDiagram} {s s' : ℕ × ℕ} (hs : s ∈ σ) (hs' : s' ∈ τ)
    (ha : σ.arm s = τ.arm s') (hl : σ.leg s = τ.leg s') :
    bRatio hU hL σ s = bRatio hU hL τ s' := by
  rw [bRatio_of_mem hU hL hs, bRatio_of_mem hU hL hs', ha, hl]

/-- maximal_filling_proof.md, Step 4, case (G): if `r_i ≤ c_j`, then
`b_{λ^{c_j}}(s) = b_λ(s)` at the cell `s = (i, j)` of `λ`. -/
theorem bRatio_stage_of_rowMax_le {lam μ : YoungDiagram} {i j : ℕ} (hs : (i, j) ∈ lam)
    (hr : rowMax lam μ i ≤ colDiff lam μ j) :
    bRatio hU hL (stage lam μ (colDiff lam μ j)) (i, j) = bRatio hU hL lam (i, j) := by
  have hi : i < lam.colLen j := mem_iff_lt_colLen.1 hs
  have hc : colDiff lam μ j = lam.colLen j - μ.colLen j := rfl
  have hmem : (i, j) ∈ stage lam μ (colDiff lam μ j) := by
    rw [mem_stage]
    exact ⟨hs, by dsimp only; omega⟩
  have hcol : (stage lam μ (colDiff lam μ j)).colLen j = lam.colLen j := by
    rw [stage_colLen]
    omega
  have hrow : (stage lam μ (colDiff lam μ j)).rowLen i = lam.rowLen i := by
    refine rowLen_eq_of_forall fun j' => ?_
    rw [mem_stage, ← mem_iff_lt_rowLen]
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    dsimp only
    have hj' : j' < lam.rowLen i := mem_iff_lt_rowLen.1 h
    unfold rowMax at hr
    split_ifs at hr with hlt
    · have := μ.colLen_anti j' (lam.rowLen i - 1) (by omega)
      omega
    · have := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 (show j' < μ.rowLen i by omega))
      omega
  refine bRatio_congr hU hL hmem hs ?_ ?_
  · show (stage lam μ _).rowLen i - j - 1 = lam.rowLen i - j - 1
    rw [hrow]
  · show (stage lam μ _).colLen j - i - 1 = lam.colLen j - i - 1
    rw [hcol]

/-- maximal_filling_proof.md, Step 4, case (B): if `c_j < r_i`, then
`b_{λ^{c_j}}(s) = b_μ(s₀)` at the cell `s = (i, j)` of `λ`, where `s₀ = (i - c_j, j)`. -/
theorem bRatio_stage_of_lt_rowMax {lam μ : YoungDiagram} (hsub : μ ≤ lam) {i j : ℕ}
    (hs : (i, j) ∈ lam) (hr : colDiff lam μ j < rowMax lam μ i) :
    bRatio hU hL (stage lam μ (colDiff lam μ j)) (i, j) =
      bRatio hU hL μ (i - colDiff lam μ j, j) := by
  have hi : i < lam.colLen j := mem_iff_lt_colLen.1 hs
  have hmΛ : μ.colLen j ≤ lam.colLen j := colLen_le_of_le hsub j
  have hci : colDiff lam μ j ≤ i := by
    have := rowMax_le lam μ i
    omega
  have hc : colDiff lam μ j = lam.colLen j - μ.colLen j := rfl
  unfold rowMax at hr
  split_ifs at hr with hlt
  swap
  · omega
  have hℓ : μ.colLen (lam.rowLen i - 1) ≤ i - colDiff lam μ j := by omega
  have hrowμ : μ.rowLen (i - colDiff lam μ j) ≤ lam.rowLen i - 1 := by
    by_contra h
    push_neg at h
    have := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 h)
    omega
  have hmem : (i, j) ∈ stage lam μ (colDiff lam μ j) := by
    rw [mem_stage]
    exact ⟨hs, by dsimp only; omega⟩
  have hmem' : (i - colDiff lam μ j, j) ∈ μ := mem_iff_lt_colLen.2 (by omega)
  have hcol : (stage lam μ (colDiff lam μ j)).colLen j = lam.colLen j := by
    rw [stage_colLen]
    omega
  have hrow : (stage lam μ (colDiff lam μ j)).rowLen i = μ.rowLen (i - colDiff lam μ j) := by
    refine rowLen_eq_of_forall fun j' => ?_
    rw [mem_stage]
    dsimp only
    constructor
    · rintro ⟨-, h⟩
      rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen]
      omega
    · intro h
      have h' := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 h)
      exact ⟨mem_iff_lt_rowLen.2 (by omega), by omega⟩
  refine bRatio_congr hU hL hmem hmem' ?_ ?_
  · show (stage lam μ _).rowLen i - j - 1 = μ.rowLen (i - colDiff lam μ j) - j - 1
    rw [hrow]
  · show (stage lam μ _).colLen j - i - 1 = μ.colLen j - (i - colDiff lam μ j) - 1
    rw [hcol]
    omega

/-- The factor `φ_{λ^{k+1}/λ^k}` as a product over all cells of `λ`: column `j` meets
`λ^{k+1}/λ^k` exactly when `k < c_j`, and `b = 1` at a cell outside both shapes. -/
theorem phi_stage (lam μ : YoungDiagram) (k : ℕ) :
    phi hU hL (stage lam μ (k + 1)) (stage lam μ k) =
      ∏ s ∈ lam.cells, if k < colDiff lam μ s.2 then
        bRatio hU hL (stage lam μ (k + 1)) s / bRatio hU hL (stage lam μ k) s else 1 := by
  unfold phi
  rw [← Finset.prod_filter]
  apply Finset.prod_subset
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨(mem_stage.1 hs.1).1, (stage_colLen_lt_iff lam μ k s.2).1 hs.2⟩
  · intro s hs hns
    rw [Finset.mem_filter] at hs hns
    have h1 : s ∉ stage lam μ (k + 1) :=
      fun h => hns ⟨h, (stage_colLen_lt_iff lam μ k s.2).2 hs.2⟩
    have h0 : s ∉ stage lam μ k := fun h => h1 (mem_stage_succ h)
    rw [bRatio_of_not_mem hU hL h1, bRatio_of_not_mem hU hL h0, div_one]

/-- maximal_filling_proof.md, Step 3, equation (2): the product of the `φ_{λ^{k+1}/λ^k}`
telescopes in each column, to `Π_{s ∈ λ} b_{λ^{c_j}}(s) / Π_{s ∈ μ} b_μ(s)`. -/
theorem prod_phi_stage {lam μ : YoungDiagram} (hsub : μ ≤ lam) :
    ∏ k ∈ Finset.range lam.length, phi hU hL (stage lam μ (k + 1)) (stage lam μ k) =
      (∏ s ∈ lam.cells, bRatio hU hL (stage lam μ (colDiff lam μ s.2)) s) /
        ∏ s ∈ μ.cells, bRatio hU hL μ s := by
  have hμ : ∏ s ∈ μ.cells, bRatio hU hL μ s = ∏ s ∈ lam.cells, bRatio hU hL μ s :=
    Finset.prod_subset (cells_subset_iff.2 hsub) fun s _ hs => bRatio_of_not_mem hU hL hs
  simp only [phi_stage]
  rw [Finset.prod_comm, hμ, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  have hc : colDiff lam μ s.2 ≤ lam.length := by
    have := colLen_le_length lam s.2
    unfold colDiff
    omega
  have hr : (Finset.range lam.length).filter (fun k => k < colDiff lam μ s.2) =
      Finset.range (colDiff lam μ s.2) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.prod_filter, hr,
    Finset.prod_range_div (fun k => bRatio hU hL (stage lam μ k) s), stage_zero hsub]

end Ratios

/-- maximal_filling_proof.md, Step 4: for `μ ⊆ λ` and every function `F` on cells,
`Π_{s ∈ μ} F(s) = Π F(i - c_j, j)`, the second product over the cells `(i, j)` of `λ` with
`c_j ≤ i`. The map `s ↦ s_* = (i + c_j, j)` is a bijection from the cells `s = (i, j)` of `μ` onto
these cells of `λ`. -/
@[to_additive /-- maximal_filling_proof.md, Step 4: the map `s ↦ s_* = (i + c_j, j)` is a bijection
from the cells `s = (i, j)` of `μ` onto the cells `(i, j)` of `λ` with `c_j ≤ i`. -/]
theorem prod_cells_shift {M : Type*} [CommMonoid M] {lam μ : YoungDiagram} (hsub : μ ≤ lam)
    (F : ℕ × ℕ → M) :
    ∏ s ∈ μ.cells, F s = ∏ t ∈ lam.cells,
      if colDiff lam μ t.2 ≤ t.1 then F (t.1 - colDiff lam μ t.2, t.2) else 1 := by
  rw [← Finset.prod_filter]
  refine Finset.prod_nbij' (fun s => (s.1 + colDiff lam μ s.2, s.2))
    (fun t => (t.1 - colDiff lam μ t.2, t.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hs
    have h1 : i < μ.colLen j := mem_iff_lt_colLen.1 hs
    have h2 := colLen_le_of_le hsub j
    have hc : colDiff lam μ j = lam.colLen j - μ.colLen j := rfl
    rw [Finset.mem_filter]
    exact ⟨mem_iff_lt_colLen.2 (by dsimp only; omega), by dsimp only; omega⟩
  · rintro ⟨i, j⟩ ht
    rw [Finset.mem_filter] at ht
    obtain ⟨ht, hci⟩ := ht
    have h1 : i < lam.colLen j := mem_iff_lt_colLen.1 ht
    have h2 := colLen_le_of_le hsub j
    have hc : colDiff lam μ j = lam.colLen j - μ.colLen j := rfl
    dsimp only at hci ⊢
    exact mem_iff_lt_colLen.2 (by omega)
  · rintro ⟨i, j⟩ _
    simp
  · rintro ⟨i, j⟩ ht
    rw [Finset.mem_filter] at ht
    dsimp only at ht ⊢
    rw [Nat.sub_add_cancel ht.2]
  · rintro ⟨i, j⟩ _
    simp

section Cancellation

variable (hU hL : ℕ → ℕ → G)

/-- maximal_filling_proof.md, Step 4: the product of `b_{λ^{c_j}}(s)` over the cells `s` of `λ`
is the product of `b_λ(s)` over the cells of `λ` in state `U`, times the product of `b_μ(s)` over
the cells `s` of `μ` with `s_*` in state `L`. -/
theorem prod_bRatio_stage {lam μ : YoungDiagram} (hsub : μ ≤ lam) :
    ∏ t ∈ lam.cells, bRatio hU hL (stage lam μ (colDiff lam μ t.2)) t =
      (∏ t ∈ lam.cells, if maxFillState lam μ t = .U then bRatio hU hL lam t else 1) *
        ∏ s ∈ μ.cells, if maxFillState lam μ (s.1 + colDiff lam μ s.2, s.2) = .U then 1
          else bRatio hU hL μ s := by
  rw [prod_cells_shift hsub, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t ht => ?_
  obtain ⟨i, j⟩ := t
  dsimp only
  by_cases hU' : maxFillState lam μ (i, j) = .U
  · have hG : rowMax lam μ i ≤ colDiff lam μ j := (maxFillState_eq_U_iff.1 hU').2
    rw [if_pos hU', bRatio_stage_of_rowMax_le hU hL ht hG]
    split_ifs with h1 h2
    · rw [mul_one]
    · rw [Nat.sub_add_cancel h1] at h2
      exact absurd hU' h2
    · rw [mul_one]
  · have hci : colDiff lam μ j ≤ i := colDiff_le_of_maxFillState_ne_U hU'
    rw [if_neg hU', one_mul, if_pos hci, Nat.sub_add_cancel hci, if_neg hU']
    by_cases hc0 : colDiff lam μ j = 0
    · rw [hc0, stage_zero hsub, Nat.sub_zero]
    · have hr : colDiff lam μ j < rowMax lam μ i := by
        rw [maxFillState_eq_U_iff] at hU'
        dsimp only at hU'
        omega
      exact bRatio_stage_of_lt_rowMax hU hL hsub ht hr

/-- `Π_{s ∈ σ} hookOf (st s) σ s · Π_{s ∈ σ} b_σ(s) = Π_{s ∈ σ} hL · Π_{s ∈ σ, st s = L} b_σ(s)`,
since `hU · b_σ(s) = hL` at a cell `s ∈ σ`. -/
theorem prod_hookOf_mul_prod_bRatio (σ : YoungDiagram) (st : ℕ × ℕ → HookState) :
    (∏ s ∈ σ.cells, hookOf hU hL (st s) σ s) * ∏ s ∈ σ.cells, bRatio hU hL σ s =
      (∏ s ∈ σ.cells, hL (σ.arm s) (σ.leg s)) *
        ∏ s ∈ σ.cells, if st s = .U then 1 else bRatio hU hL σ s := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s hs => ?_
  rw [bRatio_of_mem hU hL hs]
  cases st s
  · rw [if_pos rfl, mul_one]
    exact mul_div_cancel _ _
  · rw [if_neg (fun h => HookState.noConfusion h)]
    rfl

/-- `Π_{s ∈ σ} hookOf (st s)‾ σ s = Π_{s ∈ σ} hU · Π_{s ∈ σ, st s = U} b_σ(s)`, where `‾` is the
opposite state, since `hU · b_σ(s) = hL` at a cell `s ∈ σ`. -/
theorem prod_hookOf_flip (σ : YoungDiagram) (st : ℕ × ℕ → HookState) :
    ∏ s ∈ σ.cells, hookOf hU hL (st s).flip σ s =
      (∏ s ∈ σ.cells, hU (σ.arm s) (σ.leg s)) *
        ∏ s ∈ σ.cells, if st s = .U then bRatio hU hL σ s else 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s hs => ?_
  rw [bRatio_of_mem hU hL hs]
  cases st s
  · rw [if_pos rfl]
    exact (mul_div_cancel _ _).symm
  · rw [if_neg (fun h => HookState.noConfusion h), mul_one]
    rfl

/-- **maximal_filling_proof.md, Steps 3–4.** For `μ ⊆ λ` and the Stanley diagram
`D = maxFillDiagram μ ν λ`,
`[D] = Π_{c ∈ μ} hL · Π_{c ∈ ν} hU · Π_{c ∈ λ} hU · Π_{k < ℓ(λ)} φ_{λ^{k+1}/λ^k}`,
where `λ^k = stage λ μ k` and `φ` is `phi` (Macdonald VI (6.20), (6.24)(i)). -/
theorem maxFill_cancellation (hU hL : ℕ → ℕ → G) {μ ν lam : YoungDiagram} (hsub : μ ≤ lam) :
    StanleyDiagram.value (hookOf hU hL) (maxFillDiagram μ ν lam) =
      (∏ c ∈ μ.cells, hL (μ.arm c) (μ.leg c)) * (∏ c ∈ ν.cells, hU (ν.arm c) (ν.leg c)) *
        (∏ c ∈ lam.cells, hU (lam.arm c) (lam.leg c)) *
        ∏ k ∈ Finset.range lam.length, phi hU hL (stage lam μ (k + 1)) (stage lam μ k) := by
  have hval : StanleyDiagram.value (hookOf hU hL) (maxFillDiagram μ ν lam) =
      (∏ s ∈ μ.cells, hookOf hU hL (maxFillState lam μ (s.1 + colDiff lam μ s.2, s.2)) μ s) *
        (∏ s ∈ ν.cells, hU (ν.arm s) (ν.leg s)) *
        ∏ t ∈ lam.cells, hookOf hU hL (maxFillState lam μ t).flip lam t := by
    unfold StanleyDiagram.value maxFillDiagram
    rw [← Finset.prod_coe_sort μ.cells, ← Finset.prod_coe_sort ν.cells,
      ← Finset.prod_coe_sort lam.cells]
    rfl
  have h1 := prod_hookOf_mul_prod_bRatio hU hL μ
    fun s => maxFillState lam μ (s.1 + colDiff lam μ s.2, s.2)
  have h2 := prod_hookOf_flip hU hL lam (maxFillState lam μ)
  rw [hval, eq_div_of_mul_eq' h1, h2, prod_phi_stage hU hL hsub, prod_bRatio_stage hU hL hsub]
  simp only [div_eq_mul_inv]
  ac_rfl

end Cancellation

theorem numL_coe {X : Finset (ℕ × ℕ)} (f : ℕ × ℕ → HookState) :
    numL (fun c : X => f c) = (X.filter fun s => f s = .L).card := by
  unfold numL
  rw [Finset.card_filter, Finset.card_filter]
  exact Finset.sum_coe_sort X fun s => if f s = .L then 1 else 0

/-- **maximal_filling_proof.md, Step 4, Weight.** For `μ ⊆ λ`, the Stanley diagram
`maxFillDiagram μ ν λ` has weight `0`: `s ↦ s_*` is a bijection from the cells of `μ` in state `L`
onto the cells of `λ` in state `L`, and no cell of `ν` is in state `L`. -/
theorem weight_maxFillDiagram {μ ν lam : YoungDiagram} (hsub : μ ≤ lam) :
    StanleyDiagram.weight (maxFillDiagram μ ν lam) = 0 := by
  have hν : numL (maxFillDiagram μ ν lam).2.1 = 0 := by
    simp [numL, maxFillDiagram]
  have hcard : numL (maxFillDiagram μ ν lam).1 = numL (maxFillDiagram μ ν lam).2.2 := by
    refine (numL_coe (X := μ.cells)
      (fun s => maxFillState lam μ (s.1 + colDiff lam μ s.2, s.2))).trans ?_
    refine Eq.trans ?_ (numL_coe (X := lam.cells) (maxFillState lam μ)).symm
    apply Finset.card_nbij' (fun s => (s.1 + colDiff lam μ s.2, s.2))
      (fun t => (t.1 - colDiff lam μ t.2, t.2))
    · rintro ⟨i, j⟩ hs
      rw [Finset.mem_coe, Finset.mem_filter] at hs ⊢
      have h1 : i < μ.colLen j := mem_iff_lt_colLen.1 hs.1
      have h2 := colLen_le_of_le hsub j
      have hc : colDiff lam μ j = lam.colLen j - μ.colLen j := rfl
      exact ⟨mem_iff_lt_colLen.2 (by dsimp only; omega), hs.2⟩
    · rintro ⟨i, j⟩ ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht ⊢
      have hci : colDiff lam μ j ≤ i := colDiff_le_of_maxFillState_ne_U (by rw [ht.2]; simp)
      have h1 : i < lam.colLen j := mem_iff_lt_colLen.1 ht.1
      have h2 := colLen_le_of_le hsub j
      have hc : colDiff lam μ j = lam.colLen j - μ.colLen j := rfl
      dsimp only
      rw [Nat.sub_add_cancel hci]
      exact ⟨mem_iff_lt_colLen.2 (by omega), ht.2⟩
    · rintro ⟨i, j⟩ _
      simp
    · rintro ⟨i, j⟩ ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      have hci : colDiff lam μ j ≤ i := colDiff_le_of_maxFillState_ne_U (by rw [ht.2]; simp)
      dsimp only
      rw [Nat.sub_add_cancel hci]
  unfold StanleyDiagram.weight
  rw [hν, hcard]
  simp

end MaxFill
