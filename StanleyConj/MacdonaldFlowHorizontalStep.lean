import StanleyConj.MacdonaldFlowShiftPair

/-!
# The horizontal Pieri coefficient as a shift coefficient

Let σ ⊆ ρ differ by a horizontal step that adds one cell to each column c_i with i ∈ I. This
module proves that the coefficient of the shift by I in the difference operator D_{|I|},
evaluated at the nodes of ρ, is the horizontal Pieri coefficient φ_{ρ/σ} times D_c(ρ)/D_c(σ)
(`MacdonaldFlow.Strip.Step.shiftCoeff_eq`). Along a word of difference operators the boundary ratios
telescope, so the shift coefficients of a path give the product of the Pieri coefficients of a chain
of horizontal strips. This is the horizontal part of the strip-shift identity
`MacdonaldFlow.stripShiftIdentity`.

## Main results

* `MacdonaldFlow.Strip.Step.coefficient`: φ_{ρ/σ} is the product of the column factors of the
  columns c_i with i ∈ I.
* `MacdonaldFlow.Strip.Step.arm_product`: φ_{ρ/σ} · H_c(σ)/H_c(ρ) is the product of the arm ratios
  α_σ(c_i, c_j) over the pairs i < j with i ∉ I and j ∈ I.
* `MacdonaldFlow.Strip.Step.shiftCoeff_eq`: the shift coefficient at the nodes of ρ is
  φ_{ρ/σ} · D_c(ρ)/D_c(σ).

## Notation

Columns and rows are numbered from zero, and ρ′_j is the height of column j of ρ. For an
increasing list c = (c_0 < ⋯ < c_{n−1}) of columns, a horizontal step from σ to ρ with letters I
adds one cell to each column c_i with i ∈ I and changes no other column
(`MacdonaldFlow.Strip.Step`). The node of column j of ρ is t^{ρ′_j}/q^j
(`MacdonaldFlow.Strip.node`).

* b(a, l) := (1 − q^a t^{l+1})/(1 − q^{a+1} t^l) (`MacDual.bN`). For a cell x of ρ with arm a and
  leg l, the box factor is b_ρ(x) := b(a, l), and b_ρ(x) := 1 if x is not in ρ (`SymFun.macBox`).
* φ_{ρ/σ} is the product of b_ρ(x)/b_σ(x) over the cells x of ρ in the columns that meet ρ/σ
  (Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed. (1995), VI (6.24)(i),
  pp. 340–341; `SymFun.hPieriCoeff`).
* The column factor of column j is ∏_{r < ρ′_j} b_ρ(r, j)/b_σ(r, j)
  (`MacdonaldFlow.Strip.columnFactor`).
* H_c(ρ) is the product of b_ρ(x) over the cells x of ρ in the columns of c
  (`MacdonaldFlow.Strip.hooks`), and D_c is the boundary factor of
  `StanleyConj.MacdonaldFlowStripBoundary` (`MacdonaldFlow.Strip.boundary`).
* For columns i < j, the arm ratio is
  α_σ(i, j) := b(j − i − 1, σ′_i − σ′_j − 1)/b(j − i, σ′_i − σ′_j − 1)
  (`MacdonaldFlow.Strip.armRatio`).
* For an alphabet X, a shift vector a and a set I of letters, the shift coefficient
  (`MacdonaldFlow.shiftCoeff`) is the coefficient of the shift by I in D_{|I|} at the values
  u^{a_l} X_l, with u := t⁻¹.

## Sources

Macdonald, VI (6.24)(i), pp. 340–341, for φ_{ρ/σ}. The operators D_r are equation (1) of the
note `bdd_shifts.md`, §1, on the unpushed branch `codex/bdd-circular-lattice` (commit `e8b6749`),
and the comparison of pairs of columns is §2 of that note. The proof is outlined in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section "The strip shift and the
cone".
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun YoungDiagram MacDual

namespace MacdonaldFlow.Strip

variable {n : ℕ} {ν lam σ ρ : YoungDiagram}

variable {I : Finset (Fin n)} {c : Fin n ↪o ℕ}

/-- At a horizontal step every column grows by at most one, including the columns that are not in
the list c. -/
theorem Step.col_le (h : Step c σ ρ I) (j : ℕ) : ρ.colLen j ≤ σ.colLen j + 1 := by
  by_cases hg : σ.colLen j < ρ.colLen j
  · obtain ⟨i, rfl⟩ := h.covers _ hg
    rw [h.change]
    split <;> omega
  · omega

/-- At a horizontal step, column j grows if and only if j = c_i for some i ∈ I. -/
theorem Step.grows (h : Step c σ ρ I) (j : ℕ) :
    σ.colLen j < ρ.colLen j ↔ j ∈ I.image c := by
  constructor
  · intro hg
    obtain ⟨i, rfl⟩ := h.covers _ hg
    refine mem_image.mpr ⟨i, ?_, rfl⟩
    rw [h.change] at hg
    split at hg
    · assumption
    · omega
  · intro ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    rw [h.change, ite_eq_left hi]
    omega

/-- The column factor ∏_{r < ρ′_j} b_ρ(r, j)/b_σ(r, j) of column j for diagrams σ and ρ. -/
def columnFactor (σ ρ : YoungDiagram) (j : ℕ) : QQt :=
  ∏ r ∈ range (ρ.colLen j), macBox ρ (r,j) / macBox σ (r,j)

/-- At a horizontal step, φ_{ρ/σ} is the product of the column factors of the columns c_i with
i ∈ I. These are the columns that meet ρ/σ. -/
theorem Step.coefficient (h : Step c σ ρ I) :
    hPieriCoeff σ ρ = ∏ i ∈ I, columnFactor σ ρ (c i) := by
  rw [hPieriCoeff, prod_finset_product_right _ (I.image c) (fun j => range (ρ.colLen j)) ?_,
    prod_image (fun _ _ _ _ e => c.injective e)]
  · rfl
  rintro ⟨r,j⟩
  simp only [mem_filter, mem_cells, Prod.exists, mem_iff_lt_colLen, mem_range, ← h.grows]
  constructor
  · rintro ⟨hr, r', j', hr', hn, rfl⟩
    exact ⟨by omega, hr⟩
  · rintro ⟨hg, hr⟩
    exact ⟨hr, σ.colLen j, j, hg, lt_irrefl _, rfl⟩

/-- At a horizontal step, let i ∉ I, so column c_i does not grow. The inverse of its column factor
is the product of the arm ratios α_σ(c_i, c_j) over the j ∈ I with i < j. The proof applies
`MacDual.hstrip_unchanged_column` and reindexes the growing columns to the right by the letters of
I. -/
theorem Step.unchanged (h : Step c σ ρ I) {i : Fin n} (hi : i ∉ I) :
    (columnFactor σ ρ (c i))⁻¹ =
      ∏ j ∈ I with i < j, armRatio σ (c i) (c j) := by
  have he : ρ.colLen (c i) = σ.colLen (c i) := by simp [h.change, hi]
  have hh : (range (ρ.rowLen 0)).filter (fun j => c i < j ∧ ρ.colLen j = σ.colLen j + 1) =
      (I.filter (i < ·)).image c := by
    ext j
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨_, hj, e⟩
      obtain ⟨l, hl, rfl⟩ := mem_image.mp ((h.grows j).mp (by omega))
      exact ⟨l, ⟨hl, c.lt_iff_lt.mp hj⟩, rfl⟩
    · rintro ⟨l, ⟨hl, he⟩, rfl⟩
      have hg := (h.grows _).mpr (mem_image.mpr ⟨l, hl, rfl⟩)
      have hm : (0,c l) ∈ ρ := mem_iff_lt_colLen.mpr (by omega)
      exact ⟨mem_iff_lt_rowLen.mp hm, c.strictMono he, by rw [h.change, ite_eq_left hl]⟩
  rw [columnFactor, ← prod_inv_distrib, he]
  simp only [inv_div]
  rw [← hstrip_unchanged_column h.le (hstrip_of_colLen_le_succ h.col_le) he,
    hh, prod_image (fun _ _ _ _ e => c.injective e)]
  rfl

/-- At a horizontal step, φ_{ρ/σ} · H_c(σ)/H_c(ρ) is the product of the arm ratios α_σ(c_i, c_j)
over the pairs i < j with i ∉ I and j ∈ I. The column factors of the columns c_i with i ∈ I
cancel against φ_{ρ/σ} (`MacdonaldFlow.Strip.Step.coefficient`), and each column c_i with i ∉ I
contributes the arm ratios of `MacdonaldFlow.Strip.Step.unchanged`. -/
theorem Step.arm_product (h : Step c σ ρ I) :
    hPieriCoeff σ ρ * (hooks c σ / hooks c ρ) =
      ∏ i, ∏ j with i < j, if i ∉ I ∧ j ∈ I then armRatio σ (c i) (c j) else 1 := by
  have hn : (∏ i ∈ I, columnFactor σ ρ (c i)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun _ _ =>
      div_ne_zero (macBox_ne_zero _ _) (macBox_ne_zero _ _)
  have hr : hooks c ρ / hooks c σ = ∏ i, columnFactor σ ρ (c i) := by
    rw [hooks_ratio _ h.le, prod_selected c ρ (fun a => macBox ρ a / macBox σ a)]
    rfl
  rw [h.coefficient, ← inv_div, hr, ← prod_mul_prod_compl I, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ hn, one_mul, ← prod_inv_distrib]
  calc
    _ = ∏ i ∈ Iᶜ, ∏ j ∈ I with i < j, armRatio σ (c i) (c j) :=
        prod_congr rfl fun i hi => h.unchanged (mem_compl.mp hi)
    _ = _ := by
      rw [← show univ.filter (fun i => i ∉ I) = Iᶜ by ext; simp, prod_filter]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ I
      · simp [hi]
      · simp only [hi, not_false_eq_true, ite_true, true_and, ← prod_filter, filter_filter]
        congr 1
        ext j
        simp [and_comm]

/-- Let σ to ρ be a horizontal step with letters I, and suppose
u^{a_i} X_i = t^{ρ′(c_i)}/q^{c_i} for every i, so that the shifted values are the nodes of ρ.
Then the shift coefficient at a for I is φ_{ρ/σ} · D_c(ρ)/D_c(σ). The proof factors the shift
coefficient into pair factors (`MacdonaldFlow.Strip.shiftCoeff_pairs`), evaluates each pair by
`MacdonaldFlow.Strip.Step.shiftPair_eq` and collects the arm ratios with
`MacdonaldFlow.Strip.Step.arm_product`. Along a path the factor D_c(ρ)/D_c(σ) cancels against the
factors of the adjacent steps. -/
theorem Step.shiftCoeff_eq (h : Step c σ ρ I) {X : Fin n → QQt} {a : Fin n → ℕ}
    (hx : ∀ i, u ^ a i * X i = node ρ (c i)) :
    shiftCoeff X a I = hPieriCoeff σ ρ * (boundary c ρ / boundary c σ) := by
  have hh : shiftCoeff X a I = pairs c ρ / pairs c σ *
      (hPieriCoeff σ ρ * (hooks c σ / hooks c ρ)) := by
    rw [shiftCoeff_pairs, funext hx, h.arm_product, pairs, pairs, ← prod_div_distrib,
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_div_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun j hj => h.shiftPair_eq (mem_filter.mp hj).2
  rw [hh, boundary, boundary]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring
end MacdonaldFlow.Strip
