import StanleyConj.MacdonaldFlowShiftPair

/-!
# Horizontal Pieri and the elementary shift

For a horizontal strip we compare Macdonald, *Symmetric Functions
and Hall Polynomials*, 2nd ed. (1995), VI (6.24)(i), pp. 340–341,
with the elementary shift of `e8b6749:notes/bdd_shifts.md`, §1, (1).
The comparison is local at each step and uses one fixed alphabet.
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun YoungDiagram MacDual

namespace MacdonaldFlow.Strip

variable {n : ℕ} {ν lam σ ρ : YoungDiagram}

variable {I : Finset (Fin n)} {c : Fin n ↪o ℕ}

/-- A step grows every column by at most one, including the columns
outside the fixed alphabet. -/
theorem Step.col_le (h : Step c σ ρ I) (j : ℕ) : ρ.colLen j ≤ σ.colLen j + 1 := by
  by_cases hg : σ.colLen j < ρ.colLen j
  · obtain ⟨i, rfl⟩ := h.covers _ hg
    rw [h.change]
    split <;> omega
  · omega

/-- A growing physical column is the image of a selected letter. -/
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

/-- Hook contributions of a horizontal step on one fixed column. -/
def columnFactor (σ ρ : YoungDiagram) (j : ℕ) : QQt :=
  ∏ r ∈ range (ρ.colLen j), macBox ρ (r,j) / macBox σ (r,j)

/-- The horizontal coefficient uses exactly the selected columns. -/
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

/-- For a fixed column that does not grow, reindex its arm increments
by the selected letters on the right. -/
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

/-- Dividing the horizontal coefficient by the change of hooks leaves
exactly the arm increments on the unchanged columns. -/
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

/-- For a horizontal step σ ⊆ ρ with selected columns I, assume the
shifted source letters equal the physical nodes of ρ. The elementary
shift coefficient equals the horizontal Pieri coefficient times
D_c(ρ)/D_c(σ), where D_c is `boundary`. Split the shift into column
pairs and collect the changed arm factors in the unselected columns.
The boundary quotient then cancels against the next step's denominator. -/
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
