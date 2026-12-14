import StanleyConj.HoneycombLeaf

/-!
# A tangent vector for each kept column

We give a direct chart proof of the signed matrix calculation of
`notes/stanley_8_5/canonical_diagram/canonical_diagram.md` (6d4d077). A column of the unsigned
matrix is a single jump in multiplication by x, followed by a change of
monomial basis. The commutators drop out of the trace pairing.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram


open WGA Matrix KTT
variable {ρ : YoungDiagram} {a l j : ℕ}

/-- Drop a+1 columns and increase the row by l, beyond the cut at j+a.
The formula also applies to a monomial just outside the diagram. -/
def moved (a l j : ℕ) (b c : ℕ × ℕ) : ℂ :=
  if j+a < c.2 ∧ b.2 + (a+1) = c.2 ∧ b.1 = c.1 + l then 1 else 0

/-- The change of basis on the standard monomials after the cut. -/
def basisShift (ρ : YoungDiagram) (a l j : ℕ) : Matrix (Cell ρ) (Cell ρ) ℂ :=
  Matrix.of fun b c => moved a l j b.val c.val

/-- The only change in X before returning to the monomial basis sends
column j+a to column j, raised by l rows. -/
def jump (ρ : YoungDiagram) (a l j : ℕ) : Matrix (Cell ρ) (Cell ρ) ℂ :=
  Matrix.of fun b c =>
    if c.val.2 = j+a ∧ b.val.2 = j ∧ b.val.1 = c.val.1 + l then 1 else 0

/-- The chart vector defined on the border by the same shift. -/
def column (ρ : YoungDiagram) (a l j : ℕ) : ChartVar ρ → ℂ :=
  fun q => moved a l j q.1.2.1.val (step q.1.1 q.1.2.2.val)

/-- Multiplication after a shift is computed on exponents. If the final
cell belongs to the diagram, its predecessor belongs to it too. -/
theorem mat0_basisShift (a l j : ℕ) (d : Dir) (b c : Cell ρ) :
    (mat0 ρ d * basisShift ρ a l j) b c =
      if j+a < c.val.2 ∧ b.val.2 + (a+1) = (step d c.val).2 ∧
        b.val.1 = (step d c.val).1 + l then 1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : j+a < c.val.2 ∧ b.val.2 + (a+1) = (step d c.val).2 ∧
      b.val.1 = (step d c.val).1 + l
  · rw [if_pos h]
    have hm : (c.val.1+l,c.val.2-(a+1)) ∈ ρ.cells := by
      have hi : c.val.1+l ≤ b.val.1 := by cases d <;> simp only [step] at h <;> omega
      have hk : c.val.2-(a+1) ≤ b.val.2 := by cases d <;> simp only [step] at h <;> omega
      exact ρ.up_left_mem hi hk b.property
    let p : Cell ρ := ⟨_,hm⟩
    have hp : b.val = step d p.val := by
      cases d <;> simp only [p, step, Prod.ext_iff] at * <;> constructor <;> omega
    rw [Finset.sum_eq_single p]
    · rw [mat0_apply, if_pos hp, one_mul]
      simp only [basisShift, of_apply, moved, p]
      rw [if_pos ⟨h.1,by omega,trivial⟩]
    · intro i _ hi
      rw [mat0_apply, if_neg, zero_mul]
      intro he
      apply hi
      rw [hp] at he
      apply Subtype.ext
      cases d <;> simp only [step, Prod.ext_iff, Nat.add_right_cancel_iff] at he <;>
        exact Prod.ext he.1.symm he.2.symm
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    simp only [mat0_apply, basisShift, of_apply, moved]
    split_ifs with he hm
    · exfalso
      apply h
      cases d <;> simp only [step, Prod.ext_iff] at * <;> omega
    all_goals simp

/-- In the abscissa direction the jump remains in addition to the
commutator contribution from the change of basis. -/
theorem tanMat_column_x (ρ : YoungDiagram) (a l j : ℕ) :
    tanMat ρ .x (column ρ a l j) =
      jump ρ a l j + (mat0 ρ .x * basisShift ρ a l j - basisShift ρ a l j * mat0 ρ .x) := by
  ext b c
  rw [WGA.tanMat_apply, Matrix.add_apply, Matrix.sub_apply, mat0_basisShift, mul_mat0_apply]
  by_cases h : step .x c.val ∈ ρ.cells
  · rw [dif_neg (not_not.mpr h), dif_pos h]
    simp only [basisShift, jump, of_apply, moved, step]
    grind
  · rw [dif_pos h, dif_neg h]
    simp only [column, jump, of_apply, moved, step]
    grind

/-- In the ordinate direction the entire variation is a commutator. -/
theorem tanMat_column_y (ρ : YoungDiagram) (a l j : ℕ) :
    tanMat ρ .y (column ρ a l j) =
      mat0 ρ .y * basisShift ρ a l j - basisShift ρ a l j * mat0 ρ .y := by
  ext b c
  rw [WGA.tanMat_apply, Matrix.sub_apply, mat0_basisShift, mul_mat0_apply]
  by_cases h : step .y c.val ∈ ρ.cells
  · rw [dif_neg (not_not.mpr h), dif_pos h]
    exact (sub_self _).symm
  · rw [dif_pos h, dif_neg h, sub_zero]
    rfl

/-- The kept-column test is exactly what is needed at the top of the
source column to commute with multiplication by y. -/
theorem jump_comm (h : ρ.colLen j - ρ.colLen (j+a) ≤ l) :
    jump ρ a l j * mat0 ρ .y = mat0 ρ .y * jump ρ a l j := by
  ext b c
  rw [mul_mat0_apply, Matrix.mul_apply]
  by_cases he : c.val.2 = j+a ∧ b.val.2 = j ∧ b.val.1 = c.val.1 + 1 + l
  · have hc : step .y c.val ∈ ρ.cells := by
      have ht := mem_iff_lt_colLen.mp (show (b.val.1,b.val.2) ∈ ρ from b.property)
      rw [he.2.1] at ht
      apply mem_iff_lt_colLen.mpr
      simp only [he.1]
      omega
    have hi : c.val.1+l ≤ b.val.1 := by omega
    let p : Cell ρ := ⟨(c.val.1+l,j),ρ.up_left_mem hi he.2.1.ge b.property⟩
    have hp : b.val = step .y p.val := by simp only [p, step, Prod.ext_iff]; omega
    rw [dif_pos hc, Finset.sum_eq_single p]
    · rw [mat0_apply, if_pos hp, one_mul]
      simp [jump, step, he.1, he.2.1, he.2.2, p]
    · intro i _ hi
      rw [mat0_apply, if_neg, zero_mul]
      intro hb
      apply hi
      rw [hp] at hb
      simp only [step, Prod.ext_iff, Nat.add_right_cancel_iff] at hb
      exact Subtype.ext (Prod.ext hb.1.symm hb.2.symm)
    · simp
  · have hz : ∀ i : Cell ρ, mat0 ρ .y b i * jump ρ a l j i c = 0 := by
      intro i
      simp only [mat0_apply, jump, of_apply]
      split_ifs with hb hi
      · exfalso
        simp only [step, Prod.ext_iff] at hb
        omega
      all_goals simp
    simp only [hz, Finset.sum_const_zero]
    split
    · simp [jump, step, he]
    · rfl

/-- This chart vector satisfies the linearized commutation equation. -/
theorem column_mem (h : ρ.colLen j - ρ.colLen (j+a) ≤ l) :
    column ρ a l j ∈ tanSpace ρ := by
  rw [tanSpace, LinearMap.mem_ker, Tangent.delta_eq, tanMat_column_x, tanMat_column_y]
  have hh := Tangent.dAll_sub_comm (μ := ρ) (jump ρ a l j) 0 (-basisShift ρ a l j)
  have hneg (A B : Matrix (Cell ρ) (Cell ρ) ℂ) : -A - -B = -(A-B) := by abel
  simp only [← Tangent.mat0_x, ← Tangent.mat0_y, Matrix.neg_mul, Matrix.mul_neg,
    hneg, sub_neg_eq_add, zero_add] at hh
  rw [hh, Tangent.dAll_apply]
  simp [← Tangent.mat0_y, jump_comm h]

/-- The column construction is homogeneous at the lower weight. -/
theorem column_weight (ρ : YoungDiagram) (a l j : ℕ) :
    column ρ a l j ∈ wtPiece (chartWt ρ) (lowerWt a l) := by
  rintro ⟨⟨d,b,c⟩,h⟩ hw
  unfold column moved
  split
  · rename_i he
    exfalso
    apply hw
    cases d <;> simp only [step] at he
    · have hx : c.val.2 = b.val.2+a := by omega
      simp [chartWt, dirWt, cellWt, lowerWt, wt2, he.2.2, hx, Finsupp.single_add]
      abel
    · have hx : c.val.2 = b.val.2+(a+1) := by omega
      simp [chartWt, dirWt, cellWt, lowerWt, wt2, he.2.2, hx, Finsupp.single_add]
      abel
  · rfl

/-- On a kept row the observation is exactly the unsigned incidence entry. -/
theorem xRow_column {i : ℕ} (h : ρ.rowLen i - ρ.rowLen (i+l) ≤ a) (j : ℕ) :
    xRow ρ a l i (column ρ a l j) =
      if j+a < ρ.rowLen i ∧ j < ρ.rowLen (i+l) then 1 else 0 := by
  by_cases hi : a < ρ.rowLen i
  · have hn : step .x (i,ρ.rowLen i - 1) ∉ ρ.cells := by
      rw [mem_cells, mem_iff_lt_rowLen]
      simp only [step]
      omega
    rw [xRow, dif_pos ⟨hi,by omega⟩]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Tangent.tanMat_apply, dif_pos hn]
    simp only [column, moved, step]
    grind
  · rw [xRow, dif_neg (by omega), if_neg (by omega)]
    rfl

/-- Gauge invariance reduces the trace pairing to the jump and the
ordinate matrix of the other vector. -/
theorem symp_column (h : ρ.colLen j - ρ.colLen (j+a) ≤ l)
    {v : ChartVar ρ → ℂ} (hv : v ∈ tanSpace ρ) :
    symp ρ (column ρ a l j) v = trace (jump ρ a l j * tanMat ρ .y v) := by
  rw [symp, tanMat_column_x, tanMat_column_y]
  have he := SmoothLag.trace_gauge (mat0 ρ .x) (mat0 ρ .y) (basisShift ρ a l j) 0
    (jump ρ a l j) 0 (tanMat ρ .x v) (tanMat ρ .y v) (mat0_comm ρ) (by simp [jump_comm h]) hv
  simpa using he

/-- In the trace of the jump against the transposed tangent, the only
possible summand comes from the last cell of row j. -/
theorem jump_trace (ρ : YoungDiagram) (a l j : ℕ) (z : ChartVar ρ → ℂ) :
    trace (jump ρ.transpose a l j * tanMat ρ.transpose .y (z ∘ Horn.swapVar ρ)) =
      xRow ρ l a j z := by
  let term (p : Cell ρ.transpose × Cell ρ.transpose) :=
    jump ρ.transpose a l j p.1 p.2 *
      tanMat ρ .x z (Horn.swapCells ρ p.2) (Horn.swapCells ρ p.1)
  have he : trace (jump ρ.transpose a l j * tanMat ρ.transpose .y (z ∘ Horn.swapVar ρ)) =
      ∑ p, term p := by
    rw [Horn.tanMat_swap, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, term,
      Matrix.submatrix_apply, Horn.flipDir]
  rw [he]
  have hn (p : Cell ρ.transpose × Cell ρ.transpose) (hp : term p ≠ 0) :
      (l < ρ.rowLen j ∧ ρ.rowLen j - (l+1) < ρ.rowLen (j+a)) ∧
        p.1.val = (ρ.rowLen j-1,j) ∧ p.2.val = (ρ.rowLen j-(l+1),j+a) := by
    obtain ⟨b,c⟩ := p
    have hx := left_ne_zero_of_mul hp
    have hy := right_ne_zero_of_mul hp
    have h : c.val.2 = j+a ∧ b.val.2 = j ∧ b.val.1 = c.val.1+l := by
      by_contra h
      exact hx (if_neg h)
    have hb : b.val.1 < ρ.rowLen b.val.2 :=
      mem_iff_lt_rowLen.mp (Horn.swapCells ρ b).property
    have hc : c.val.1 < ρ.rowLen c.val.2 :=
      mem_iff_lt_rowLen.mp (Horn.swapCells ρ c).property
    have hz : ¬ b.val.1+1 < ρ.rowLen b.val.2 := fun h' =>
      hy (Tangent.tanMat_of_mem .x z _ _ (mem_iff_lt_rowLen.mpr h'))
    rw [h.2.1] at hb hz
    rw [h.1] at hc
    simp only [Prod.ext_iff]
    omega
  by_cases h : l < ρ.rowLen j ∧ ρ.rowLen j - (l+1) < ρ.rowLen (j+a)
  · let b : Cell ρ := ⟨(j,ρ.rowLen j-1), mem_iff_lt_rowLen.mpr (by omega)⟩
    let c : Cell ρ := ⟨(j+a,ρ.rowLen j-(l+1)), mem_iff_lt_rowLen.mpr h.2⟩
    let q := ((Horn.swapCells ρ).symm b, (Horn.swapCells ρ).symm c)
    rw [Finset.sum_eq_single q]
    · have hj : jump ρ.transpose a l j q.1 q.2 = 1 := by
        change (if j+a = j+a ∧ j = j ∧ ρ.rowLen j-1 = ρ.rowLen j-(l+1)+l then
          (1 : ℂ) else 0) = 1
        exact if_pos (by omega)
      unfold term
      rw [hj, one_mul, xRow, dif_pos h]
      rfl
    · intro p _ hp
      by_contra h'
      exact hp (Prod.ext (Subtype.ext (hn p h').2.1) (Subtype.ext (hn p h').2.2))
    · simp
  · rw [xRow, dif_neg h]
    exact Finset.sum_eq_zero fun p _ => Classical.byContradiction fun hp => h (hn p hp).1

end UnionCorr.StanleySmooth.Honeycomb
end
