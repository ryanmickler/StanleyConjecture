import StanleyConj.SmoothHornTangent

/-!
# Row polynomials for independent column motions

The calculation leading to (4) in §3 of `notes/geometric_ktt/horn_separation.md` moves the columns
of a diagram horizontally with independent velocities. Let `h d` be the sum of the velocities of the
first `d` columns. This module computes the row relations of the moved ideal over the dual numbers,
where `ε` is the infinitesimal. In a row of length `w` the relation is given by a monic polynomial
of degree `w` in the abscissa with next coefficient `-ε h(w)` (`column_rows`). Rows beyond the
diagram are included, with length zero.

This extends the calculation of `SmoothHornRows` for a common translation. It takes place in the
Hilbert chart, and the motion need not be tangent to the union.
-/

open Finset Polynomial
open scoped Matrix

noncomputable section
namespace UnionCorr.KTT

open WGA StanleySmooth.Horn

variable {ρ : YoungDiagram} {R : Type*} [CommRing R]

/-- Suppose that the coordinates of `v` belonging to excluded monomials of abscissa exponent zero
vanish. If the cell `(i, 0)` does not belong to the diagram, the normal form of `y ^ i` is zero. -/
theorem column_padded (v : ChartVar ρ → R)
    (hv : ∀ q, (step q.1.1 q.1.2.2.val).2 = 0 → v q = 0)
    (i : ℕ) (hi : (i, 0) ∉ ρ.cells) : piCol ρ v (i, 0) = 0 := by
  induction i with
  | zero =>
    funext b
    exact (hi (ρ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) b.2)).elim
  | succ i ih =>
    have he : piCol ρ v (i + 1, 0) = mulMat ρ v .y *ᵥ piCol ρ v (i, 0) := by
      simp [piCol, cellMat, pow_succ', Matrix.mulVec_mulVec]
    rw [he]
    by_cases hc : (i, 0) ∈ ρ.cells
    · let c : Cell ρ := ⟨(i, 0), hc⟩
      rw [show piCol ρ v (i, 0) = Pi.single c 1 from piCol_mem ρ v c,
        Matrix.mulVec_single_one]
      funext b
      have hs : step .y c.val ∉ ρ.cells := hi
      rw [Matrix.col_apply, mulMat, dite_eq_left hs]
      exact hv _ rfl
    · rw [ih hc, Matrix.mulVec_zero]

/-- **The row relation of a column motion.** Let `H 0 = 0`. Let `v` be the chart point whose
coordinate is `H j` if the excluded monomial has abscissa exponent `j` and the standard monomial is
its quotient by `x`, and zero otherwise. In a row `i` of length `w ≥ 1` the row relation at `v` is
`y^i (x^w - H(w) x^(w-1))`. In a row of length zero it is `y^i`. This holds over any commutative
ring. -/
theorem column_row_relation (H : ℕ → R) (h0 : H 0 = 0) (v : ChartVar ρ → R)
    (hv : ∀ q, v q = if q.1.2.1.val + (0, 1) = step q.1.1 q.1.2.2.val then
      H (step q.1.1 q.1.2.2.val).2 else 0) (i : ℕ) :
    rowRelation ρ v i = monomial i
      (X ^ ρ.rowLen i - monomial (ρ.rowLen i - 1) (H (ρ.rowLen i))) := by
  unfold rowRelation
  cases hi : ρ.rowLen i with
  | zero =>
    have hn : (i, 0) ∉ ρ.cells := by
      simp [YoungDiagram.mem_iff_lt_rowLen, hi]
    have hp := column_padded v (fun q hq => by rw [hv, hq, h0, ite_self]) i hn
    simp [hp, h0]
  | succ d =>
    have hc : (i, d) ∈ ρ.cells := by
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hi]
      exact Nat.lt_succ_self _
    let c : Cell ρ := ⟨(i, d), hc⟩
    have hs : step .x c.val ∉ ρ.cells := by
      simp [c, step, YoungDiagram.mem_iff_lt_rowLen, hi]
    have he : piCol ρ v (i, d + 1) = mulMat ρ v .x *ᵥ piCol ρ v c.val := by
      simp only [c, piCol, cellMat, pow_succ', mul_assoc, Matrix.mulVec_mulVec]
    have hp (b : Cell ρ) : piCol ρ v (i, d + 1) b = if b = c then H (d + 1) else 0 := by
      rw [he, piCol_mem, Matrix.mulVec_single_one, Matrix.col_apply, mulMat, dite_eq_left hs]
      refine (hv ⟨(.x, b, c), hs⟩).trans ?_
      simp [c, step, Subtype.ext_iff, Prod.ext_iff]
    rw [monomial_sub, sum_eq_single c]
    · rw [hp, ite_eq_left rfl]
      rfl
    · intro b _ hb
      rw [hp, ite_eq_right hb, monomial_zero_right, monomial_zero_right]
    · simp

/-- Let `z` be the tangent vector of the column motion with partial sums `h`, where `h 0 = 0`. Over
the dual numbers, the row relation of row `i` at `ε z` is `y^i` times a monic polynomial in the
abscissa. The degree of this polynomial is the row length `w`, and its next coefficient is
`-ε h(w)`. This includes rows of length zero. These polynomials are the rows in the determinant
calculation for §3 (4). -/
theorem column_rows (h : ℕ → ℂ) (h0 : h 0 = 0) (z : ChartVar ρ → ℂ)
    (hz : ∀ q, z q = if q.1.2.1.val + (0, 1) = step q.1.1 q.1.2.2.val then
      h (step q.1.1 q.1.2.2.val).2 else 0) :
    ∃ f : ℕ → Polynomial (DualNumber ℂ), ∀ i : ℕ,
      (f i).Monic ∧ (f i).natDegree = ρ.rowLen i ∧
      (f i).nextCoeff = -TrivSqZeroExt.inr (h (ρ.rowLen i)) ∧
      rowRelation ρ (fun q => TrivSqZeroExt.inr (z q) : ChartVar ρ → DualNumber ℂ) i =
        monomial i (f i) := by
  let H (d : ℕ) : DualNumber ℂ := TrivSqZeroExt.inr (h d)
  have hH : H 0 = 0 := by simp [H, h0]
  let v (q : ChartVar ρ) : DualNumber ℂ := TrivSqZeroExt.inr (z q)
  have hv (q) : v q = if q.1.2.1.val + (0, 1) = step q.1.1 q.1.2.2.val then
      H (step q.1.1 q.1.2.2.val).2 else 0 := by
    unfold v
    rw [hz]
    split <;> simp [H]
  let f (n : ℕ) := X ^ n - monomial (n - 1) (H n)
  have hf (n : ℕ) : (f n).Monic ∧ (f n).natDegree = n ∧ (f n).nextCoeff = -H n := by
    cases n with
    | zero =>
      have hf0 : f 0 = 1 := by
        unfold f
        rw [hH, monomial_zero_right, pow_zero]
        exact sub_zero (1 : Polynomial (DualNumber ℂ))
      rw [hf0, hH]
      simp [nextCoeff]
    | succ d =>
      have hd : (f (d + 1)).natDegree = d + 1 := by
        unfold f
        rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
        rw [natDegree_X_pow]
        exact (natDegree_monomial_le _).trans_lt (Nat.lt_succ_self d)
      refine ⟨monic_X_pow_sub ((degree_monomial_le d _).trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))), hd, ?_⟩
      rw [nextCoeff, hd]
      simp [f, coeff_X_pow]
  refine ⟨fun i => f (ρ.rowLen i), fun i => ?_⟩
  obtain ⟨hm, hd, hc⟩ := hf (ρ.rowLen i)
  exact ⟨hm, hd, hc, column_row_relation H hH v hv i⟩

end UnionCorr.KTT
