import StanleyConj.GenKTTColumnRows

/-!
# Evaluating the moving output chart on a truncated rectangle

For the column motions of `notes/geometric_ktt/horn_separation.md`
§3 (4), we evaluate output normal forms in an arbitrary algebra
over the dual numbers. In a rectangle ending at the last cell of row `r`,
translate the abscissa by the mean velocity of the columns in that row.
The resulting evaluation respects multiplication by the abscissa. The
ordinate is used only to start each row, as in `WGA.cellMat`.
-/

open scoped Matrix

noncomputable section
namespace UnionCorr.KTT

open WGA StanleySmooth.Horn

variable {ρ : YoungDiagram} {A : Type*} [CommRing A]

/-- Translating a nilpotent abscissa by the mean of the first `d + 1`
column velocities imposes the row relation of width `d + 1`. All wider
relations follow because products of two infinitesimal corrections vanish. -/
private theorem column_shift_power (h : ℕ → ℂ) (ι : DualNumber ℂ →+* A)
    (x : A) (d : ℕ) (hx : x ^ (d + 1) = 0) (k : ℕ) (hk : d ≤ k) :
    let X := x + ι (TrivSqZeroExt.inr (h (d + 1) / ((d : ℂ) + 1)))
    X ^ (k + 1) = ι (TrivSqZeroExt.inr (h (k + 1))) * X ^ k := by
  let e : ℂ →+ A := ι.toAddMonoidHom.comp (TrivSqZeroExt.inrHom ℂ ℂ).toAddMonoidHom
  have he (u v : ℂ) : e u * e v = 0 := by
    change ι (TrivSqZeroExt.inr u) * ι (TrivSqZeroExt.inr v) = 0
    rw [← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]
  let δ := e (h (d + 1) / ((d : ℂ) + 1))
  have hδ : δ ^ 2 = 0 := by rw [sq]; exact he _ _
  have hm : (d + 1) • δ = e (h (d + 1)) := by
    unfold δ
    rw [← map_nsmul, nsmul_eq_mul, Nat.cast_succ, mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero d)]
  let X := x + δ
  change X ^ (k + 1) = e (h (k + 1)) * X ^ k
  induction k, hk using Nat.le_induction with
  | base =>
    have hp := congrArg (Polynomial.eval (x + δ)) (shifted_power δ hδ d)
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      add_sub_cancel_right, hx, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_monomial, hm] at hp
    exact sub_eq_zero.mp hp.symm
  | succ k _ ih =>
    rw [pow_succ X (k + 1), ih, mul_assoc, ← pow_succ, ih]
    simp only [← mul_assoc, he, zero_mul]

/-- Evaluation of standard monomials intertwines the abscissa matrix
with multiplication by `X` if the row border relations hold.
The claim uses only the abscissa columns of the chart. -/
private theorem column_x_eval (H : ℕ → A) (v : ChartVar ρ → A)
    (hv : ∀ q, v q = if q.1.2.1.val + (0, 1) = step q.1.1 q.1.2.2.val then
      H (step q.1.1 q.1.2.2.val).2 else 0) (X y : A)
    (hr : ∀ i k : ℕ, ρ.rowLen i = k + 1 →
      X ^ (k + 1) * y ^ i = H (k + 1) * X ^ k * y ^ i) :
    let E := fun c : Cell ρ => X ^ c.val.2 * y ^ c.val.1
    E ᵥ* mulMat ρ v .x = X • E := by
  intro E
  funext c
  change E ⬝ᵥ (mulMat ρ v .x).col c = X * E c
  by_cases hs : step .x c.val ∈ ρ.cells
  · rw [← Matrix.mulVec_single_one, mulMat_mulVec_single' ρ v .x c hs, dotProduct_single_one]
    simp [E, step, pow_succ', mul_assoc]
  · have hw : ρ.rowLen c.val.1 = c.val.2 + 1 := by
      have hc : c.val.2 < ρ.rowLen c.val.1 := YoungDiagram.mem_iff_lt_rowLen.mp c.property
      rw [step, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hs
      omega
    have hb : (mulMat ρ v .x).col c = Pi.single c (H (c.val.2 + 1)) := by
      funext b
      rw [Matrix.col_apply, mulMat, dite_eq_left hs]
      refine (hv ⟨(.x, b, c), hs⟩).trans ?_
      change (if b.val + (0, 1) = c.val + (0, 1) then H (c.val.2 + 1) else 0) = _
      by_cases hbc : b = c
      · subst b
        rw [ite_eq_left rfl, Pi.single_eq_same]
      · rw [ite_eq_right (fun he => hbc (Subtype.ext (add_right_cancel he))),
          Pi.single_eq_of_ne hbc]
    rw [hb, dotProduct_single]
    dsimp only [E]
    rw [← mul_assoc X, ← pow_succ', hr _ _ hw]
    ring

/-- Let `z` be the tangent vector of the column motion with partial sums `h`,
and let row `r` of the diagram have width `d + 1`. In a ring `A` receiving a map
from the dual numbers, let `x ^ (d + 1) = 0` and `y ^ (r + 1) = 0`. Shift `x` by
the image of `ε h(d+1) / (d+1)`, the average speed of the columns of row `r`
times `ε`. Then every monomial has the same value at the shifted abscissa and
the ordinate `y` as its normal form in the chart at the point `ε z`. -/
theorem column_output {ρ : YoungDiagram} (h : ℕ → ℂ) (h0 : h 0 = 0) (z : ChartVar ρ → ℂ)
    (hz : ∀ q, z q = if q.1.2.1.val + (0, 1) = step q.1.1 q.1.2.2.val then
      h (step q.1.1 q.1.2.2.val).2 else 0) {A : Type*} [CommRing A]
    (ι : DualNumber ℂ →+* A) (x y : A) (r d : ℕ) (hd : ρ.rowLen r = d + 1)
    (hx : x ^ (d + 1) = 0) (hy : y ^ (r + 1) = 0) (a b : ℕ) :
    let X := x + ι (TrivSqZeroExt.inr (h (d + 1) / ((d : ℂ) + 1)))
    X ^ b * y ^ a = ∑ i : Cell ρ, (X ^ i.val.2 * y ^ i.val.1) *
      ι (piCol ρ (fun q => TrivSqZeroExt.inr (z q) : ChartVar ρ → DualNumber ℂ) (a, b) i) := by
  intro X
  let u (q : ChartVar ρ) : DualNumber ℂ := TrivSqZeroExt.inr (z q)
  let H (n : ℕ) := ι (TrivSqZeroExt.inr (h n))
  let v := ι ∘ u
  have hv (q) : v q = if q.1.2.1.val + (0, 1) = step q.1.1 q.1.2.2.val then
      H (step q.1.1 q.1.2.2.val).2 else 0 := by
    change ι (TrivSqZeroExt.inr (z q)) = _
    rw [hz]
    split <;> simp [H]
  let E (c : Cell ρ) := X ^ c.val.2 * y ^ c.val.1
  have hE : E ᵥ* mulMat ρ v .x = X • E := by
    refine column_x_eval H v hv X y ?_
    intro i k hw
    by_cases hi : i ≤ r
    · have hdk : d ≤ k := by
        have hle := ρ.rowLen_anti i r hi
        omega
      exact congrArg (· * y ^ i) (column_shift_power h ι x d hx k hdk)
    · rw [pow_eq_zero_of_le (Nat.lt_of_not_ge hi) hy, mul_zero, mul_zero]
  change X ^ b * y ^ a = E ⬝ᵥ (ι ∘ piCol ρ u (a, b))
  rw [ChartNum.comp_piCol]
  induction b with
  | zero =>
    rw [pow_zero, one_mul]
    by_cases ha : (a, 0) ∈ ρ.cells
    · let c : Cell ρ := ⟨(a, 0), ha⟩
      rw [show piCol ρ v (a, 0) = Pi.single c 1 from piCol_mem ρ v c,
        dotProduct_single_one]
      simp [E, c]
    · have hra : r < a := by
        rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at ha
        by_contra! he
        have hle := ρ.rowLen_anti a r he
        omega
      have hH : H 0 = 0 := by simp [H, h0]
      have hp := column_padded v (fun q hq => by rw [hv, hq, hH, ite_self]) a ha
      rw [hp, dotProduct_zero, pow_eq_zero_of_le hra hy]
  | succ b ih =>
    have hs : piCol ρ v (a, b + 1) = mulMat ρ v .x *ᵥ piCol ρ v (a, b) := by
      simp only [piCol, cellMat, pow_succ', mul_assoc, Matrix.mulVec_mulVec]
    rw [hs, Matrix.dotProduct_mulVec, hE, smul_dotProduct, smul_eq_mul, ← ih,
      pow_succ', mul_assoc]

end UnionCorr.KTT
