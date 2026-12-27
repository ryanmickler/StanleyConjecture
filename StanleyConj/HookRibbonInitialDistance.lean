import StanleyConj.HookRibbonInitialBounds

/-!
# Polynomial lifts to the least-distance degeneration

Codex, `bdd_circular_loops.md` §§1 and 3 (3), and
`bdd_circular_facets.md` §5 at 52e4bc7. We take the ordinary degree
piece before the least-distance piece. A point with a polynomial lift
annihilates that piece of every relation in the reduced ideal. No claim
about reducedness of the special fibre is needed.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial
open scoped MonomialOrder

variable {p a b : ℕ}

/-- Evaluation of a coefficient-free monomial as a function of a point. -/
def powerValue {E R : Type} [Fintype E] [CommMonoid R] (d : E →₀ ℕ) (x : E → R) : R :=
  ∏ c, x c ^ d c

/-- Scalar dilation separates ordinary degree. -/
theorem powerValue_smul (d : NCoord p →₀ ℕ) (x : NCoord p → ℂ) (z : ℂ) :
    powerValue d (fun c => z * x c) = z ^ d.degree * powerValue d x := by
  simp only [powerValue,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,Finsupp.degree_eq_sum]

/-- Dilation by the absolute distances realizes the total-length comparison. -/
theorem powerValue_length (d : NCoord p →₀ ℕ) (x : NCoord p → ℂ) (z : ℂ) :
    powerValue d (fun c => z ^ arrowLength c * x c) =
      z ^ totalLength d * powerValue d x := by
  simp only [powerValue,mul_pow,prod_mul_distrib,← pow_mul,prod_pow_eq_pow_sum,
    totalLength,Finsupp.weight_eq_sum,nsmul_eq_mul]
  congr 2
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- The circular rank stratum with weak rank bounds is stable under
simultaneous nonzero scalar multiplication of both blocks. -/
theorem Zset_scale {x : NCoord (a+b+1) → ℂ} (hx : x ∈ Zset a b) {z : ℂ} (hz : z ≠ 0) :
    (fun c => z * x c) ∈ Zset a b := by
  obtain ⟨hab,hba,ha,hb⟩ := hx
  have hu : z ∈ nonZeroDivisors ℂ := mem_nonZeroDivisors_of_ne_zero hz
  change (z • matA x) * (z • matB x) = 0 ∧ (z • matB x) * (z • matA x) = 0 ∧
    (z • matA x).rank ≤ a ∧ (z • matB x).rank ≤ b
  simp only [smul_mul_assoc,mul_smul_comm,hab,hba,smul_zero,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ hu,ha,hb,and_self]

open Polynomial in
/-- Polynomial identity on the punctured line, by cancellation of X. -/
theorem punctured_zero {P : Polynomial ℂ} (h : ∀ z : ℂ, z ≠ 0 → P.eval z = 0) : P = 0 := by
  have hp : Polynomial.X * P = 0 := by
    apply Polynomial.funext
    intro z
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_zero]
    by_cases hz : z = 0
    · rw [hz, zero_mul]
    rw [h z hz,mul_zero]
  exact (mul_eq_zero.mp hp).resolve_left Polynomial.X_ne_zero

/-- Each ordinary degree piece vanishes on the circular complex. -/
theorem Zideal_degree_slice {x : NCoord (a+b+1) → ℂ} (hx : x ∈ Zset a b)
    {f : MvPolynomial (NCoord (a+b+1)) ℂ} (hf : f ∈ Zideal a b) (n : ℕ) :
    ∑ e ∈ f.support with e.degree = n, coeff e f * powerValue e x = 0 := by
  let P := ∑ e ∈ f.support, Polynomial.C (coeff e f * powerValue e x) * Polynomial.X ^ e.degree
  have hP : P = 0 := by
    apply punctured_zero
    intro z hz
    have he := mem_vanishingIdeal_iff.mp hf _ (Zset_scale hx hz)
    change eval _ f = 0 at he
    conv at he => lhs; arg 2; rw [f.as_sum]
    rw [map_sum] at he
    unfold P
    rw [Polynomial.eval_finsetSum,← he]
    apply sum_congr rfl
    intro e _
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
      eval_monomial,Finsupp.prod_pow]
    change _ = coeff e f * powerValue e (fun c => z * x c)
    rw [powerValue_smul]
    ring
  have he := congrArg (Polynomial.lcoeff ℂ n) hP
  simp only [P,map_sum,Polynomial.lcoeff_apply,Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at he
  rw [sum_filter]
  simpa only [eq_comm] using he

/-- Polynomial W in (3). Multiplication of its entries by the
corresponding distance powers must give a point of Z off zero. -/
def DistanceLift (a b : ℕ) (v : NCoord (a+b+1) → ℂ) : Prop :=
  ∃ W : NCoord (a+b+1) → Polynomial ℂ, (∀ c, (W c).eval 0 = v c) ∧
    ∀ z : ℂ, z ≠ 0 → (fun c => z ^ arrowLength c * (W c).eval z) ∈ Zset a b

/-- The terms with the same first two chain-order keys as d. -/
def distanceSlice (f : MvPolynomial (NCoord p) ℂ) (d : NCoord p →₀ ℕ) :=
  (f.support.filter fun e => e.degree = d.degree).filter fun e => totalLength e = totalLength d

/-- A polynomial lift annihilates the least-length terms of every
ordinary degree piece whenever no shorter term occurs in that piece. -/
theorem DistanceLift.vanish {v : NCoord (a+b+1) → ℂ} (hv : DistanceLift a b v)
    {f : MvPolynomial (NCoord (a+b+1)) ℂ} (hf : f ∈ Zideal a b)
    {d : NCoord (a+b+1) →₀ ℕ}
    (hmin : ∀ e ∈ f.support, e.degree = d.degree → totalLength d ≤ totalLength e) :
    ∑ e ∈ distanceSlice f d, coeff e f * powerValue e v = 0 := by
  obtain ⟨W,h0,hw⟩ := hv
  let E := f.support.filter fun e => e.degree = d.degree
  let P := ∑ e ∈ E, Polynomial.X ^ totalLength e *
    (Polynomial.C (coeff e f) * powerValue e W)
  have hp : P = 0 := by
    apply punctured_zero
    intro z hz
    unfold P
    rw [Polynomial.eval_finsetSum,← Zideal_degree_slice (hw z hz) hf d.degree]
    apply sum_congr rfl
    intro e _
    rw [powerValue_length]
    simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
      powerValue,Polynomial.eval_prod]
    ring
  have he := congrArg (Polynomial.lcoeff ℂ (totalLength d)) hp
  simp only [P,map_sum,Polynomial.lcoeff_apply,Polynomial.coeff_X_pow_mul',
    Polynomial.coeff_zero] at he
  rw [distanceSlice,sum_filter]
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro e he'
  have hle := hmin e (mem_filter.mp he').1 (mem_filter.mp he').2
  rcases hle.eq_or_lt with h | h
  · rw [h]
    simp only [le_refl,↓reduceIte,tsub_self,Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_mul,Polynomial.eval_C,powerValue,Polynomial.eval_prod,Polynomial.eval_pow,h0]
  · simp [h.not_ge,h.ne']

/-- The exponent leading for the full chain order minimizes distance
in its own ordinary degree. -/
theorem chainOrder_minLength {f : MvPolynomial (NCoord p) ℂ} {e : NCoord p →₀ ℕ}
    (he : e ∈ f.support) (heq : e.degree = ((chainOrder p).degree f).degree) :
    totalLength ((chainOrder p).degree f) ≤ totalLength e := by
  rcases ((chainOrder p).le_degree he).eq_or_lt with h|h
  · rw [(chainOrder p).toSyn.injective h]
  obtain h'|⟨_,h'|⟨h',_⟩⟩ := (chainOrderWith_lt_iff _ _ _).mp h
  · exact (h'.ne heq).elim
  · exact h'.le
  · exact h'.ge

end SymFun.HookRibbon.Circular
