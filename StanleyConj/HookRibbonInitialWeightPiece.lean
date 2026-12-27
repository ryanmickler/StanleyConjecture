import StanleyConj.HookRibbonInitialMatching
import StanleyConj.HookRibbonInitialSection

/-!
# Successive weight pieces on a line

Codex, `bdd_circular_facets.md` §§4–5 at 52e4bc7 (unpublished). Work
with relations on sets of points. A polynomial lift is sufficient for
the special fibre test. This formulation also allows taking the closure
of the starting family or of the family of limits.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial

variable {E : Type} {w : E → ℕ} {Y : Set (E → ℂ)}
  {f : MvPolynomial E ℂ} {n : ℕ}

/-- The weight n part of a polynomial. -/
def weightPiece (w : E → ℕ) (n : ℕ) (f : MvPolynomial E ℂ) :=
  ∑ e ∈ f.support with Finsupp.weight w e = n, monomial e (coeff e f)

/-- Coefficients are unchanged at precisely the specified weight. -/
theorem coeff_weightPiece (e : E →₀ ℕ) :
    coeff e (weightPiece w n f) = if Finsupp.weight w e = n then coeff e f else 0 := by
  classical
  rw [weightPiece,coeff_sum,sum_filter,sum_eq_single e]
  · simp [coeff_monomial]
  · intro d _ h
    simp [coeff_monomial,h]
  · intro h
    simp only [mem_support_iff,not_not] at h
    simp [h]

/-- Reading the support after taking a weight piece. -/
theorem mem_support_weightPiece (e : E →₀ ℕ) :
    e ∈ (weightPiece w n f).support ↔ e ∈ f.support ∧ Finsupp.weight w e = n := by
  simp only [mem_support_iff,coeff_weightPiece]
  split <;> simp_all

/-- Evaluation of a weight piece as a sum of ordinary functions. -/
theorem eval_weightPiece [Fintype E] (v : E → ℂ) :
    eval v (weightPiece w n f) =
      ∑ e ∈ f.support with Finsupp.weight w e = n, coeff e f * powerValue e v := by
  simp only [weightPiece,map_sum,eval_monomial,Finsupp.prod_pow,powerValue]

/-- Dilation of each coordinate by its own weight gives the additive
weight on a monomial. -/
theorem powerValue_weight [Fintype E] (d : E →₀ ℕ) (x : E → ℂ) (z : ℂ) :
    powerValue d (fun c => z ^ w c * x c) =
      z ^ Finsupp.weight w d * powerValue d x := by
  simp only [powerValue,mul_pow,prod_mul_distrib,← pow_mul,prod_pow_eq_pow_sum,
    Finsupp.weight_eq_sum,nsmul_eq_mul]
  congr 2
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- A homogeneous family annihilates each piece of a relation separately. -/
theorem weightPiece_mem [Fintype E] (hy : ∀ x ∈ Y, ∀ z : ℂ, z ≠ 0 →
    (fun c => z ^ w c * x c) ∈ Y) (hf : f ∈ vanishingIdeal ℂ Y) (n : ℕ) :
    weightPiece w n f ∈ vanishingIdeal ℂ Y := by
  apply mem_vanishingIdeal_iff.mpr
  intro x hx
  let P := ∑ e ∈ f.support,
    Polynomial.C (coeff e f * powerValue e x) * Polynomial.X ^ Finsupp.weight w e
  have hP : P = 0 := by
    apply punctured_zero
    intro z hz
    have he := mem_vanishingIdeal_iff.mp hf _ (hy x hx z hz)
    change eval _ f = 0 at he
    conv at he => lhs; arg 2; rw [f.as_sum]
    rw [map_sum] at he
    unfold P
    rw [Polynomial.eval_finsetSum,← he]
    apply sum_congr rfl
    intro e _
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
      eval_monomial,Finsupp.prod_pow]
    change _ = coeff e f * powerValue e (fun c => z ^ w c * x c)
    rw [powerValue_weight]
    ring
  have he := congrArg (Polynomial.lcoeff ℂ n) hP
  simp only [P,map_sum,Polynomial.lcoeff_apply,Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at he
  rw [aeval_eq_eval,eval_weightPiece,sum_filter]
  simpa only [eq_comm] using he

/-- Points annihilating all minimum-weight pieces of relations on Y. -/
def weightLimit (w : E → ℕ) (Y : Set (E → ℂ)) : Set (E → ℂ) :=
  {v | ∀ f ∈ vanishingIdeal ℂ Y, ∀ n, (∀ e ∈ f.support, n ≤ Finsupp.weight w e) →
    eval v (weightPiece w n f) = 0}

/-- Minimum pieces of relations vanish on the weight limit. -/
theorem weightPiece_mem_limit (hf : f ∈ vanishingIdeal ℂ Y)
    (hm : ∀ e ∈ f.support, n ≤ Finsupp.weight w e) :
    weightPiece w n f ∈ vanishingIdeal ℂ (weightLimit w Y) :=
  mem_vanishingIdeal_iff.mpr fun _ hv => hv f hf n hm

/-- One regular arc through a point suffices for membership in the
weight limit. The nonzero fibres may belong to the Zariski closure. -/
theorem mem_weightLimit_of_arc [Fintype E] (W : E → Polynomial ℂ) {v : E → ℂ}
    (h0 : ∀ c, (W c).eval 0 = v c)
    (hw : ∀ z : ℂ, z ≠ 0 → (fun c => z ^ w c * (W c).eval z) ∈
      zeroLocus ℂ (vanishingIdeal ℂ Y)) :
    v ∈ weightLimit w Y := by
  intro f hf n hmin
  let P := ∑ e ∈ f.support, Polynomial.X ^ Finsupp.weight w e *
    (Polynomial.C (coeff e f) * powerValue e W)
  have hp : P = 0 := by
    apply punctured_zero
    intro z hz
    have he := mem_zeroLocus_iff.mp (hw z hz) f hf
    change eval _ f = 0 at he
    conv at he => lhs; arg 2; rw [f.as_sum]
    rw [map_sum] at he
    unfold P
    rw [Polynomial.eval_finsetSum,← he]
    apply sum_congr rfl
    intro e _
    rw [eval_monomial,Finsupp.prod_pow]
    change _ = coeff e f * powerValue e (fun c => z ^ w c * (W c).eval z)
    rw [powerValue_weight]
    simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
      powerValue,Polynomial.eval_prod]
    ring
  have he := congrArg (Polynomial.lcoeff ℂ n) hp
  simp only [P,map_sum,Polynomial.lcoeff_apply,Polynomial.coeff_X_pow_mul',
    Polynomial.coeff_zero] at he
  rw [eval_weightPiece,sum_filter]
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro e he'
  rcases (hmin e he').eq_or_lt with h | h
  · rw [h]
    simp only [le_refl,↓reduceIte,tsub_self,Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_mul,Polynomial.eval_C,powerValue,Polynomial.eval_prod,Polynomial.eval_pow,h0]
  · simp [h.not_ge,h.ne']

/-- Closure of a family in the limit remains in that limit. -/
theorem closure_subset_weightLimit {V : Set (E → ℂ)} (h : V ⊆ weightLimit w Y) :
    zeroLocus ℂ (vanishingIdeal ℂ V) ⊆ weightLimit w Y := by
  intro v hv f hf n hm
  exact mem_zeroLocus_iff.mp hv _ (mem_vanishingIdeal_iff.mpr fun x hx => h hx f hf n hm)

/-- A monomial on a coordinate plane has zero coefficient in any
relation vanishing on that plane. -/
theorem coeff_eq_zero_on_plane (Q : E → Prop) [DecidablePred Q]
    (h : ∀ z : E → ℂ, (fun c => if Q c then z c else 0) ∈ Y)
    (hf : f ∈ vanishingIdeal ℂ Y) {d : E →₀ ℕ} (hd : ∀ c ∈ d.support, Q c) :
    coeff d f = 0 := by
  classical
  let g := aeval (fun c => if Q c then (X c : MvPolynomial E ℂ) else 0) f
  have hg : g = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_zero,← aeval_eq_eval]
    unfold g
    rw [comp_aeval_apply]
    simpa only [apply_ite (aeval z),aeval_X,map_zero] using mem_vanishingIdeal_iff.mp hf _ (h z)
  have he := congrArg (coeff d) hg
  unfold g at he
  rwa [coeff_aeval_kill,ite_eq_left hd,coeff_zero] at he

end SymFun.HookRibbon.Circular
