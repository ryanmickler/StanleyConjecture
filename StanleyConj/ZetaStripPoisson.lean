import StanleyConj.ZetaStripMinors

/-!
# The Poisson bracket on the graph

We verify the Lagrangian calculation of §2 of `notes/geometric_symmetries/hook_matrix_cone.md`
(f9ffd46e, 12 December 2026) by polynomial arcs. Write p for (a,A) and
q for (b,Bᵀ). Varying one q coordinate differentiates p by a symmetric
matrix. The calculation works on the entire open graph, including at
singular B.
-/

open Geo Matrix MvPolynomial
open scoped Matrix
namespace UnionCorr.StripCone
noncomputable section
open MonSymm
variable {n : ℕ}
local notation "I" => tangentConeIdeal (Yideal n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "GLY" => GL (YCoord n) ℂ
local notation "PolyY" => MvPolynomial (YCoord n) ℂ
local notation "T" => (Polynomial.X : Polynomial ℂ)
local notation "K" => (Polynomial.C : ℂ →+* Polynomial ℂ)
local notation "Pair" => Option (Fin n × Fin n)

/-- The momentum coordinates a and A in the trace pairing. -/
def pos : Pair → YCoord n
  | none => .ap
  | some (i,j) => .c (.A i j)

/-- The paired coordinates b and B, in transposed order. -/
def base : Pair → YCoord n
  | none => .c .Bp
  | some (i,j) => .c (.B j i)

/-- The first projection labels distinct coordinates. -/
theorem pos_injective : Function.Injective (pos (n := n)) := by
  rintro (_ | ⟨i,j⟩) (_ | ⟨k,l⟩) <;> simp [pos]

/-- The second projection labels distinct coordinates. -/
theorem base_injective : Function.Injective (base (n := n)) := by
  rintro (_ | ⟨i,j⟩) (_ | ⟨k,l⟩) <;> simp [base, and_comm]

/-- Each coordinate belongs to exactly one of the two blocks. -/
theorem pos_ne_base (i j : Pair) : pos i ≠ base j := by
  rcases i with _ | ⟨p,q⟩ <;> rcases j with _ | ⟨_,_⟩ <;> simp [pos, base]

/-- The sum over the ambient coordinates splits into the two parts of the pairing. -/
theorem sum_pairs {S : Type} [AddCommMonoid S] (u : YCoord n → S) :
    ∑ i, u i = ∑ i : Pair, (u (pos i) + u (base i)) := by
  let e : (Pair ⊕ Pair) ≃ YCoord n := {
    toFun := Sum.elim pos base
    invFun := fun
      | .ap => .inl none
      | .c .Bp => .inr none
      | .c (.A i j) => .inl (some (i,j))
      | .c (.B j i) => .inr (some (i,j))
    left_inv := by rintro ((_ | ⟨_,_⟩) | (_ | ⟨_,_⟩)) <;> rfl
    right_inv := by rintro (_ | (_ | _ | _)) <;> rfl }
  rw [← e.sum_comp u, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rfl

/-- Polynomial chain rule for a one-parameter substitution over a complex
algebra. The argument also applies to the universal quotient ring. -/
theorem derivative_substitution {σ D : Type} [Fintype σ] [CommRing D] [Algebra ℂ D]
    (g : σ → Polynomial D) (f : MvPolynomial σ ℂ) :
    Polynomial.derivative (aeval g f) =
      ∑ s, aeval g (pderiv s f) * Polynomial.derivative (g s) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, Polynomial.algebraMap_apply, Polynomial.derivative_C]
    simp
  | add p q hp hq =>
    rw [map_add, Polynomial.derivative_add, hp, hq, ← Finset.sum_add_distrib]
    simp only [map_add, add_mul]
  | mul_X p s hp =>
    rw [map_mul, aeval_X, Polynomial.derivative_mul, hp, Finset.sum_mul]
    have h (r) : aeval g (pderiv r (p * X s)) * Polynomial.derivative (g r) =
        aeval g (pderiv r p) * Polynomial.derivative (g r) * g s +
          (if r = s then aeval g p * Polynomial.derivative (g s) else 0) := by
      rw [pderiv_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases hrs : r = s
      · subst r
        simp only [pderiv_X_self, map_one, if_true]
        ring
      · simp only [pderiv_X_of_ne (Ne.symm hrs), if_neg hrs, map_zero]
        ring
    rw [Finset.sum_congr rfl fun r _ => h r, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp

/-- The value of a partial derivative at a complex point. -/
def grad (z : YCoord n → ℂ) (f : PolyY) (i : YCoord n) : ℂ := aeval z (pderiv i f)

/-- Evaluate the polynomial chain rule at a parameter value. -/
theorem derivative_at (x : YCoord n → Polynomial ℂ) (f : PolyY) (t : ℂ)
    {z : YCoord n → ℂ} (he : ∀ i, (x i).eval t = z i) :
    (Polynomial.derivative (aeval x f)).eval t =
      ∑ i, grad z f i * (Polynomial.derivative (x i)).eval t := by
  have h : (Polynomial.aeval t).comp (aeval (R := ℂ) x) = aeval (R := ℂ) z := by
    ext i
    simp [Polynomial.coe_aeval_eq_eval, he]
  rw [derivative_substitution, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.eval_mul, grad, ← h, AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval]

/-- A vanishing graph equation has zero derivative at parameter one along
a graph arc with no common parameter factor removed. -/
theorem graph_derivative {x : YCoord n → Polynomial ℂ} (hx : GraphArc 0 x)
    {z : YCoord n → ℂ} (he : ∀ i, (x i).eval 1 = z i) {f : PolyY} (hf : f ∈ Yideal n) :
    ∑ i : Pair, (grad z f (pos i) * (Polynomial.derivative (x (pos i))).eval 1 +
      grad z f (base i) * (Polynomial.derivative (x (base i))).eval 1) = 0 := by
  have h : aeval x f = 0 := by simpa using hx.vanish hf
  have hu := derivative_at x f 1 he
  rwa [h, map_zero, Polynomial.eval_zero, sum_pairs, eq_comm] at hu

/-- The second derivatives of det(B)/b multiplied by b. In particular,
the mixed derivatives involving b are the negatives of the A coordinates. -/
def hessian (z : YCoord n → ℂ) : Pair → Pair → ℂ
  | none, none => -2 * z .ap
  | none, some (i,j) | some (i,j), none => -z (.c (.A i j))
  | some (i,j), some (k,l) => grad z ((genericB n).adjugate i j) (.c (.B l k))

/-- The symmetry of the rescaled Hessian includes the pivot coordinate. -/
theorem hessian_symm (z : YCoord n → ℂ) (s t : Pair) :
    hessian z s t = hessian z t s := by
  rcases s with _ | ⟨i,j⟩ <;> rcases t with _ | ⟨k,l⟩ <;> try rfl
  simp only [hessian, grad, ← det_partial]
  rw [partial_comm]

/-- Vary b linearly, making B stationary to first order at parameter one.
The factor t(2−t) permits polynomial expressions even at t = 0. -/
def pivotArc (z : YCoord n → ℂ) (m : YCoord n) : Polynomial ℂ :=
  match m with
  | .ap => T ^ (n-2) * (2-T)^n * K (z m)
  | .c .Bp => T * K (z m)
  | .c (.A _ _) => T ^ (n-2) * (2-T)^(n-1) * K (z m)
  | .c (.B _ _) => T * (2-T) * K (z m)

/-- The pivot arc lies on the graph away from t = 0. -/
theorem pivotArc_graph (hn : 4 ≤ n) {z : YCoord n → ℂ} (hz : z ∈ Yset n) :
    GraphArc 0 (pivotArc z) := by
  intro t ht
  let y := fun m => t^0 * (pivotArc z m).eval t
  have hb : y (.c .Bp) = t * z (.c .Bp) := by simp [y, pivotArc]; exact mul_comm _ _
  have hy : y (.c .Bp) ≠ 0 := by rw [hb]; exact mul_ne_zero ht hz.1
  have hm : matBY y = (t * (2-t)) • matBY z := by ext i j; simp [y, matBY, pivotArc]
  change y ∈ Yset n
  refine ⟨hy, fun i j => ?_, ?_⟩
  · rw [eq_div_iff hy, hb, hm, adjugate_smul, Fintype.card_fin, Matrix.smul_apply,
      smul_eq_mul, ← (eq_div_iff hz.1).mp (hz.2.1 i j), mul_pow,
      show t^(n-1) = t^(n-2)*t by rw [← pow_succ, show n-2+1 = n-1 by omega]]
    simp [y, pivotArc]
    ring
  · rw [eq_div_iff (pow_ne_zero 2 hy), hb, hm, det_smul, Fintype.card_fin, ← mul_neg,
      ← (eq_div_iff (pow_ne_zero 2 hz.1)).mp hz.2.2, mul_pow, mul_pow,
      show t^n = t^(n-2)*t^2 by rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ n)]]
    simp [y, pivotArc]
    ring

/-- The pivot direction gives the first column of the Hessian. -/
theorem pivot_partial (hn : 4 ≤ n) {z : YCoord n → ℂ} (hz : z ∈ Yset n)
    {f : PolyY} (hf : f ∈ Yideal n) :
    (∑ i : Pair, grad z f (pos i) * hessian z i none) +
      grad z f (base none) * z (.c .Bp) = 0 := by
  have he (m : YCoord n) : (pivotArc z m).eval 1 = z m := by
    rcases m with _ | (_ | _ | _) <;> norm_num [pivotArc]
  have h := graph_derivative (pivotArc_graph hn hz) he hf
  have h1 (i : Pair) : (Polynomial.derivative (pivotArc z (pos i))).eval 1 =
      hessian z i none := by
    rcases i with _ | ⟨i,j⟩ <;>
      norm_num [pivotArc, pos, hessian, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Nat.cast_sub (show 2 ≤ n by omega),
        Nat.cast_sub (show 1 ≤ n by omega)]
    ring
  have h2 (i : Pair) : (Polynomial.derivative (pivotArc z (base i))).eval 1 =
      if i = none then z (.c .Bp) else 0 := by
    rcases i with _ | ⟨i,j⟩ <;> norm_num [pivotArc, base, Polynomial.derivative_mul]
    simp
  simpa only [h1, h2, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using h

/-- Vary one B coordinate at velocity b. -/
def shiftB (z : YCoord n → ℂ) (i j : Fin n) (m : YCoord n) : Polynomial ℂ :=
  K (z m) + (T - 1) * K (if m = .c (.B j i) then z (.c .Bp) else 0)

/-- The shifted coordinates agree with z at parameter one. -/
theorem shiftB_at_one (z : YCoord n → ℂ) (i j : Fin n) (m : YCoord n) :
    (shiftB z i j m).eval 1 = z m := by simp [shiftB]

/-- Evaluating a polynomial along the shift differentiates it in the
specified coordinate with velocity b. -/
theorem shiftB_derivative (z : YCoord n → ℂ) (i j : Fin n) (f : PolyY) :
    (Polynomial.derivative (aeval (shiftB z i j) f)).eval 1 =
      grad z f (.c (.B j i)) * z (.c .Bp) := by
  rw [derivative_at _ _ _ (shiftB_at_one z i j)]
  simp [shiftB, mul_ite]

/-- Recompute a and A after the linear change of B at fixed b. -/
def matrixArc (z : YCoord n → ℂ) (i j : Fin n) : YCoord n → Polynomial ℂ
  | .ap => -aeval (shiftB z i j) (genericB n).det * K ((z (.c .Bp)^2)⁻¹)
  | .c (.A k l) => aeval (shiftB z i j) ((genericB n).adjugate k l) * K ((z (.c .Bp))⁻¹)
  | m => shiftB z i j m

/-- Polynomial evaluation along a substitution can be performed one step
at a time, including at the pivot of the graph arc. -/
theorem eval_parameter (x : YCoord n → Polynomial ℂ) (t : ℂ) (f : PolyY) :
    (aeval x f).eval t = aeval (fun m => (x m).eval t) f := by
  have he : (Polynomial.aeval t).comp (aeval (R := ℂ) x) =
      aeval (R := ℂ) (fun m => (x m).eval t) := by
    ext m
    simp [Polynomial.coe_aeval_eq_eval]
  rw [← he, AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval]

/-- The matrix arc lies on the graph for every parameter value. -/
theorem matrixArc_graph {z : YCoord n → ℂ} (hz : z ∈ Yset n) (i j : Fin n) :
    GraphArc 0 (matrixArc z i j) := by
  intro t _
  let w := fun m => t ^ 0 * (matrixArc z i j m).eval t
  have hb : w (.c .Bp) = z (.c .Bp) := by simp [w, matrixArc, shiftB]
  have he : matBY w = matBY (fun m => (shiftB z i j m).eval t) := by
    ext p q
    simp [w, matrixArc, matBY]
  change w ∈ Yset n
  refine ⟨by rw [hb]; exact hz.1, fun k l => ?_, ?_⟩
  · rw [hb, he]
    simp only [w, matrixArc, pow_zero, one_mul, Polynomial.eval_mul, Polynomial.eval_C,
      eval_parameter, eval_adj, div_eq_mul_inv]
  · rw [hb, he]
    simp only [w, matrixArc, pow_zero, one_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_neg, eval_parameter, eval_det, div_eq_mul_inv]

/-- Derivatives along a B coordinate give the other columns of the Hessian. -/
theorem matrix_partial {z : YCoord n → ℂ} (hz : z ∈ Yset n) {f : PolyY}
    (hf : f ∈ Yideal n) (i j : Fin n) :
    (∑ s : Pair, grad z f (pos s) * hessian z s (some (i,j))) +
      grad z f (base (some (i,j))) * z (.c .Bp) = 0 := by
  have hb := hz.1
  have he (m : YCoord n) : (matrixArc z i j m).eval 1 = z m := by
    rcases m with _ | (⟨k,l⟩ | ⟨k,l⟩ | _)
    · simp only [matrixArc, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
        eval_parameter, shiftB_at_one, eval_det, hz.2.2, div_eq_mul_inv]
    · simp only [matrixArc, Polynomial.eval_mul, Polynomial.eval_C, eval_parameter, shiftB_at_one,
        eval_adj, hz.2.1, div_eq_mul_inv]
    · exact shiftB_at_one _ _ _ _
    · exact shiftB_at_one _ _ _ _
  have h := graph_derivative (matrixArc_graph hz i j) he hf
  have h1 (s : Pair) : (Polynomial.derivative (matrixArc z i j (pos s))).eval 1 =
      hessian z s (some (i,j)) := by
    rcases s with _ | ⟨k,l⟩ <;>
      simp only [matrixArc, pos, hessian, Polynomial.derivative_mul, Polynomial.derivative_C,
        Polynomial.derivative_neg, mul_zero, add_zero, Polynomial.eval_mul, Polynomial.eval_neg,
        Polynomial.eval_C, shiftB_derivative]
    · rw [grad, det_partial, eval_adj, hz.2.1]
      field_simp
    · field_simp
  have h2 (s : Pair) : (Polynomial.derivative (matrixArc z i j (base s))).eval 1 =
      if s = some (i,j) then z (.c .Bp) else 0 := by
    rcases s with _ | ⟨k,l⟩ <;> simp [matrixArc, base, shiftB, and_comm]
  simpa only [h1, h2, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using h

/-- The constant Poisson bracket pairs a with b and Aᵢⱼ with Bⱼᵢ. -/
def bracket (f g : PolyY) : PolyY :=
  ∑ i : Pair, (pderiv (pos i) f * pderiv (base i) g - pderiv (base i) f * pderiv (pos i) g)

/-- On the graph the q derivatives of a vanishing polynomial are obtained
from its p derivatives by contraction with the negative Hessian. -/
theorem graph_gradient (hn : 4 ≤ n) {z : YCoord n → ℂ} (hz : z ∈ Yset n)
    {f : PolyY} (hf : f ∈ Yideal n) (s : Pair) :
    grad z f (base s) * z (.c .Bp) = -∑ i : Pair, grad z f (pos i) * hessian z i s := by
  apply eq_neg_of_add_eq_zero_right
  rcases s with _ | ⟨i,j⟩
  · exact pivot_partial hn hz hf
  · exact matrix_partial hz hf i j

/-- Contracting two differentials with the Hessian is symmetric. -/
private theorem contracted (z : YCoord n → ℂ) (f g : PolyY) :
    (∑ i : Pair, grad z f (pos i) * ∑ j : Pair, grad z g (pos j) * hessian z j i) =
      ∑ i : Pair, (∑ j : Pair, grad z f (pos j) * hessian z j i) * grad z g (pos i) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hessian_symm z i j]
  ring

/-- The bracket of two graph equations vanishes on the whole open graph.
This proves the Lagrangian identity needed for the shear argument. -/
theorem bracket_graph (hn : 4 ≤ n) {f g : PolyY} (hf : f ∈ Yideal n) (hg : g ∈ Yideal n) :
    bracket f g ∈ Yideal n := by
  apply mem_vanishingIdeal_iff.mpr
  intro z hz
  apply (mul_eq_zero.mp (show aeval z (bracket f g) * z (.c .Bp) = 0 from ?_)).resolve_right hz.1
  simp only [bracket, map_sum, map_sub, map_mul, Finset.sum_mul, sub_mul, ← grad.eq_def,
    Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  calc
    _ = -(∑ i : Pair, grad z f (pos i) * ∑ j : Pair, grad z g (pos j) * hessian z j i) := by
      simp only [mul_assoc, graph_gradient hn hz hg, mul_neg, Finset.sum_neg_distrib]
    _ = _ := by
      rw [contracted, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_right_comm (grad z f (base i)), graph_gradient hn hz hf, neg_mul]

end
end UnionCorr.StripCone
