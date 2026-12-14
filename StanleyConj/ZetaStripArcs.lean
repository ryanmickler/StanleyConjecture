import StanleyConj.ZetaGeometricWeyl
import StanleyConj.UnionTCFiltration

/-!
# Tests for the scheme tangent cone of the hook matrix model

We use the coordinates of `UnionCorr.Yset`. The two signs of the graph parameter
give a polynomial version of the dual number test in §1 of
`notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e, 12 December 2026). After extracting the ordinary
degree, subtracting the two substitutions cancels every term independent
of the high weight variables. This detects the product of the pivots.
-/

open MvPolynomial Geo Matrix
namespace UnionCorr.StripCone
noncomputable section
variable {n : ℕ}

local notation "T" => (Polynomial.X : Polynomial ℂ)
local notation "K" => (Polynomial.C : ℂ →+* Polynomial ℂ)
local notation "PolyY" => MvPolynomial (YCoord n) ℂ
local notation "I" => tangentConeIdeal (Yideal n)

/-- A polynomial arc whose product with the parameter to power k belongs to
the open graph away from zero. -/
def GraphArc (k : ℕ) (x : YCoord n → Polynomial ℂ) : Prop :=
  ∀ t : ℂ, t ≠ 0 → (fun i => t ^ k * (x i).eval t) ∈ Yset n

/-- Evaluating a graph equation along the undivided arc gives the zero polynomial. -/
theorem GraphArc.vanish {k : ℕ} {x : YCoord n → Polynomial ℂ} (hx : GraphArc k x)
    {f : PolyY} (hf : f ∈ Yideal n) : aeval (fun i => T ^ k * x i) f = 0 := by
  let g := aeval (fun i => T ^ k * x i) f
  suffices T * g = 0 from (mul_eq_zero.mp this).resolve_left Polynomial.X_ne_zero
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_zero]
  by_cases ht : t = 0
  · simp [ht]
  have h : (Polynomial.aeval t).comp (aeval (R := ℂ) (fun i => T ^ k * x i)) =
      aeval (R := ℂ) (fun i => t ^ k * (x i).eval t) := by
    ext i
    simp [Polynomial.coe_aeval_eq_eval]
  have h0 := mem_vanishingIdeal_iff.mp hf _ (hx t ht)
  rw [← h, AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at h0
  exact mul_eq_zero_of_right _ h0

/-- The factor of a monomial under a common dilation is determined by its degree. -/
private theorem scale_monomial (x : YCoord n → Polynomial ℂ) (k : ℕ)
    (d : YCoord n →₀ ℕ) (c : ℂ) :
    aeval (fun i => T ^ k * x i) (monomial d c) =
      T ^ (k * d.degree) * aeval x (monomial d c) := by
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← pow_mul, Finsupp.degree_apply, Finset.mul_sum]
  ring

/-- Once the common power of a dilation is removed, the next terms have
an extra factor of the dilation parameter. -/
private theorem arc_remainder {d k : ℕ} {f : PolyY} (hf : f ∈ degGe d)
    (x : YCoord n → Polynomial ℂ) :
    aeval (fun i => T ^ k * x i) f =
      T ^ (k*d) * (aeval x (homogeneousComponent d f) +
        T ^ k * ∑ e ∈ f.support, if e.degree = d then 0 else
          T ^ (k*(e.degree - (d+1))) * aeval x (monomial e (coeff e f))) := by
  conv_lhs => rw [f.as_sum]
  rw [show homogeneousComponent d f = ∑ e ∈ f.support,
      homogeneousComponent d (monomial e (coeff e f)) by rw [← map_sum, ← f.as_sum]]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  rw [scale_monomial, homogeneousComponent_of_mem (isHomogeneous_monomial _ rfl)]
  have hd : d ≤ e.degree := hf e he
  by_cases h : e.degree = d
  · subst d; simp
  simp only [if_neg h, if_neg (Ne.symm h)]
  rw [map_zero, zero_add, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  congr 2
  rw [← Nat.mul_succ, ← Nat.left_distrib]
  congr 1
  omega

/-- Differences of evaluations are divisible by every common divisor of the
differences of the substituted variables. -/
private theorem eval_sub_dvd (x y : YCoord n → Polynomial ℂ) (p : Polynomial ℂ)
    (h : ∀ i, p ∣ x i - y i) (f : PolyY) : p ∣ aeval x f - aeval y f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f i hf =>
    simp only [map_mul, aeval_X]
    rw [show aeval x f * x i - aeval y f * y i =
      (aeval x f - aeval y f) * x i + aeval y f * (x i - y i) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right (h i) _)

/-- If two divided graph arcs agree modulo p, the evaluations of a
homogeneous tangent equation agree modulo the product of p with the removed
power of the parameter. -/
theorem arc_difference {k d : ℕ} {x y : YCoord n → Polynomial ℂ}
    (hx : GraphArc k x) (hy : GraphArc k y) {p : Polynomial ℂ}
    (h : ∀ i, p ∣ x i - y i) {f : PolyY} (hf : f ∈ I) (hd : f.IsHomogeneous d) :
    T ^ k * p ∣ aeval x f - aeval y f := by
  obtain ⟨g, hg, hg', he⟩ := (StairTC.mem_tangentConeIdeal_iff _ _).mp hf d
  rw [homogeneousComponent_of_mem hd, if_pos rfl] at he
  have hzero (z : YCoord n → Polynomial ℂ) (hz : GraphArc k z) :
      aeval z f = -(T ^ k * ∑ e ∈ g.support, if e.degree = d then 0 else
        T ^ (k*(e.degree - (d+1))) * aeval z (monomial e (coeff e g))) := by
    have he' := arc_remainder (k := k) hg' z
    rw [hz.vanish hg, he, eq_comm, mul_eq_zero] at he'
    exact eq_neg_of_add_eq_zero_left (he'.resolve_left (pow_ne_zero _ Polynomial.X_ne_zero))
  rw [hzero x hx, hzero y hy, neg_sub_neg, ← mul_sub, ← Finset.sum_sub_distrib]
  apply mul_dvd_mul_left
  apply Finset.dvd_sum
  intro e _
  split
  · simp
  · rw [← mul_sub]
    exact dvd_mul_of_dvd_right (eval_sub_dvd y x _ (fun i => (dvd_neg.mp (by rw [neg_sub]; exact h i))) _) _

/-- Every homogeneous equation of the cone vanishes at the special point of
a divided graph arc of positive order. -/
theorem GraphArc.specialize {k d : ℕ} {x : YCoord n → Polynomial ℂ}
    (hx : GraphArc k x) (hk : 0 < k) {f : PolyY} (hf : f ∈ I) (hd : f.IsHomogeneous d) :
    aeval (fun i => (x i).eval 0) f = 0 := by
  obtain ⟨g, hg, hg', he⟩ := (StairTC.mem_tangentConeIdeal_iff _ _).mp hf d
  rw [homogeneousComponent_of_mem hd, if_pos rfl] at he
  have h := arc_remainder (k := k) hg' x
  rw [hx.vanish hg, he, eq_comm, mul_eq_zero] at h
  have h0 := congrArg (Polynomial.eval 0) (h.resolve_left (pow_ne_zero _ Polynomial.X_ne_zero))
  have e : aeval (R := ℂ) (fun i => (x i).eval 0) = (Polynomial.aeval (0 : ℂ)).comp (aeval x) := by
    ext i
    simp [Polynomial.coe_aeval_eq_eval]
  rw [e, AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval]
  simpa [zero_pow hk.ne'] using h0

/-- The matrix and scalar components of a point, with B indexed in its own order. -/
def point (a : ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) (b : ℂ) : YCoord n → ℂ
  | .ap => a
  | .c (.A i j) => A i j
  | .c (.B j i) => B j i
  | .c .Bp => b

/-- Scale A and b by r while leaving B and a fixed. -/
def highScale (r : Polynomial ℂ) (z : YCoord n → ℂ) (i : YCoord n) : Polynomial ℂ :=
  match i with
  | .ap | .c (.B _ _) => K (z i)
  | .c .Bp | .c (.A _ _) => r * K (z i)

/-- The weight two coordinates are B and a. The weight n−1 coordinates are
A and b. Both signs of the latter give arcs on the graph. -/
theorem highScale_arc (hn : 4 ≤ n) {z : YCoord n → ℂ} (hz : z ∈ Yset n)
    (s : ℂ) (hs : s ^ 2 = 1) : GraphArc 2 (highScale (T ^ (n-3) * K s) z) := by
  intro t ht
  have hs' : s ≠ 0 := by rintro rfl; simp at hs
  let w := fun i => t ^ 2 * (highScale (T ^ (n-3) * K s) z i).eval t
  have hB : matBY w = t ^ 2 • matBY z := by
    ext j i
    simp [w, matBY, highScale]
  have hb : w (.c .Bp) = t ^ (n-1) * s * z (.c .Bp) := by
    simp only [w, highScale, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, ← mul_assoc, ← pow_add, show 2 + (n-3) = n-1 by omega]
  have hb' : w (.c .Bp) ≠ 0 := by rw [hb]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht) hs') hz.1
  refine ⟨hb', fun i j => (eq_div_iff hb').mpr ?_, (eq_div_iff (pow_ne_zero 2 hb')).mpr ?_⟩
  · have ha : w (.c (.A i j)) = t ^ (n-1) * s * z (.c (.A i j)) := by
      simp only [w, highScale, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, ← mul_assoc, ← pow_add, show 2 + (n-3) = n-1 by omega]
    change w (.c (.A i j)) * w (.c .Bp) = (matBY w).adjugate i j
    rw [ha, hb, hB, adjugate_smul, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul,
      ← (eq_div_iff hz.1).mp (hz.2.1 i j), ← pow_mul, mul_comm 2 (n-1), pow_mul]
    linear_combination (t ^ (n-1)) ^ 2 * z (.c (.A i j)) * z (.c .Bp) * hs
  · have ha : w .ap = t ^ 2 * z .ap := by simp [w, highScale]
    change w .ap * w (.c .Bp) ^ 2 = -(matBY w).det
    rw [ha, hb, hB, det_smul, Fintype.card_fin, mul_pow, mul_pow, hs, mul_one,
      ← pow_mul, ← pow_mul, ← mul_neg,
      ← (eq_div_iff (pow_ne_zero 2 hz.1)).mp hz.2.2]
    rw [show 2*n = 2 + (n-1)*2 by omega, pow_add]
    ring

/-- A homogeneous tangent equation linear in the high coordinates already
vanishes on the graph. The two arcs separate this term from higher ordinary
degrees even when n is odd. -/
theorem mixed_vanish (hn : 4 ≤ n) {d : ℕ} {f : PolyY} (hf : f ∈ I)
    (hd : f.IsHomogeneous d) {z : YCoord n → ℂ} (hz : z ∈ Yset n)
    (hm : ∀ r, aeval (highScale r z) f = r * K (aeval z f)) : aeval z f = 0 := by
  have h := arc_difference (highScale_arc hn hz 1 (by norm_num))
    (highScale_arc hn hz (-1) (by norm_num)) (p := T ^ (n-3)) (by
      intro i
      cases i with
      | ap => simp [highScale]
      | c i => cases i <;> simp only [highScale] <;>
          first | exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
                    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) | simp) hf hd
  rw [hm, hm, mul_comm (T ^ 2), mul_assoc, mul_assoc, ← mul_sub,
    mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)] at h
  have hc := Polynomial.X_pow_dvd_iff.mp h 0 (by decide)
  rw [Polynomial.coeff_zero_eq_eval_zero] at hc
  simpa using hc

/-- The high weight block consists of A and b. -/
def High : YCoord n → Prop
  | .c .Bp | .c (.A _ _) => True
  | _ => False

/-- A high coordinate has degree one in the high scaling. -/
theorem highScale_high {m : YCoord n} (hm : High m) (z : YCoord n → ℂ) (r : Polynomial ℂ) :
    highScale r z m = r * K (z m) := by
  cases m with
  | ap => contradiction
  | c m => cases m <;> first | rfl | contradiction

/-- A low coordinate has degree zero in the high scaling. -/
theorem highScale_low {m : YCoord n} (hm : ¬ High m) (z : YCoord n → ℂ) (r : Polynomial ℂ) :
    highScale r z m = K (z m) := by
  cases m with
  | ap => rfl
  | c m => cases m <;> first | rfl | exact (hm trivial).elim

/-- The graph point with b = 1 and B equal to a permutation matrix.
Its two matrix blocks have the same support after transposing B. -/
def matching (s : Equiv.Perm (Fin n)) : YCoord n → ℂ :=
  point (-(WeylInv.permMat s⁻¹).det) (WeylInv.permMat s⁻¹).adjugate (WeylInv.permMat s⁻¹) 1

/-- A matching is a point of the open graph. -/
theorem matching_mem (s : Equiv.Perm (Fin n)) : matching s ∈ Yset n := by
  have h : matBY (matching s) = WeylInv.permMat s⁻¹ := rfl
  refine ⟨one_ne_zero, fun i j => ?_, ?_⟩ <;> rw [h] <;> simp [matching, point]

/-- The A support of a matching is the graph of its permutation. -/
theorem matching_A (s : Equiv.Perm (Fin n)) (i j : Fin n) :
    matching s (.c (.A i j)) ≠ 0 ↔ s i = j := by
  have h := (WeylInv.isUnit_det_permMat s⁻¹).ne_zero
  change (WeylInv.permMat s⁻¹).adjugate i j ≠ 0 ↔ _
  rw [Zeta.Group.adjugate_eq_det_smul_inv _ h, WeylInv.permMat_inv_inv,
    Matrix.smul_apply, smul_eq_mul]
  simp [Ne.symm h, show WeylInv.permMat s i j = if j = s i then 1 else 0 from rfl, eq_comm]

/-- The transposed B support of a matching is the same graph. -/
theorem matching_B (s : Equiv.Perm (Fin n)) (i j : Fin n) :
    matching s (.c (.B j i)) ≠ 0 ↔ s i = j := by
  change (if i = s.symm j then (1 : ℂ) else 0) ≠ 0 ↔ _
  simp [Equiv.eq_symm_apply]

/-- None of the coordinate variables vanishes identically on the graph. -/
theorem X_not_mem_Yideal (m : YCoord n) : (X m : PolyY) ∉ Yideal n := by
  intro h
  have h0 (s : Equiv.Perm (Fin n)) : matching s m = 0 := by
    simpa using mem_vanishingIdeal_iff.mp h _ (matching_mem s)
  cases m with
  | ap =>
    have he := h0 1
    exact (neg_ne_zero.mpr (WeylInv.isUnit_det_permMat _).ne_zero) he
  | c m =>
    cases m with
    | Bp => exact one_ne_zero (h0 1)
    | A i j => exact ((matching_A (Equiv.swap i j) i j).mpr (Equiv.swap_apply_left _ _)) (h0 _)
    | B j i => exact ((matching_B (Equiv.swap i j) i j).mpr (Equiv.swap_apply_left _ _)) (h0 _)

/-- A quadratic monomial involving a low coordinate cannot vanish on the
scheme tangent cone. In particular this applies to the pivot product ab. -/
theorem high_of_mul_mem (hn : 4 ≤ n) {m l : YCoord n}
    (h : X m * X l ∈ I) : High m := by
  by_contra hm
  have hp : (Yideal n).IsPrime := by
    rw [StairTC.YnFacts.Yideal_eq_ker]
    exact RingHom.ker_isPrime _
  apply (hp.mem_or_mem (show X m * X l ∈ Yideal n from ?_)).elim
    (X_not_mem_Yideal _) (X_not_mem_Yideal _)
  apply mem_vanishingIdeal_iff.mpr
  intro z hz
  have hd := (isHomogeneous_X ℂ m).mul (isHomogeneous_X ℂ l)
  by_cases hl : High l
  · apply mixed_vanish hn h hd hz
    intro r
    simp only [map_mul, aeval_X, highScale_low hm, highScale_high hl]
    ring
  · have h0 := (highScale_arc hn hz 1 (by norm_num)).specialize (by decide) h hd
    simp only [map_mul, aeval_X, highScale_low hm, highScale_low hl, Polynomial.eval_C] at h0
    simpa only [map_mul, aeval_X] using h0

/-- The pivot product is nonzero in the scheme tangent ring for n ≥ 4. -/
theorem pivot_product_not_mem (hn : 4 ≤ n) : X YCoord.ap * X (.c .Bp) ∉ I :=
  fun h => high_of_mul_mem hn h

/-- The linear component with a and A zero, restricted to b = 1, tests
all homogeneous equations of the scheme cone. -/
theorem first_component (hn : 4 ≤ n) (B : Matrix (Fin n) (Fin n) ℂ)
    {d : ℕ} {f : PolyY} (hf : f ∈ I) (hd : f.IsHomogeneous d) :
    aeval (point 0 0 B 1) f = 0 := by
  let x : YCoord n → Polynomial ℂ
    | .ap => T ^ (n-3) * K (-B.det)
    | .c (.A i j) => T ^ (n-3) * K (B.adjugate i j)
    | .c (.B j i) => K (B j i)
    | .c .Bp => 1
  have h : GraphArc 1 x := by
    intro t ht
    let w := fun i => t ^ 1 * (x i).eval t
    have hB : matBY w = t • B := by ext j i; simp [w, matBY, x]
    have hb : w (.c .Bp) = t := by simp [w, x]
    change w ∈ Yset n
    refine ⟨by rwa [hb], fun i j => ?_, ?_⟩
    · rw [hB, hb, eq_div_iff ht, adjugate_smul, Fintype.card_fin, Matrix.smul_apply,
        smul_eq_mul, show n-1 = 1+(n-3)+1 by omega, pow_add, pow_add]
      simp [w, x]
      ring
    · rw [hB, hb, eq_div_iff (pow_ne_zero 2 ht), det_smul, Fintype.card_fin,
        show t ^ n = t ^ (1+(n-3)+2) by congr 1; omega, pow_add, pow_add]
      simp [w, x]
      ring
  have he : (fun i => (x i).eval 0) = point 0 0 B 1 := by
    funext i
    cases i with
    | ap => simp [x, point, zero_pow (show n-3 ≠ 0 by omega)]
    | c i => cases i <;> simp [x, point, zero_pow (show n-3 ≠ 0 by omega)]
  rw [← he]
  exact h.specialize (by decide) hf hd

end
end UnionCorr.StripCone
