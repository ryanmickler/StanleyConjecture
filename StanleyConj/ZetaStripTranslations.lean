import StanleyConj.ZetaStripFlow

/-!
# Translations of B by multiples of b

For §2 of `notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e, 12 December 2026), restrict
equations to the two linear components before differentiating. Modulo
the entries of A the derivative is divisible by ab. Multiplication by b
then puts it in the scheme ideal because bA and ab² belong to that ideal.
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


/-- Composition of a polynomial substitution with any further evaluation. -/
theorem compose_eval {D : Type} [CommRing D] [Algebra ℂ D] (z : YCoord n → D)
    (x : YCoord n → PolyY) (f : PolyY) :
    aeval z (aeval x f) = aeval (fun m => aeval z (x m)) f := by
  have h : (aeval (R := ℂ) z).comp (aeval x) = aeval (fun m => aeval z (x m)) := by
    ext m : 1
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
  exact AlgHom.congr_fun h f

/-- Scalar dilation acts by the d-th power on a homogeneous equation of degree d. -/
theorem dilate_eval {D : Type} [CommRing D] [Algebra ℂ D] (z : YCoord n → D)
    (r : D) {d : ℕ} {f : PolyY} (hd : f.IsHomogeneous d) :
    aeval (fun i => r * z i) f = r^d * aeval z f := by
  rw [f.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← StairTC.degree_eq_of_isHomogeneous hd (mem_support_iff.mp he)]
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  ring

/-- A cone point annihilates all tangent equations, including inhomogeneous ones. -/
theorem ConePoint.vanish {z : YCoord n → ℂ} (hz : ConePoint z) {f : PolyY} (hf : f ∈ I) :
    aeval z f = 0 := by
  rw [← sum_homogeneousComponent f, map_sum]
  exact Finset.sum_eq_zero fun d _ => hz (component_mem hf d) (homogeneousComponent_mem _ _)

/-- The first component at a nonzero b is obtained by dilation. -/
theorem first_point (hn : 4 ≤ n) (B : Mat) {b : ℂ} (hb : b ≠ 0) :
    ConePoint (point 0 0 B b) := by
  intro d f hf hd
  have he : point 0 0 B b = fun i => b * point 0 0 (b⁻¹ • B) 1 i := by
    funext m
    rcases m with _ | (_ | _ | _) <;> simp [point, hb]
  rw [he, dilate_eval _ _ hd, first_component hn _ hf hd, mul_zero]

/-- The second component at nonzero a and invertible B is the low part of a graph point. -/
theorem second_point (hn : 4 ≤ n) {B : Mat} (hB : B.det ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    ConePoint (point a 0 B 0) := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (-B.det / a) (n := 2) (by decide)
  have h : b ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hb
    exact div_ne_zero (neg_ne_zero.mpr hB) ha hb.symm
  have he : -B.det / b^2 = a := by rw [hb]; field_simp
  have hz := lowPoint_mem hn (graph_mem B h)
  rw [he] at hz
  exact hz

/-- Keep B, set A to zero and replace the two pivots by the indicated polynomials. -/
def restrictPivots (a b : PolyY) : YCoord n → PolyY
  | .ap => a
  | .c .Bp => b
  | .c (.A _ _) => 0
  | .c (.B j i) => X (.c (.B j i))

/-- The restriction to the first linear component vanishes as a polynomial. -/
theorem restrict_first (hn : 4 ≤ n) {f : PolyY} (hf : f ∈ I) :
    aeval (restrictPivots 0 (X (.c .Bp))) f = 0 := by
  apply (mul_eq_zero.mp (show X (.c .Bp) * aeval (restrictPivots 0 (X (.c .Bp))) f = 0 from
    MvPolynomial.funext fun z => ?_)).resolve_left (X_ne_zero _)
  simp only [← aeval_eq_eval, map_zero, map_mul, aeval_X, compose_eval]
  by_cases h : z (.c .Bp) = 0
  · rw [h, zero_mul]
  have he : (fun m => aeval z (restrictPivots 0 (X (.c .Bp) : PolyY) m)) =
      point 0 0 (matBY z) (z (.c .Bp)) := by
    funext m
    rcases m with _ | (_ | _ | _) <;> simp [restrictPivots, point, matBY]
  rw [he, (first_point hn _ h).vanish hf, mul_zero]

/-- The restriction to the second component vanishes identically by cancellation
of the nonzero polynomial a det(B). -/
theorem restrict_second (hn : 4 ≤ n) {f : PolyY} (hf : f ∈ I) :
    aeval (restrictPivots (X .ap) 0) f = 0 := by
  have hd : (genericB n).det ≠ 0 := by
    intro h
    have he := eval_det (point 0 0 (1 : Mat) 1)
    rw [h, map_zero] at he
    exact one_ne_zero (det_one.symm.trans he.symm)
  apply (mul_eq_zero.mp (show X .ap * (genericB n).det * aeval (restrictPivots (X .ap) 0) f = 0 from
    MvPolynomial.funext fun z => ?_)).resolve_left (mul_ne_zero (X_ne_zero _) hd)
  simp only [← aeval_eq_eval, map_zero, map_mul, aeval_X, compose_eval, eval_det]
  by_cases h : z .ap * (matBY z).det = 0
  · rw [h, zero_mul]
  have he : (fun m => aeval z (restrictPivots (X .ap : PolyY) 0 m)) =
      point (z .ap) 0 (matBY z) 0 := by
    funext m
    rcases m with _ | (_ | _ | _) <;> simp [restrictPivots, point, matBY]
  obtain ⟨ha,hB⟩ := mul_ne_zero_iff.mp h
  rw [he, (second_point hn hB ha).vanish hf, mul_zero]

/-- Differentiation in a B coordinate commutes with a restriction that fixes
the B coordinates and is constant in B on the other coordinates. -/
theorem restrict_deriv (j i : Fin n) (x : YCoord n → PolyY)
    (hx : ∀ m, pderiv (.c (.B j i)) (x m) = aeval x (pderiv (.c (.B j i)) (X m : PolyY)))
    (f : PolyY) :
    pderiv (.c (.B j i)) (aeval x f) = aeval x (pderiv (.c (.B j i)) f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [algebraMap_eq]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f m hf =>
    rw [map_mul, aeval_X, pderiv_mul, hf, hx, pderiv_mul, map_add, map_mul, map_mul, aeval_X]

/-- Divisibility of coordinate differences implies divisibility of the
difference of the two substitutions. -/
private theorem substitution_dvd (x y : YCoord n → PolyY) (p : PolyY)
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

/-- After multiplication by b, setting A to zero has no effect modulo the tangent ideal. -/
private theorem remove_A (hn : 4 ≤ n) (g : PolyY) :
    X (.c .Bp) * (g - aeval (restrictPivots (X .ap) (X (.c .Bp))) g) ∈ I := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [algebraMap_eq]
  | add f g hf hg =>
    rw [map_add, add_sub_add_comm, mul_add]
    exact (I).add_mem hf hg
  | mul_X f m hf =>
    let x : YCoord n → PolyY := restrictPivots (X .ap) (X (.c .Bp))
    have he : X (.c .Bp) * (X m - x m) ∈ I := by
      rcases m with _ | (_ | ⟨i,j⟩ | ⟨i,j⟩) <;> simp [x, restrictPivots, bA_mem hn]
    rw [map_mul, aeval_X]
    convert (I).add_mem ((I).mul_mem_right (X m) hf) ((I).mul_mem_left (aeval x f) he) using 1
    dsimp [x]
    ring

/-- An equation vanishing on both linear components is killed by b in the
scheme quotient, using ab² = 0 after A has been removed. -/
theorem b_mul_mem (hn : 4 ≤ n) {g : PolyY}
    (h₁ : aeval (restrictPivots 0 (X (.c .Bp))) g = 0)
    (h₂ : aeval (restrictPivots (X .ap) 0) g = 0) : X (.c .Bp) * g ∈ I := by
  let x : YCoord n → PolyY := restrictPivots (X .ap) (X (.c .Bp))
  have h : X .ap ∣ aeval x g := by
    have he := substitution_dvd x (restrictPivots 0 (X (.c .Bp))) (X .ap)
      (fun m => by rcases m with _ | (_ | _ | _) <;> simp [x, restrictPivots]) g
    rwa [h₁, sub_zero] at he
  obtain ⟨r, hr⟩ := h
  have he (a b : PolyY) :
      aeval (restrictPivots a b) (aeval x g) = aeval (restrictPivots a b) g := by
    rw [compose_eval]
    apply congrArg (fun u : YCoord n → PolyY => aeval u g)
    funext m
    rcases m with _ | (_ | _ | _) <;> simp [x, restrictPivots]
  have hxr : aeval x g = X .ap * aeval x r := by
    conv_lhs => rw [← he (X .ap) (X (.c .Bp))]
    rw [hr, map_mul, aeval_X]
    rfl
  have h0 := he (X .ap) 0
  rw [hr, map_mul, aeval_X, h₂] at h0
  have hbr := substitution_dvd x (restrictPivots (X .ap) 0) (X (.c .Bp))
    (fun m => by rcases m with _ | (_ | _ | _) <;> simp [x, restrictPivots]) r
  rw [(mul_eq_zero.mp h0).resolve_left (X_ne_zero _), sub_zero] at hbr
  obtain ⟨s, hs⟩ := hbr
  have hfull : X (.c .Bp) * aeval x g ∈ I := by
    rw [hxr, hs, show X (.c .Bp) * (X .ap * (X (.c .Bp) * s)) = X .ap * X (.c .Bp)^2 * s by ring]
    exact (I).mul_mem_right _ (ab_sq_mem hn)
  have hdiff := remove_A hn g
  rw [mul_sub] at hdiff
  have hsum := (I).add_mem hdiff hfull
  rwa [sub_add_cancel] at hsum

/-- The infinitesimal translation of B by b in any matrix direction preserves I. -/
theorem b_pderiv_mem (hn : 4 ≤ n) (j i : Fin n) {f : PolyY} (hf : f ∈ I) :
    X (.c .Bp) * pderiv (.c (.B j i)) f ∈ I := by
  apply b_mul_mem hn
  · rw [← restrict_deriv, restrict_first hn hf, map_zero]
    intro m
    rcases m with _ | (_ | _ | _) <;> simp [restrictPivots, pderiv_X, Pi.single_apply, apply_ite]
  · rw [← restrict_deriv, restrict_second hn hf, map_zero]
    intro m
    rcases m with _ | (_ | _ | _) <;> simp [restrictPivots, pderiv_X, Pi.single_apply, apply_ite]

end
end UnionCorr.StripCone
