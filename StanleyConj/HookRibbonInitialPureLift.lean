import StanleyConj.HookRibbonInitialDistanceClosure

/-!
# Explicit family relations agreeing with pure restrictions to first order

Codex, *Exact prefix and circular counts*, §5 at `prefix_count.md` at
`6ea539c` (unpublished). Opposite physical diagonal conjugations leave
each chosen line unchanged and multiply every other entry by a positive
even power of the parameter. This realizes both sets of triangular
equations modulo the parameter squared.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo MvPolynomial

variable {p a b : ℕ} {pos : Bool}

/-- After the conjugation an entry has exponent zero on the
chosen line and twice its absolute length on the other line. -/
def purePower (pos : Bool) (c : NCoord p) :=
  if sitePos (coordSite c) = pos then 0 else 2 * arrowLength c

/-- The exponent calculation in physical source and target positions. -/
theorem purePower_add (pos : Bool) (c : NCoord p) :
    purePower pos c + (orientedEnds pos c).2 = (orientedEnds pos c).1 + arrowLength c := by
  have he := arrowEnds_sub c
  cases pos <;> cases hs : sitePos (coordSite c) <;>
    simp [purePower,orientedEnds,signedStep,hs] at he ⊢ <;> omega

/-- Conjugating the unscaled point by the inverse displacement
puts the regular triangular specialization in Z off the origin. -/
theorem purePower_mem_Zset (pos : Bool) {x : Option (NCoord (a+b+1)) → ℂ}
    (hx : x ∈ puncturedFamily arrowLength (Zset a b)) :
    (fun c => x none ^ purePower pos c * x (some c)) ∈ Zset a b := by
  let u := Units.mk0 (x none) hx.1
  let v (j : ℕ) := if pos then (u^j)⁻¹ else u^j
  convert vertexScale_mem v hx.2 using 1
  funext c
  have he : v (arrowEnds c).2 / v (arrowEnds c).1 =
      u ^ (orientedEnds pos c).1 / u ^ (orientedEnds pos c).2 := by
    cases pos <;> simp [v,orientedEnds,div_eq_mul_inv,mul_comm]
  have hu : u ^ purePower pos c = (u ^ (orientedEnds pos c).1 / u ^ (orientedEnds pos c).2) *
      u ^ arrowLength c := by
    rw [div_mul_eq_mul_div,eq_div_iff_mul_eq',← pow_add,purePower_add,pow_add]
  have hh := congrArg Units.val hu
  rw [Units.val_pow_eq_pow_val,Units.val_mul,Units.val_pow_eq_pow_val] at hh
  rw [vertexScale,he]
  change _ = _ * (x none ^ arrowLength c * x (some c))
  rw [← mul_assoc]
  exact congrArg (· * x (some c)) hh

/-- Substitution into the polynomial family after diagonal conjugation. -/
def pureLift (p : ℕ) (pos : Bool) :
    MvPolynomial (NCoord p) ℂ →ₐ[ℂ] MvPolynomial (Option (NCoord p)) ℂ :=
  aeval fun c => X none ^ purePower pos c * X (some c)

/-- Every original relation gives a polynomial equation on the
punctured family by either of the two conjugations. -/
theorem pureLift_mem (pos : Bool) {f : MvPolynomial (NCoord (a+b+1)) ℂ}
    (hf : f ∈ Zideal a b) :
    pureLift _ pos f ∈ vanishingIdeal ℂ (puncturedFamily arrowLength (Zset a b)) := by
  apply mem_vanishingIdeal_iff.mpr
  intro x hx
  rw [pureLift,comp_aeval_apply]
  simp only [_root_.map_mul,map_pow,aeval_X]
  exact mem_vanishingIdeal_iff.mp hf _ (purePower_mem_Zset pos hx)

/-- Every variable agrees with its triangular restriction modulo t². -/
theorem pureLift_X_dvd (pos : Bool) (c : NCoord p) :
    X none ^ 2 ∣ pureLift _ pos (X c) - rename some (pureRestriction _ pos (X c)) := by
  rw [pureLift,pureRestriction,aeval_X,aeval_X]
  by_cases h : sitePos (coordSite c) = pos
  · simp [h,purePower]
  · simp only [purePower,ite_eq_right h,map_zero,sub_zero]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by have := arrowLength_pos c; omega)) _

/-- The full lifted equation and the pure restriction agree to
first order in the parameter, before evaluating any matrix entry. -/
theorem pureLift_dvd (pos : Bool) (f : MvPolynomial (NCoord p) ℂ) :
    X none ^ 2 ∣ pureLift _ pos f - rename some (pureRestriction _ pos f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pureLift,pureRestriction]
  | add f g hf hg =>
    rw [map_add,map_add,map_add,add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f c hf =>
    rw [_root_.map_mul,_root_.map_mul,_root_.map_mul]
    have h := dvd_add (dvd_mul_of_dvd_left hf (pureLift _ pos (X c)))
      (dvd_mul_of_dvd_right (pureLift_X_dvd pos c) (rename some (pureRestriction _ pos f)))
    rwa [sub_mul,mul_sub,sub_add_sub_cancel] at h

/-- **Tangent equations.** Each of the two pure restrictions of a
relation is the constant part of a family equation with no linear
parameter term. -/
theorem pureRestriction_add_sq_mem (pos : Bool) {f : MvPolynomial (NCoord (a+b+1)) ℂ}
    (hf : f ∈ Zideal a b) :
    ∃ g, rename some (pureRestriction _ pos f) + X none ^ 2 * g ∈
      vanishingIdeal ℂ (puncturedFamily arrowLength (Zset a b)) := by
  obtain ⟨g,hg⟩ := pureLift_dvd pos f
  refine ⟨g,?_⟩
  rw [← hg,add_comm (rename some _),sub_add_cancel]
  exact pureLift_mem pos hf

end SymFun.HookRibbon.Circular
