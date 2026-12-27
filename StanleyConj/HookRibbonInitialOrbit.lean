import StanleyConj.HookRibbonInitialProduct
import StanleyConj.HookRibbonInitialShear

/-!
# Independent triangular operations in the distance limit

Codex, `bdd_circular_loops.md` §§1–3, formula (3), at 52e4bc7. For the
product inclusion we give a direct construction on polynomial lifts.
Conjugate on one colour by a transvection whose parameter has order
twice the index displacement. The triangle inequality makes the
normalized lift regular. Equality retains precisely the terms of the
specified triangular conjugation on one line.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo

variable {p a b : ℕ}

/-- The transvection is lower triangular on the positive line and
upper triangular on the negative line. -/
def Towards (pos : Bool) (i j : Fin p) : Prop := if pos then j < i else i < j

/-- Parameter order for a transvection in physical coordinates. -/
def shearOrder (i j : Fin p) : ℕ := 2 * (i.val - j.val + (j.val - i.val))

/-- The distance bound and its equality case. For a nonzero transfer
the old entry is retained exactly when it points along the chosen
line. The new entry then points along the same line. -/
theorem shearOrder_bound {pos : Bool} (t : Bool) {i j : Fin p} (h : Towards pos i j)
    (c : NCoord p) (hc : (shearTerm t i j c).1 ≠ 0) :
    let e := (shearTerm t i j c).2
    arrowLength c ≤ shearOrder i j + arrowLength e ∧
    (arrowLength c = shearOrder i j + arrowLength e ↔ sitePos (coordSite e) = pos) ∧
    (sitePos (coordSite e) = pos → sitePos (coordSite c) = pos) := by
  have he := shearTerm_step t i j c hc
  have hs : 0 < shearOrder i j ∧
      2 * ((i.val : ℤ) - j.val) =
        (if pos then (shearOrder i j : ℤ) else -(shearOrder i j : ℤ)) := by
    unfold shearOrder
    cases pos <;> simp only [Towards,↓reduceIte,Bool.false_eq_true,Fin.lt_def] at h ⊢
    · rw [Nat.sub_eq_zero_of_le h.le,zero_add,Nat.cast_mul,Nat.cast_sub h.le]
      omega
    · rw [Nat.sub_eq_zero_of_le h.le,add_zero,Nat.cast_mul,Nat.cast_sub h.le]
      omega
  rw [hs.2] at he
  have hpos := hs.1
  have h₁ := arrowLength_pos c
  have h₂ := arrowLength_pos (shearTerm t i j c).2
  dsimp only
  unfold signedStep at he
  cases pos <;> cases h₃ : sitePos (coordSite c) <;>
    cases h₄ : sitePos (coordSite (shearTerm t i j c).2) <;>
    simp [h₃,h₄] at he ⊢ <;> omega

/-- The operation on a single line. When the input vanishes on the
opposite line this is just conjugation by the transvection. -/
def lineShear (pos t : Bool) (i j : Fin p) (u : ℂ) (v : NCoord p → ℂ) (c : NCoord p) :=
  let e := (shearTerm t i j c).2
  v c + if sitePos (coordSite e) = pos then u * (shearTerm t i j c).1 * v e else 0

/-- The normalized polynomial lift after the transvection. -/
def shearPath (t : Bool) (i j : Fin p) (u : ℂ) (W : NCoord p → Polynomial ℂ) (c : NCoord p) :=
  let e := (shearTerm t i j c).2
  W c + Polynomial.C (u * (shearTerm t i j c).1) *
    Polynomial.X ^ (shearOrder i j + arrowLength e - arrowLength c) * W e

/-- The constant coefficient changes by the designated triangular action. -/
theorem shearPath_zero {pos : Bool} (t : Bool) {i j : Fin p} (h : Towards pos i j)
    (u : ℂ) (W : NCoord p → Polynomial ℂ) (c : NCoord p) :
    (shearPath t i j u W c).eval 0 = lineShear pos t i j u (fun e => (W e).eval 0) c := by
  by_cases hc : (shearTerm t i j c).1 = 0
  · simp [shearPath,lineShear,hc]
  obtain ⟨hle,he,_⟩ := shearOrder_bound t h c hc
  by_cases hs : sitePos (coordSite (shearTerm t i j c).2) = pos
  · have hz := he.mpr hs
    simp [shearPath,lineShear,hs,← hz]
  · have hlt := hle.lt_of_ne (mt he.mp hs)
    simp [shearPath,lineShear,hs,zero_pow (Nat.sub_pos_of_lt hlt).ne']

/-- Undoing the length normalization gives the ordinary elementary
conjugation at every parameter. -/
theorem shearPath_scaled {pos : Bool} (t : Bool) {i j : Fin p} (h : Towards pos i j)
    (u : ℂ) (W : NCoord p → Polynomial ℂ) (z : ℂ) :
    (fun c => z ^ arrowLength c * (shearPath t i j u W c).eval z) =
      shearPoint t i j (u * z ^ shearOrder i j) (fun c => z ^ arrowLength c * (W c).eval z) := by
  funext c
  by_cases hc : (shearTerm t i j c).1 = 0
  · simp [shearPath,shearPoint,hc]
  have hle := (shearOrder_bound t h c hc).1
  have hp : z ^ arrowLength c *
      z ^ (shearOrder i j + arrowLength (shearTerm t i j c).2 - arrowLength c) =
      z ^ shearOrder i j * z ^ arrowLength (shearTerm t i j c).2 := by
    rw [← pow_add,Nat.add_sub_of_le hle,pow_add]
  simp only [shearPath,shearPoint,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_C]
  linear_combination u * (shearTerm t i j c).1 * (W (shearTerm t i j c).2).eval z * hp

/-- Liftability is stable under an elementary operation on either line. -/
theorem DistanceLift.shear {v : NCoord (a+b+1) → ℂ} (hv : DistanceLift a b v)
    {pos : Bool} (t : Bool) {i j : Fin (a+b+1)} (h : Towards pos i j) (u : ℂ) :
    DistanceLift a b (lineShear pos t i j u v) := by
  obtain ⟨W,h0,hw⟩ := hv
  refine ⟨shearPath t i j u W,fun c => ?_,fun z hz => ?_⟩
  · rw [shearPath_zero t h,show (fun e => (W e).eval 0) = v from funext h0]
  · rw [shearPath_scaled t h]
    have hn : i ≠ j := by cases pos <;> simp [Towards] at h <;> omega
    exact shearPoint_mem t hn _ (hw z hz)

/-- The two orientations act on independent factors of a pair. -/
theorem lineShear_pair {pos : Bool} (t : Bool) {i j : Fin p} (h : Towards pos i j)
    (u : ℂ) (x y : NCoord p → ℂ) :
    lineShear pos t i j u (linePair x y) =
      if pos then linePair (lineShear true t i j u x) y
      else linePair x (lineShear false t i j u y) := by
  funext c
  by_cases hc : (shearTerm t i j c).1 = 0
  · cases pos <;> simp [lineShear,linePair,hc]
  have he := (shearOrder_bound t h c hc).2.2
  cases pos <;> cases h₁ : sitePos (coordSite c) <;>
    cases h₂ : sitePos (coordSite (shearTerm t i j c).2) <;>
    simp [lineShear,linePair,h₁,h₂] at he ⊢

/-- The triangular orbit generated by elementary operations on one line. -/
inductive LineOrbit (pos : Bool) (v : NCoord p → ℂ) : (NCoord p → ℂ) → Prop where
  /-- The initial representative. -/
  | base : LineOrbit pos v v
  /-- Apply one elementary change of basis of either colour. -/
  | shear {x : NCoord p → ℂ} (hx : LineOrbit pos v x) (t : Bool)
      {i j : Fin p} (h : Towards pos i j) (u : ℂ) :
      LineOrbit pos v (lineShear pos t i j u x)

/-- **Product inclusion by explicit paths.** A single lift of a pair
gives lifts on the whole product of its two triangular unipotent orbits. -/
theorem DistanceLift.orbits {v w : NCoord (a+b+1) → ℂ} (h : DistanceLift a b (linePair v w))
    {x y : NCoord (a+b+1) → ℂ} (hx : LineOrbit true v x) (hy : LineOrbit false w y) :
    DistanceLift a b (linePair x y) := by
  induction hy with
  | base =>
    induction hx with
    | base => exact h
    | shear _ t hs u ih => simpa only [lineShear_pair t hs,↓reduceIte] using ih.shear t hs u
  | shear _ t hs u ih =>
    simpa only [lineShear_pair t hs,Bool.false_eq_true,↓reduceIte] using ih.shear t hs u

end SymFun.HookRibbon.Circular
