import StanleyConj.HookRibbonInitialOrbitIdeal

/-!
# Polynomial families joining pairs of points of a matching orbit

Codex, `prefix_count.md` §4 at 6ea539c (unpublished). Interpolate the
nonzero edge parameters linearly and turn the two words of shears on at
opposite ends of the parameter line. A nonzero polynomial records the
excluded parameter values.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial

variable {E : Type} {p : ℕ} {pos : Bool} {L R : List (ℕ × ℕ)}
  {x y : NCoord p → ℂ}

/-- A polynomial family from x at zero to y at one, contained
in Y away from finitely many parameter values. -/
def OrbitArc (Y : Set (E → ℂ)) (x y : E → ℂ) : Prop :=
  ∃ (W : E → Polynomial ℂ) (Q : Polynomial ℂ), Q ≠ 0 ∧
    (∀ c, (W c).eval 0 = x c) ∧ (∀ c, (W c).eval 1 = y c) ∧
    ∀ z, Q.eval z ≠ 0 → (fun c => (W c).eval z) ∈ Y

/-- Linear interpolation of seed weights is allowed away from
the zeros of the product of the finitely many relevant weights. -/
theorem orbitArc_seeds (p : ℕ) (pos : Bool) (L : List (ℕ × ℕ)) (u v : ℕ × ℕ → ℂˣ) :
    OrbitArc (matchingOrbit p pos L) (lineSeed pos L u) (lineSeed pos L v) := by
  let D := (if pos then L else reflectedEdges p L).toFinset
  let P (e : ℕ × ℕ) := (1 - Polynomial.X) * Polynomial.C (u e : ℂ) +
    Polynomial.X * Polynomial.C (v e : ℂ)
  let Q := ∏ e ∈ D, P e
  have hQ : Q.eval 0 ≠ 0 := by
    unfold Q
    rw [Polynomial.eval_prod]
    exact prod_ne_zero_iff.mpr fun e _ => by simp [P]
  refine ⟨fun c => if sitePos (coordSite c) = pos ∧ arrowEdge c ∈ D then P (arrowEdge c) else 0,
    Q,fun h => hQ (by rw [h,Polynomial.eval_zero]),?_,?_,?_⟩
  · intro c
    simp only [D,List.mem_toFinset,lineSeed]
    split_ifs <;> simp [P]
  · intro c
    simp only [D,List.mem_toFinset,lineSeed]
    split_ifs <;> simp [P]
  intro z hz
  have hn (e) (he : e ∈ D) : (P e).eval z ≠ 0 := by
    unfold Q at hz
    rw [Polynomial.eval_prod] at hz
    exact prod_ne_zero_iff.mp hz e he
  let w (e) : ℂˣ := if he : e ∈ D then Units.mk0 _ (hn e he) else 1
  refine ⟨w,?_⟩
  convert LineOrbit.base using 1
  funext c
  have hm : arrowEdge c ∈ (if pos then L else reflectedEdges p L) ↔ arrowEdge c ∈ D :=
    List.mem_toFinset.symm
  simp only [lineSeed,hm]
  split
  next h => simp [w,h.2]
  next => exact Polynomial.eval_zero

/-- Multiply any line shear by a polynomial in the same parameter
without introducing further excluded values. -/
theorem OrbitArc.shear (h : OrbitArc (matchingOrbit p pos L) x y)
    (t : Bool) {i j : Fin p} (hij : Towards pos i j) (P : Polynomial ℂ) :
    OrbitArc (matchingOrbit p pos L) (lineShear pos t i j (P.eval 0) x)
      (lineShear pos t i j (P.eval 1) y) := by
  obtain ⟨W,Q,hQ,hx,hy,hw⟩ := h
  let V (c : NCoord p) := W c + if sitePos (coordSite (shearTerm t i j c).2) = pos then
    P * Polynomial.C (shearTerm t i j c).1 * W (shearTerm t i j c).2 else 0
  have hv (z : ℂ) (c) : (V c).eval z =
      lineShear pos t i j (P.eval z) (fun d => (W d).eval z) c := by
    by_cases h : sitePos (coordSite (shearTerm t i j c).2) = pos <;> simp [V,lineShear,h]
  refine ⟨V,Q,hQ,fun c => by rw [hv,funext hx],fun c => by rw [hv,funext hy],?_⟩
  intro z hz
  obtain ⟨u,hu⟩ := hw z hz
  rw [funext (hv z)]
  exact ⟨u,hu.shear t hij _⟩

/-- Setting the shear parameter to zero removes that operation. -/
theorem lineShear_zero (pos t : Bool) (i j : Fin p) (x : NCoord p → ℂ) :
    lineShear pos t i j 0 x = x := by
  funext c
  simp [lineShear]

/-- Each pair of points, with arbitrary shear words and arbitrary
seed coefficients, lies on a common polynomial family. -/
theorem matchingOrbit_arc (hx : x ∈ matchingOrbit p pos L)
    (hy : y ∈ matchingOrbit p pos L) : OrbitArc (matchingOrbit p pos L) x y := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  induction hu with
  | base =>
    induction hv with
    | base => exact orbitArc_seeds _ _ _ _ _
    | shear _ t h z ih =>
      let P := Polynomial.X * Polynomial.C z
      have h₀ : P.eval 0 = 0 := by simp [P]
      have h₁ : P.eval 1 = z := by simp [P]
      have he := ih.shear t h P
      rw [h₀,h₁,lineShear_zero] at he
      exact he
  | shear _ t h z ih =>
    let P := (1-Polynomial.X) * Polynomial.C z
    have h₀ : P.eval 0 = z := by simp [P]
    have h₁ : P.eval 1 = 0 := by simp [P]
    have he := ih.shear t h P
    rw [h₀,h₁,lineShear_zero] at he
    exact he

end SymFun.HookRibbon.Circular
