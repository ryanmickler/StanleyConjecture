import StanleyConj.HookRibbonInitialWeightPiece

/-!
# Homogeneity of each one-line orbit

Codex, `bdd_circular_facets.md` §§1, 4–5 at 52e4bc7 (unpublished).
Ordinary degree and absolute distance need no degeneration on one line.
Rescale a triangular elementary change by its signed displacement along
that line, which is positive in the direction of the change.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial

variable {p : ℕ} {pos : Bool} {L : List (ℕ × ℕ)}

/-- The sorted physical endpoints differ by the unsigned length. -/
theorem arrowEdge_sub (c : NCoord p) :
    (arrowEdge c).2 - (arrowEdge c).1 = arrowLength c := by
  have he := arrowEnds_sub c
  cases hs : sitePos (coordSite c) <;>
    simp [arrowEdge,signedStep,hs] at he ⊢ <;> omega

/-- Scalar and distance dilations preserve the triangular orbit on
either line, with new nonzero coefficients at the matching. -/
theorem matchingOrbit_dilate {x : NCoord p → ℂ} (hx : x ∈ matchingOrbit p pos L)
    (a b : ℂˣ) :
    (fun c => (a : ℂ) * (b : ℂ) ^ arrowLength c * x c) ∈ matchingOrbit p pos L := by
  obtain ⟨u,hu⟩ := hx
  refine ⟨fun e => a * b ^ (e.2 - e.1) * u e, ?_⟩
  induction hu with
  | base =>
    convert LineOrbit.base using 1
    funext c
    simp [lineSeed,arrowEdge_sub,mul_ite]
  | @shear x _ t i j h z ih =>
    convert ih.shear t h ((b : ℂ) ^ shearOrder i j * z) using 1
    funext c
    by_cases hc : (shearTerm t i j c).1 = 0
    · simp [lineShear,hc]
    by_cases he : sitePos (coordSite (shearTerm t i j c).2) = pos
    · simp only [lineShear,he,↓reduceIte]
      rw [((shearOrder_bound t h c hc).2.1.mpr he),pow_add]
      ring
    · simp [lineShear,he]

/-- The degree weight uses one unit per coordinate. -/
theorem weight_const_one (d : NCoord p →₀ ℕ) :
    Finsupp.weight (fun _ => (1 : ℕ)) d = d.degree := by
  simp [Finsupp.weight_eq_sum,Finsupp.degree_eq_sum]

/-- At any given ordinary degree and distance the matching orbit
still annihilates the corresponding part of a relation. -/
theorem matchingOrbit_degree_length {f : MvPolynomial (NCoord p) ℂ}
    (hf : f ∈ vanishingIdeal ℂ (matchingOrbit p pos L)) (D m : ℕ) :
    weightPiece arrowLength m (weightPiece (fun _ => 1) D f) ∈
      vanishingIdeal ℂ (matchingOrbit p pos L) := by
  apply weightPiece_mem _ (weightPiece_mem _ hf D) m
  · intro x hx z hz
    simpa using matchingOrbit_dilate hx 1 (Units.mk0 z hz)
  · intro x hx z hz
    simpa using matchingOrbit_dilate hx (Units.mk0 z hz) 1

end SymFun.HookRibbon.Circular
