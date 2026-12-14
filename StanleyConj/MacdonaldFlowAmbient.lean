import StanleyConj.MacdonaldFlowPresentation
import StanleyConj.MacdonaldFlowLatticeWalls

/-!
# The ambient theorem: three expressions for the integral Macdonald pairing

This module proves the ambient theorem,
`MacdonaldFlow.Cone.ambientSpaceTheorem_holds`, and the three equalities
behind it. Let T = (μ, ν; λ) with μ and ν nonempty and Schur support, let
k := |μ| and s := μ′₂, and let G_T := ⟨J_μ J_ν, J_λ⟩_{q,t} be the integral
Macdonald pairing. `MacdonaldFlow.Cone.threeEqualities_exists` gives a graded
presentation A of the scheme-theoretic union tangent cone TC_T in the
ambient space 𝒱_s such that, for every family P of Macdonald polynomials,
the equalities (1), (3) and (4) of
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §1, hold
(`MacdonaldFlow.Cone.ThreeEqualities A P`):

* (1) G_T = D_T · K_{V_T}(TC_T), where D_T := (−1)^N q^{a(μ)+a(ν)} t^{b(λ)}
  is the monomial of Claim K and K_{V_T}(TC_T) is the K-polynomial of the
  cone relative to the tangent space V_T (`UnionCorr.corrRestrK`);
* (3) G_T = E_s · 𝒩_s(T), where E_s := (B/A) C_{h,s} is the endpoint
  factor and 𝒩_s(T) the cleared numerator, the signed lattice sum over
  the flow polytope;
* (4) 𝒩_s(T) = m_μ · K_{𝒱_s}(TC_T), with m_μ := q^{a(μ)} t^{k(k+1)/2} and the
  K-polynomial computed in the coordinates of A.

Here N := |λ|, a(ρ) is the sum of the arm lengths of the cells of ρ, and
b(λ) := Σ_{z ∈ λ} (l_λ(z) + 1) is the sum of the leg lengths plus |λ|. The presentation is constructed in
`MacdonaldFlowPresentation`. Equality (3) is
`MacdonaldFlow.macPair_eq_endpointFactor_mul_latticeSum`; (4) follows from (1),
(3), the change of ambient space and the endpoint identity (8)
(`MacdonaldFlow.Cone.Presentation.threeEqualities_of_not_excessOverlap` in
`MacdonaldFlowLatticeFormula`).

**Proof status.** As recorded in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
"Scope and proof dependencies", the lattice formula (3), the construction
of a presentation from a point of the union, the change of ambient space
and the endpoint identity have no transitive admissions. Equality (1) is
Claim K, and Claim K is also used to place the monomial point on the
union from Schur support (`MacdonaldFlow.Cone.Generators.on_union`). All
results of this module
therefore depend on Claim K, whose only transitive admissions are the two
cited theorems of Haiman,
`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat` and
`UnionCorr.haiman2001_theorem_2_monomial_fibre`.

The equalities compare characters of the two-dimensional torus.
`MacdonaldFlow.Cone.FlowResolutionConjecture` asks for a resolution
whose labelled generators give the individual fibre sums. The written
argument in `notes/inprogress/macdonald_flow_polytope/stabilization.md`,
§§3–5, adds identity pairs, that is, direct summands A(−a) → A(−a) with identity differential.
The Lean deduction in
`MacdonaldFlowDiagramCriterion` still assumes the graded resolution
theorem and the free diagram formula. Constructing the differentials
directly from operations on flows remains open in general.

## Sources

`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §1, (1)–(4);
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, sections "The
three equalities" and "Scope and proof dependencies";
`notes/grojnowski_union/k_theoretic_union_theorem.md`, section "From the
theorem to Claim K".
-/

noncomputable section

open UnionCorr SymFun

namespace MacdonaldFlow.Cone

variable {μ ν lam : YoungDiagram}

/-- Let μ and ν be nonempty, ν ⊆ λ and |μ| + |ν| = |λ|, assume the monomial point
lies on the union correspondence, and assume that no two consecutive
columns of λ/ν have more than μ′₂ rows in common (no excess overlap,
`ExcessOverlap`). Then there is a graded presentation A of TC_T in 𝒱_s such
that (1), (3) and (4) of `ambient_theorem.md`, §1, hold for A and every
Macdonald family P. Schur support is not assumed: membership of the point
gives the presentation, and the absence of excess overlap makes E_s
nonzero. The proof of (1) and (4) uses Claim K. -/
theorem threeEqualities_exists_of_onUnion (hm : 0 < μ.size) (hn : 0 < ν.size)
    (hle : ν ≤ lam) (hs : μ.size + ν.size = lam.size) (hu : OnUnion μ ν lam)
    (ho : ¬ ExcessOverlap ν lam (μ.colLen 1)) :
    ∃ A : Presentation μ ν lam, ∀ P : YoungDiagram → SymFun QQt,
      IsMacdonaldP macQ macT P → ThreeEqualities A P := by
  obtain ⟨A⟩ := nonempty_presentation_of_onUnion hm hn hle hs hu
  exact ⟨A, fun _ hP => A.threeEqualities_of_not_excessOverlap hP hm hs hle ho⟩

/-- For every triple with nonempty inputs and Schur support there is a graded
presentation A of the scheme-theoretic union tangent cone in 𝒱_s such that
`ThreeEqualities A P` holds for every Macdonald family P. The presentation is
chosen before P. Littlewood–Richardson coefficients greater than one and
skew diagrams λ/ν containing a 2 × 2 square are included.

The fields `pairing_cone`, `pairing_flow` and `flow_cone` of `ThreeEqualities A P`
are (1), (3) and (4) of
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §1. The first
uses the relative K-polynomial K_{V_T}(TC_T) in Haiman's chart
(`UnionCorr.corrRestrK`) and the last the K-polynomial in the coordinates
of A. For a given
presentation, `Presentation.threeEqualities_holds` proves the same equalities.
The proof uses Claim K and so depends on the two cited theorems of Haiman
named in the module docstring. -/
theorem threeEqualities_exists (hm : 0 < μ.size) (hn : 0 < ν.size) (h : SchurSupported μ ν lam) :
    ∃ A : Presentation μ ν lam, ∀ P : YoungDiagram → SymFun QQt,
      IsMacdonaldP macQ macT P → ThreeEqualities A P := by
  obtain ⟨A⟩ := nonempty_presentation hm hn h
  exact ⟨A, fun _ hP => A.threeEqualities_holds hP hm h⟩

/-- The ambient theorem, (4) of
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §1: for every
triple with nonempty inputs and Schur support there is a graded
presentation A of the union tangent cone in 𝒱_s such that, for every
Macdonald family P, the cleared numerator 𝒩_s(T) equals
m_μ · K_{𝒱_s}(TC_T), where k = |μ|, s = μ′₂ and m_μ = q^{a(μ)} t^{k(k+1)/2}.

The proof takes the field `flow_cone` of `threeEqualities_exists`. It compares the
whole signed lattice sum with the K-polynomial and uses no hypothesis on a
free resolution or on generators indexed by flows. It depends on Claim K
and hence on the two cited theorems of Haiman named in the module
docstring. -/
theorem ambientSpaceTheorem_holds : AmbientSpaceTheorem := by
  intro μ ν lam hm hn h
  obtain ⟨A, hA⟩ := threeEqualities_exists hm hn h
  exact ⟨A, fun P hP => (hA P hP).flow_cone⟩

end MacdonaldFlow.Cone
