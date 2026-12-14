import StanleyConj.MacdonaldFlowPresentation
import StanleyConj.MacdonaldFlowLatticeWalls

/-!
# Three descriptions of the integral Macdonald pairing

For T = (μ,ν;λ) let k = |μ| and s = μ′₂. For nonempty inputs and
positive ordinary Littlewood–Richardson coefficient,
`MacdonaldFlow.Cone.triangle_exists` chooses a graded presentation A
of the scheme-theoretic union tangent cone. For every Macdonald
family P it identifies the following three quantities, with the
normalizations in `879bab1:notes/macdonald_flow_tangent_cone.md`, §1.

* The integral pairing G_T = ⟨J_μ J_ν,J_λ⟩ is the signed monomial
  of Claim K times the original relative cone restriction, as in (1).
* G_T is the common endpoint factor Eₛ times the projected lattice sum
  𝒩ₛ(T) at the physical nodes, as in (3).
* 𝒩ₛ(T) is q raised to the total arm length of μ times t raised to
  k(k+1)/2 times the K-polynomial of the same cone in A, as in (4).

`MacdonaldFlowPresentation` constructs the graded coordinates using the
linearized equation for x y^s. `MacdonaldFlowLatticeTriangle` evaluates
the lattice sum and compares the two K-polynomials. Claim K is used
to pass from Schur support to membership in the union and to compare
the original cone with the pairing. The lattice formula and the
construction from a known point on the union are independent of it.

The comparison is at the physical two-dimensional torus. The stronger
`MacdonaldFlow.Cone.FlowResolutionConjecture` asks for a resolution
whose labelled generators realize the individual fibre sums.
-/

noncomputable section

open UnionCorr SymFun

namespace MacdonaldFlow.Cone

variable {μ ν lam : YoungDiagram}

/-- At a monomial point of the union, assume nonempty inputs, ν ⊆ λ,
matching sizes and no overlap of consecutive skew columns in more
than μ′₂ rows. Then one graded presentation A satisfies (1), (3)
and (4) of the ambient note for every Macdonald family. This version
separates the two uses of Schur support. Point membership suffices
for the embedding, and the overlap bound permits the endpoint
comparison. No positivity of the LR coefficient is required here. -/
theorem triangle_exists_of_onUnion (hm : 0 < μ.size) (hn : 0 < ν.size)
    (hle : ν ≤ lam) (hs : μ.size + ν.size = lam.size) (hu : OnUnion μ ν lam)
    (ho : ¬ ExcessOverlap ν lam (μ.colLen 1)) :
    ∃ A : Presentation μ ν lam, ∀ P : YoungDiagram → SymFun QQt,
      IsMacdonaldP macQ macT P → Triangle A P := by
  obtain ⟨A⟩ := nonempty_presentation_of_onUnion hm hn hle hs hu
  exact ⟨A, fun _ hP => A.triangle_of_not_excessOverlap hP hm hs hle ho⟩

/-- For every triple with nonempty inputs and positive ordinary
Littlewood–Richardson coefficient, there exists a graded presentation
A of the scheme-theoretic union tangent cone such that `Triangle A P`
holds for every Macdonald family P. The presentation is chosen once
for the triple, independently of P. The result includes multiplicities
above one and skew diagrams containing squares.

After obtaining `⟨A, hA⟩`, apply `hA P hP`. Its fields `pairing_cone`,
`pairing_flow` and `flow_cone` are respectively (1), (3) and (4) of
`879bab1:notes/macdonald_flow_tangent_cone.md`, §1. The first uses
the original relative restriction. The last uses the K-polynomial
in the coordinates of A. For a presentation already in hand use
`Presentation.triangle_holds`. -/
theorem triangle_exists (hm : 0 < μ.size) (hn : 0 < ν.size) (h : Supported μ ν lam) :
    ∃ A : Presentation μ ν lam, ∀ P : YoungDiagram → SymFun QQt,
      IsMacdonaldP macQ macT P → Triangle A P := by
  obtain ⟨A⟩ := nonempty_presentation hm hn h
  exact ⟨A, fun _ hP => A.triangle_holds hP hm h⟩

/-- The ambient theorem of `879bab1:notes/macdonald_flow_tangent_cone.md`,
§1, (4). For a Schur-supported triple with nonempty inputs the
physical lattice numerator equals m_μ times the K-polynomial of
the union tangent cone in 𝒱ₛ, where k = |μ|, s = μ′₂ and
m_μ = q^(armSum μ) t^(k(k+1)/2).

Take the third comparison from `triangle_exists`. The presentation
has the prescribed multiset of weights and preserves ordinary degree
before specialization. The proof compares the entire signed lattice
sum with the cone numerator. No hypothesis on a free resolution
or on a choice of generators indexed by flows is required. -/
theorem ambientSpaceTheorem_holds : AmbientSpaceTheorem := by
  intro μ ν lam hm hn h
  obtain ⟨A, hA⟩ := triangle_exists hm hn h
  exact ⟨A, fun P hP => (hA P hP).flow_cone⟩

end MacdonaldFlow.Cone
