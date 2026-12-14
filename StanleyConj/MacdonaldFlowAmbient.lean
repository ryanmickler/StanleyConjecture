import StanleyConj.MacdonaldFlowPresentation
import StanleyConj.MacdonaldFlowLatticeWalls

/-!
# The Macdonald pairing, the scheme-theoretic union cone and the flow polytope

Equations (1), (3) and (4) of `879bab1:notes/macdonald_flow_tangent_cone.md`,
§1, hold together on Schur support for nonempty inputs. We construct
the presentation in (6) up to equivariant graded isomorphism, independently
of the choice of Macdonald family. The proof uses Claim K for the comparison
with the cone and for membership of the monomial point in the union.
No flow-labelled resolution is required.
-/

noncomputable section

open UnionCorr SymFun

namespace MacdonaldFlow.Cone

variable {μ ν lam : YoungDiagram}

/-- At a monomial point of the union with nonempty inputs, matching
sizes and nested second diagram, the three formulas hold provided
there is no excess overlap. Schur support is unnecessary in this form. -/
theorem triangle_exists_of_onUnion (hm : 0 < μ.size) (hn : 0 < ν.size)
    (hle : ν ≤ lam) (hs : μ.size + ν.size = lam.size) (hu : OnUnion μ ν lam)
    (ho : ¬ ExcessOverlap ν lam (μ.colLen 1)) :
    ∃ A : Presentation μ ν lam, ∀ P : YoungDiagram → SymFun QQt,
      IsMacdonaldP macQ macT P → Triangle A P := by
  obtain ⟨A⟩ := nonempty_presentation_of_onUnion hm hn hle hs hu
  exact ⟨A, fun _ hP => A.triangle_of_not_excessOverlap hP hm hs hle ho⟩

/-- The three comparisons in §§1–4 of the ambient note, for all positive
ordinary LR multiplicities and nonempty inputs. One presentation gives
the relative K-polynomial formula, the physical lattice formula with its
endpoint factor and the identification of the cleared numerator with
the new K-polynomial times the first-input monomial. -/
theorem triangle_exists (hm : 0 < μ.size) (hn : 0 < ν.size) (h : Supported μ ν lam) :
    ∃ A : Presentation μ ν lam, ∀ P : YoungDiagram → SymFun QQt,
      IsMacdonaldP macQ macT P → Triangle A P := by
  obtain ⟨A⟩ := nonempty_presentation hm hn h
  exact ⟨A, fun _ hP => A.triangle_holds hP hm h⟩

/-- Equation (4) of `879bab1:notes/macdonald_flow_tangent_cone.md`,
§1. At the physical nodes the signed lattice numerator equals the
K-polynomial of the union cone in the prescribed ambient space times
the first-input monomial. The cone is defined by the lowest forms,
without taking the radical. -/
theorem ambientSpaceTheorem_holds : AmbientSpaceTheorem := by
  intro μ ν lam hm hn h
  obtain ⟨A, hA⟩ := triangle_exists hm hn h
  exact ⟨A, fun P hP => (hA P hP).flow_cone⟩

end MacdonaldFlow.Cone
