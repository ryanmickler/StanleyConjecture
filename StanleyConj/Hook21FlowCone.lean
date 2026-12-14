import StanleyConj.Hook21FlowPairing
import StanleyConj.MacdonaldFlowAmbient

/-!
# Open faces and the K-polynomial of the hook tangent cone

We apply the ambient theorem in
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §1,
equations (1)–(4). Only the comparison with the scheme uses Claim K.
The sums over open faces give alternating characters. No differential
on a resolution is constructed here.
-/

noncomputable section
open Finset SymFun UnionCorr Hook21

namespace MacdonaldFlow.Hook
variable {k : ℕ} {ν lam : YoungDiagram}

/-- The sum of cleared open-face terms at the diagram's physical nodes,
including both Pieri words. -/
def faceNumerator (k : ℕ) (ν lam : YoungDiagram) (D : Triangulation (growingColumns ν lam)) :=
  ∑ G ∈ D.faces, clearedFace (hookCoefficient k (growingColumns ν lam))
    (node (Xnode ν lam) (Znode ν lam)) G

/-- For a hook of the prescribed skew size every triangulation computes
the full signed flow numerator. No containment or Schur support is needed. -/
theorem faceNumerator_eq_cleared {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (hs : (hook21 k).size + ν.size = lam.size) (D : Triangulation (growingColumns ν lam)) :
    faceNumerator k ν lam D = clearedNumerator P (hook21 k) ν lam := by
  rw [faceNumerator,numerator_hook hP k (growing_pos hs),D.bounded_eq_faces]

/-- With nonempty second input and positive ordinary Littlewood–Richardson
coefficient, a single presentation A works for every triangulation.
The face sum computes both the Macdonald pairing after multiplication by
E₁ and the ambient K-polynomial after division by the hook monomial.
The latter equality uses Claim K and its two cited Haiman inputs. -/
theorem exists_presentation_faces (hn : 0 < ν.size) (h : SchurSupported (hook21 k) ν lam) :
    ∃ A : Cone.Presentation (hook21 k) ν lam, ∀ P : YoungDiagram → SymFun QQt,
      IsMacdonaldP macQ macT P → ∀ D : Triangulation (growingColumns ν lam),
        macPair macQ macT P (hook21 k) ν lam = endpointFactor ν lam 1 * faceNumerator k ν lam D ∧
        faceNumerator k ν lam D = coneMonomial (hook21 k) * A.coneK := by
  have hm : 0 < (hook21 k).size := by rw [hook21_size_eq]; omega
  obtain ⟨A,hA⟩ := Cone.threeEqualities_exists hm hn h
  refine ⟨A,fun P hP D => ⟨macPair_eq_faces hP h.size h.diagrams_le.2 D,?_⟩⟩
  rw [faceNumerator_eq_cleared hP h.size D]
  exact (hA P hP).flow_cone

end MacdonaldFlow.Hook
