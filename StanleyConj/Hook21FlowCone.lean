import StanleyConj.Hook21FlowPairing
import StanleyConj.MacdonaldFlowAmbient

/-!
# Open faces and the K-polynomial of the hook tangent cone

This module takes the hook μ = (2,1^k) as the first input and ν as the second input;
the project's main convention takes ν = (2,1^k). We use the notation of
`Hook21FlowPairing`. For a triangulation D of Mickler's cone, the face numerator of D
is the sum over the faces G of D of F_{k,n}(|V(G)|) ∏_{e ∈ G} M_e ∏_{e ∉ G} (1 − M_e)
at the physical nodes. It equals the cleared numerator 𝒩₁(T) for every D
(`faceNumerator_eq_cleared`).

We then apply the ambient theorem of
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §1, equations (1)–(4).
A presentation A of the union tangent cone TC_T in 𝒱₁ (`MacdonaldFlow.Cone.Presentation`)
is a graded isomorphism from the ring of TC_T in Haiman's chart to a quotient of a
polynomial ring by a homogeneous ideal, which sends coordinates to linear forms of the
same plane weight. K_{𝒱₁}(TC_T) is the K-polynomial of that quotient in the
coordinates of A, evaluated at (q, t⁻¹) (`MacdonaldFlow.Cone.Presentation.coneK`), and
m_μ := q^{a(μ)} t^{|μ|(|μ|+1)/2} = q t^{(k+2)(k+3)/2} (`MacdonaldFlow.coneMonomial`).
For nonempty ν and Schur support, one presentation A, chosen before the Macdonald
family and the triangulation, gives G_T = E₁ · (face numerator of D) and
(face numerator of D) = m_μ · K_{𝒱₁}(TC_T) (`exists_presentation_faces`).

**Admissions.** Only the comparison with the scheme TC_T uses Claim K, and through it
the two cited theorems of Haiman,
`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat` and
`UnionCorr.haiman2001_theorem_2_monomial_fibre`. `faceNumerator_eq_cleared`, the first
equality of `exists_presentation_faces` (`macPair_eq_faces`), and the polytope,
lattice, wall and pairing results of the other `Hook21Flow` modules use neither. The
face numerator is a signed sum of monomials; no differential of a free resolution is
constructed here.
-/

noncomputable section
open Finset SymFun UnionCorr Hook21

namespace MacdonaldFlow.Hook
variable {k : ℕ} {ν lam : YoungDiagram}

/-- The face numerator of the triangulation D: the sum over the faces G of D of
F_{k,n}(|V(G)|) ∏_{e ∈ G} M_e ∏_{e ∉ G} (1 − M_e) at the physical nodes. The weight
F_{k,n} includes both first-column words. -/
def faceNumerator (k : ℕ) (ν lam : YoungDiagram) (D : Triangulation (growingColumns ν lam)) :=
  ∑ G ∈ D.faces, clearedFace (hookCoefficient k (growingColumns ν lam))
    (node (Xnode ν lam) (Znode ν lam)) G

/-- Let P be a Macdonald family and |λ| = |ν| + k + 2. For every triangulation D, the
face numerator of D equals the cleared numerator 𝒩₁(T). Neither ν ⊆ λ nor Schur
support is needed, and the proof uses no admitted input. -/
theorem faceNumerator_eq_cleared {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (hs : (hook21 k).size + ν.size = lam.size) (D : Triangulation (growingColumns ν lam)) :
    faceNumerator k ν lam D = clearedNumerator P (hook21 k) ν lam := by
  rw [faceNumerator,numerator_hook hP k (growing_pos hs),D.bounded_eq_faces]

/-- Let ν be nonempty and let T = (μ, ν; λ) have Schur support, that is, a positive
ordinary Littlewood–Richardson coefficient. Then there is a presentation A of TC_T in
𝒱₁ such that for every Macdonald family P and every triangulation D,

  G_T = E₁ · (face numerator of D),   (face numerator of D) = m_μ · K_{𝒱₁}(TC_T),

with K_{𝒱₁}(TC_T) computed in the coordinates of A. The presentation is chosen before
P and D. The first equality is `macPair_eq_faces` and uses no admitted input. The
second is the field `flow_cone` of `MacdonaldFlow.Cone.threeEqualities_exists`. It
uses Claim K and so depends on the cited theorems
`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat` and
`UnionCorr.haiman2001_theorem_2_monomial_fibre`. -/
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
