import StanleyConj.MacdonaldFlowKernelClearing
import StanleyConj.MacdonaldFlowShiftCone

/-!
# The Macdonald pairing, the projected lattice sum and the union cone

Equations (1) and (3) of `879bab1:notes/macdonald_flow_tangent_cone.md`,
§1, compare the pairing with the original cone restriction and the
signed edge sum. Combining the two comparisons requires no change
of ambient space. Equation (4) identifies the cleared numerator itself
in every graded presentation with the prescribed ambient character.

The lattice calculation and the comparison with the Macdonald pairing
are independent of Claim K. The comparisons involving the actual cone
use Claim K through `macPair_eq_claimKFactor_mul_corrRestrK`.
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun Geo

namespace MacdonaldFlow

variable {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram}

/-- The two finite word expansions agree before the endpoint factor
is restored, even at excess overlap and outside Schur support. This
comparison uses no property of the input coefficients. -/
theorem clearedNumerator_eq_shiftNumerator (P : YoungDiagram → SymFun QQt)
    (μ ν lam : YoungDiagram) :
    clearedNumerator P μ ν lam = shiftNumerator P μ ν lam := by
  unfold clearedNumerator latticeSum physicalSummand signedWeight shiftNumerator
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun κ hκ => ?_
  have he := clearedWordIdentity ν lam (mem_words.mp hκ).1 (mem_words.mp hκ).2
  rw [← show wordSum _ _ _ _ _ = _ from he, wordSum, latticeSum, mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- The finite clearing test of the strip reduction holds on its
whole domain. No restriction on the alphabet size or the support of
the input coefficients is needed in the proof. -/
theorem fittingClearedWords (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) :
    FittingClearedWords P μ ν lam := by
  intro _ _ _ _ κ hκ _ _ _
  exact clearedWordIdentity ν lam (mem_words.mp hκ).1 (mem_words.mp hκ).2

/-- The signed lattice formula for the integral Macdonald pairing
for all triples. The empty first input gives the orthogonality
formula. Failed size or containment tests give zero for a nonempty
first input. In all other cases `flowPairing` uses the projected
lattice points and the physical edge and block weights. -/
theorem macPair_eq_flowPairing (hP : IsMacdonaldP macQ macT P)
    (μ ν lam : YoungDiagram) :
    macPair macQ macT P μ ν lam = flowPairing P μ ν lam :=
  macPair_eq_flowPairing_of_clearedWords hP (fittingClearedWords P μ ν lam)

/-- Equation (3) for every nonempty first input with nested endpoints
of matching size. The endpoint factor may vanish. -/
theorem macPair_eq_prefactor_mul_latticeSum (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hs : μ.size + ν.size = lam.size) (hn : ν ≤ lam) :
    macPair macQ macT P μ ν lam =
      prefactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam := by
  rw [clearedNumerator_eq_shiftNumerator,
    macPair_eq_prefactor_mul_shiftNumerator hP hm hs hn]

/-- The edge and block formula recovers the original relative
K-polynomial for every triple. The signed monomial of Claim K is
the only divisor. No ambient presentation is assumed. -/
theorem corrRestrK_eq_flowPairing_div (hP : IsMacdonaldP macQ macT P)
    (μ ν lam : YoungDiagram) :
    corrRestrK μ ν lam = flowPairing P μ ν lam / macClaimKFactor μ ν lam := by
  rw [eq_div_iff (macClaimKFactor_ne_zero _ _ _),mul_comm,
    ← macPair_eq_flowPairing hP,macPair_eq_claimKFactor_mul_corrRestrK hP]

/-- Outside excess overlap the original cone restriction determines
the cleared lattice numerator. No positivity of a Littlewood–Richardson
coefficient is required. -/
theorem clearedNumerator_eq_corrRestrK_ratio (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hs : μ.size + ν.size = lam.size) (hn : ν ≤ lam)
    (ho : ¬ ExcessOverlap ν lam (μ.colLen 1)) :
    clearedNumerator P μ ν lam =
      macClaimKFactor μ ν lam * corrRestrK μ ν lam / prefactor ν lam (μ.colLen 1) := by
  rw [eq_div_iff (mt prefactor_eq_zero_iff.mp ho),mul_comm,
    ← macPair_eq_prefactor_mul_latticeSum hP hm hs hn,macPair_eq_claimKFactor_mul_corrRestrK hP]

namespace Cone

/-- Equations (1), (3) and (4) hold in every prescribed presentation
for nested endpoints of matching sizes, positive first input and no
excess overlap. This includes triples outside Schur support. -/
theorem Presentation.triangle_of_not_excessOverlap (A : Presentation μ ν lam)
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (hs : μ.size + ν.size = lam.size)
    (hn : ν ≤ lam) (ho : ¬ ExcessOverlap ν lam (μ.colLen 1)) : Triangle A P := by
  have he := A.ambient.endpointIdentity_of_not_excessOverlap hn hs ho
  have hp := macPair_eq_prefactor_mul_latticeSum hP hm hs hn
  exact ⟨macPair_eq_claimKFactor_mul_corrRestrK hP _ _ _,hp,
    (he.ambientIdentity_iff A hP hs).mpr hp⟩

/-- On Schur support the presentation alone suffices for all three
comparisons. This uses neither a labelled resolution nor a hypothesis
on the word sums. -/
theorem Presentation.triangle_holds (A : Presentation μ ν lam)
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (h : Supported μ ν lam) :
    Triangle A P :=
  A.triangle_of_not_excessOverlap hP hm h.size h.diagrams_le.2 (h.not_excessOverlap hm)

/-- The global assertion (4) is now equivalent to existence of the
graded presentations of the scheme-theoretic cone on Schur support. -/
theorem ambientSpaceTheorem_iff_nonempty_presentation :
    AmbientSpaceTheorem ↔ ∀ μ ν lam : YoungDiagram, 0 < μ.size → 0 < ν.size →
      Supported μ ν lam → Nonempty (Presentation μ ν lam) := by
  rw [ambientSpaceTheorem_iff]
  exact ⟨fun h μ ν lam hm hn hs => (h μ ν lam hm hn hs).1, fun h μ ν lam hm hn hs =>
    ⟨h μ ν lam hm hn hs,fun _ hP =>
      macPair_eq_prefactor_mul_latticeSum hP hm hs.size hs.diagrams_le.2⟩⟩

end Cone
end MacdonaldFlow
