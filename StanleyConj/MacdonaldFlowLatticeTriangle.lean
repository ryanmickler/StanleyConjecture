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

/-- For all diagrams, the projected edge sum at the physical nodes equals
the difference-operator sum with the same input coefficients. Commute
the two finite sums and use `clearedWordIdentity` on every word.
No condition on P, containment, size or Schur support is needed.

This identity compares the numerators themselves. At excess overlap
the common prefactor is zero, so equality of the resulting pairings
alone would not imply this statement. -/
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

/-- The signed edge and block formula for every integral Macdonald pairing
G_T = ⟨J_μ J_ν,J_λ⟩. Assume only that P is a Macdonald family.
For nonempty μ with ν ⊆ λ and matching sizes, `flowPairing`
multiplies the lattice sum by the endpoint factor Eₛ, where s = μ′₂.
Every projected integer flow contributes once. The other branches
give orthogonality for empty μ and zero for incompatible endpoints.

The proof combines the first-column expansion with the strip and
clearing identities. It uses neither Claim K nor a geometric
presentation. See `macPair_eq_prefactor_mul_latticeSum` to expose
the product and `corrRestrK_eq_flowPairing_div` for the cone class. -/
theorem macPair_eq_flowPairing (hP : IsMacdonaldP macQ macT P)
    (μ ν lam : YoungDiagram) :
    macPair macQ macT P μ ν lam = flowPairing P μ ν lam :=
  macPair_eq_flowPairing_of_clearedWords hP (fittingClearedWords P μ ν lam)

/-- Equation (3) of `879bab1:notes/macdonald_flow_tangent_cone.md`, §1.
For μ nonempty, |λ| = |μ| + |ν| and ν ⊆ λ, the integral pairing
equals Eₛ 𝒩ₛ(T). The numerator uses the signed edge and block
weights at the physical nodes. The scalar Eₛ is the product of
B/A and the correction C_{h,s}. This holds for arbitrary ordinary
LR multiplicity, including zero. At excess overlap Eₛ vanishes,
and the proof only multiplies by it. -/
theorem macPair_eq_prefactor_mul_latticeSum (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hs : μ.size + ν.size = lam.size) (hn : ν ≤ lam) :
    macPair macQ macT P μ ν lam =
      prefactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam := by
  rw [clearedNumerator_eq_shiftNumerator,
    macPair_eq_prefactor_mul_shiftNumerator hP hm hs hn]

/-- For every triple, divide the complete edge formula `flowPairing` by
the nonzero signed monomial of Claim K to obtain the original relative
K-restriction. The denominator here is `UnionCorr.macClaimKFactor`,
which is independent of the overlap test. At mismatched sizes the
restriction and pairing are both zero. No new embedding is used. -/
theorem corrRestrK_eq_flowPairing_div (hP : IsMacdonaldP macQ macT P)
    (μ ν lam : YoungDiagram) :
    corrRestrK μ ν lam = flowPairing P μ ν lam / macClaimKFactor μ ν lam := by
  rw [eq_div_iff (macClaimKFactor_ne_zero _ _ _),mul_comm,
    ← macPair_eq_flowPairing hP,macPair_eq_claimKFactor_mul_corrRestrK hP]

/-- Recover 𝒩ₛ(T) directly from the original relative cone restriction at
nested endpoints with matching sizes and μ nonempty. The absence
of excess overlap is exactly what permits division by Eₛ. The
pairing itself may be zero and no second ambient space is needed. -/
theorem clearedNumerator_eq_corrRestrK_ratio (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hs : μ.size + ν.size = lam.size) (hn : ν ≤ lam)
    (ho : ¬ ExcessOverlap ν lam (μ.colLen 1)) :
    clearedNumerator P μ ν lam =
      macClaimKFactor μ ν lam * corrRestrK μ ν lam / prefactor ν lam (μ.colLen 1) := by
  rw [eq_div_iff (mt prefactor_eq_zero_iff.mp ho),mul_comm,
    ← macPair_eq_prefactor_mul_latticeSum hP hm hs hn,macPair_eq_claimKFactor_mul_corrRestrK hP]

namespace Cone

/-- For a given graded presentation A, a Macdonald family P, nonempty μ,
nested second diagram and matching sizes, the three comparisons
follow from the absence of excess overlap. That condition gives the
scalar identity from the weights of A. The lattice formula and the
change of ambient space then identify the numerator. This also
applies outside Schur support. -/
theorem Presentation.triangle_of_not_excessOverlap (A : Presentation μ ν lam)
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (hs : μ.size + ν.size = lam.size)
    (hn : ν ≤ lam) (ho : ¬ ExcessOverlap ν lam (μ.colLen 1)) : Triangle A P := by
  have he := A.ambient.endpointIdentity_of_not_excessOverlap hn hs ho
  have hp := macPair_eq_prefactor_mul_latticeSum hP hm hs hn
  exact ⟨macPair_eq_claimKFactor_mul_corrRestrK hP _ _ _,hp,
    (he.ambientIdentity_iff A hP hs).mpr hp⟩

/-- For a nonempty first diagram and positive ordinary LR coefficient,
the three identities hold in every prescribed presentation A and
for every Macdonald family P. Support supplies both the size and
containment conditions and the nonvanishing of Eₛ. If both inputs
are nonempty, `MacdonaldFlow.Cone.triangle_exists` supplies A.
This version lets a caller keep an already chosen embedding. -/
theorem Presentation.triangle_holds (A : Presentation μ ν lam)
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (h : Supported μ ν lam) :
    Triangle A P :=
  A.triangle_of_not_excessOverlap hP hm h.size h.diagrams_le.2 (h.not_excessOverlap hm)

/-- On Schur support with two nonempty inputs, the global ambient
identity is equivalent to the existence of a graded presentation of
the actual union cone in the prescribed weights. One implication
forgets the numerical identity. Conversely the lattice formula
and endpoint calculation recover it in every such presentation.
`MacdonaldFlow.Cone.nonempty_presentation` proves this geometric
condition. -/
theorem ambientSpaceTheorem_iff_nonempty_presentation :
    AmbientSpaceTheorem ↔ ∀ μ ν lam : YoungDiagram, 0 < μ.size → 0 < ν.size →
      Supported μ ν lam → Nonempty (Presentation μ ν lam) := by
  rw [ambientSpaceTheorem_iff]
  exact ⟨fun h μ ν lam hm hn hs => (h μ ν lam hm hn hs).1, fun h μ ν lam hm hn hs =>
    ⟨h μ ν lam hm hn hs,fun _ hP =>
      macPair_eq_prefactor_mul_latticeSum hP hm hs.size hs.diagrams_le.2⟩⟩

end Cone
end MacdonaldFlow
