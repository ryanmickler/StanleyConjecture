import StanleyConj.MacdonaldFlowStripShift
import StanleyConj.MacdonaldFlowEndpointIdentity

/-!
# The cleared shift sum and the cone

We combine the comparison of Pieri operators with the cancellation
in §5 of `f8eca6e:notes/bdd_triple_kernel.md` and the scalar calculation
of `879bab1:notes/macdonald_flow_tangent_cone.md`, §4. This gives a
formula for the K-polynomial in every prescribed presentation before
identifying the cleared shift sum with the edge and block sum.
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun Geo

namespace MacdonaldFlow

variable {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram}

/-- The difference-operator form of 𝒩ₛ(T). For each κ in the first-column
expansion, apply the shifts of degrees `κ.rowLens` at the physical source
nodes to `clearedProduct`, starting with zero shifts. The endpoint
factor is omitted. `MacdonaldFlow.clearedNumerator_eq_shiftNumerator`
identifies this sum with the projected edge sum for arbitrary diagrams. -/
def shiftNumerator (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) : QQt :=
  ∑ κ ∈ words (μ.size - μ.length) (μ.colLen 1), inputCoeff P μ κ *
    pathSum (Xnode ν lam) (clearedProduct ν lam (μ.colLen 1)) κ.rowLens 0

/-- For a nonempty first input, nested endpoints ν ⊆ λ and matching sizes,
the integral pairing equals Eₛ times the shift numerator. The strip
identity evaluates each word by Pieri, and `path_cancellation` restores
the common endpoint factor. This product identity needs no lower bound
on the LR coefficient and holds even when Eₛ vanishes. -/
theorem macPair_eq_prefactor_mul_shiftNumerator (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hs : μ.size + ν.size = lam.size) (hn : ν ≤ lam) :
    macPair macQ macT P μ ν lam = prefactor ν lam (μ.colLen 1) * shiftNumerator P μ ν lam := by
  have hl : 0 < μ.length := by
    obtain ⟨c, hc⟩ := card_pos.mp hm
    exact YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc)
  rw [macPair_eq_sum_pieri hP hl, shiftNumerator, mul_sum]
  refine sum_congr rfl fun κ hκ => ?_
  rw [mul_left_comm (prefactor _ _ _), path_cancellation _ _ _ _ (mem_words.mp hκ).2]
  exact congrArg (inputCoeff P μ κ * ·) (stripShiftIdentity hn hs (word_size_lt hl hκ).le _ _)

/-- The shift sum computes the K-polynomial of the original cone after
multiplication by the endpoint factor. No choice of new ambient space
is needed. -/
theorem prefactor_mul_shiftNumerator_eq (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hs : μ.size + ν.size = lam.size) (hn : ν ≤ lam) :
    prefactor ν lam (μ.colLen 1) * shiftNumerator P μ ν lam =
      macClaimKFactor μ ν lam * corrRestrK μ ν lam := by
  rw [← macPair_eq_prefactor_mul_shiftNumerator hP hm hs hn,
    macPair_eq_claimKFactor_mul_corrRestrK hP]

/-- Outside excess overlap, the physical pairing formula is equivalent
to equality of the two cleared numerators even if the pairing is zero. -/
theorem clearedNumerator_eq_shiftNumerator_iff (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hs : μ.size + ν.size = lam.size) (hn : ν ≤ lam)
    (ho : ¬ ExcessOverlap ν lam (μ.colLen 1)) :
    clearedNumerator P μ ν lam = shiftNumerator P μ ν lam ↔
      macPair macQ macT P μ ν lam = prefactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam := by
  rw [macPair_eq_prefactor_mul_shiftNumerator hP hm hs hn,
    mul_right_inj' (mt prefactor_eq_zero_iff.mp ho), eq_comm]

namespace Cone

/-- On Schur support the cleared shift sum gives the K-polynomial
in the prescribed presentation of the actual cone, including the
monomial of the first input. -/
theorem Presentation.shiftNumerator_eq (A : Presentation μ ν lam)
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (h : Supported μ ν lam) :
    shiftNumerator P μ ν lam = coneMonomial μ * A.coneK := by
  have he := A.ambient.endpointIdentity h hm
  apply mul_left_cancel₀ he.prefactor_ne_zero
  rw [← macPair_eq_prefactor_mul_shiftNumerator hP hm h.size h.diagrams_le.2,
    he.macPair_eq A hP h.size]

/-- For a given presentation the triangle reduces to an equality of
finite sums, proved in `MacdonaldFlow.clearedNumerator_eq_shiftNumerator`. -/
theorem Presentation.triangle_iff_numerators (A : Presentation μ ν lam)
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (h : Supported μ ν lam) :
    Triangle A P ↔ clearedNumerator P μ ν lam = shiftNumerator P μ ν lam := by
  rw [triangle_iff A hP h, and_iff_left (A.ambient.endpointIdentity h hm),
    clearedNumerator_eq_shiftNumerator_iff hP hm h.size h.diagrams_le.2 (h.not_excessOverlap hm)]

/-- A wordwise sufficient condition concerns only nonempty fitting
words and only the edge and block calculation. -/
theorem Presentation.triangle_of_clearedWords (A : Presentation μ ν lam)
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (h : Supported μ ν lam)
    (hc : FittingClearedWords P μ ν lam) : Triangle A P :=
  A.triangle hP hm h (fittingWordComparisons_iff.mpr hc)

end Cone
end MacdonaldFlow
