import StanleyConj.MacdonaldFlowStripShift
import StanleyConj.MacdonaldFlowEndpointIdentity

/-!
# The shift numerator, the Macdonald coefficient and the tangent cone

The shift numerator N^{shift}_s(T) of a triple T = (μ, ν; λ) is the sum, over the words κ of the
first-column expansion of μ, of the input coefficient of κ times the shift sum of the cleared product
along the rows of κ (`MacdonaldFlow.shiftNumerator`). This module proves G_T = E_s · N^{shift}_s(T)
for nonempty μ, ν ⊆ λ and |μ| + |ν| = |λ|
(`MacdonaldFlow.macPair_eq_endpointFactor_mul_shiftNumerator`). The proof combines the first-column
expansion of G_T, the strip-shift identity `MacdonaldFlow.stripShiftIdentity` and the cancellation
`MacdonaldFlow.path_cancellation`. It does not divide by E_s, so it holds when E_s = 0. With
Claim K and the endpoint identity it gives the K-polynomial of the tangent cone in terms of the
shift numerator (`MacdonaldFlow.Cone.Presentation.shiftNumerator_eq`), and it reduces the three
equalities of `MacdonaldFlow.Cone.ThreeEqualities` to the equality of the cleared numerator 𝒩_s(T)
with N^{shift}_s(T) (`MacdonaldFlow.Cone.Presentation.threeEqualities_iff_numerators`).
`MacdonaldFlow.clearedNumerator_eq_shiftNumerator` proves that equality for all diagrams.

## Main results

* `MacdonaldFlow.macPair_eq_endpointFactor_mul_shiftNumerator`: G_T = E_s · N^{shift}_s(T).
* `MacdonaldFlow.endpointFactor_mul_shiftNumerator_eq`: E_s · N^{shift}_s(T) = D_T · K_{V_T}(TC_T).
* `MacdonaldFlow.clearedNumerator_eq_shiftNumerator_iff`: without excess overlap,
  𝒩_s(T) = N^{shift}_s(T) if and only if G_T = E_s · 𝒩_s(T).
* `MacdonaldFlow.Cone.Presentation.shiftNumerator_eq`: on Schur support,
  N^{shift}_s(T) = m_μ · K_{𝒱_s}(TC_T) for every presentation of the cone.
* `MacdonaldFlow.Cone.Presentation.threeEqualities_iff_numerators`: on Schur support, the three equalities
  hold if and only if 𝒩_s(T) = N^{shift}_s(T).
* `MacdonaldFlow.Cone.Presentation.threeEqualities_of_clearedWords`: on Schur support, the cleared
  word identities for the words that fit the growing columns imply the three equalities.

## Notation

G_T := ⟨J_μ J_ν, J_λ⟩_{q,t} and s := μ′₂, the height of the second column of μ. The words of
the first-column expansion are the partitions κ with |κ| ≤ |μ| − ℓ(μ) and at most s rows
(`MacdonaldFlow.words`). The input coefficient of κ is the coefficient of e_{|μ|−|κ|} g_κ in
(−1)^{|μ|} J_μ (`MacdonaldFlow.inputCoeff`). The cleared product, the shift sum and the endpoint
factor E_s are `MacdonaldFlow.clearedProduct`, `MacdonaldFlow.shiftSum` and
`MacdonaldFlow.endpointFactor`. The cleared numerator 𝒩_s(T) is the sum, over the integer points of
the flow polytope, of the signed edge and block weight times the node monomial of the margins
(`MacdonaldFlow.clearedNumerator`). D_T is the signed monomial of Claim K
(`UnionCorr.macClaimKFactor`), K_{V_T}(TC_T) is the K-polynomial of the tangent cone TC_T
relative to the tangent space V_T (`UnionCorr.corrRestrK`), m_μ := q^{a(μ)} t^{|μ|(|μ|+1)/2}
(`MacdonaldFlow.coneMonomial`) and K_{𝒱_s}(TC_T) is the K-polynomial of a presentation of the cone
in the ambient space 𝒱_s (`MacdonaldFlow.Cone.Presentation.coneK`).

## Sources

The cancellation is in the note `bdd_triple_kernel.md`, §5, on the unpushed branch
`codex/bdd-circular-lattice` (commit `f8eca6e`). The endpoint identity is equation (8) of
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4. The place of these results in the
proof is described in `notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section "The
strip shift and the cone".

## Proof status

`MacdonaldFlow.macPair_eq_endpointFactor_mul_shiftNumerator` and
`MacdonaldFlow.clearedNumerator_eq_shiftNumerator_iff` have no admitted dependencies.
`MacdonaldFlow.endpointFactor_mul_shiftNumerator_eq`,
`MacdonaldFlow.Cone.Presentation.shiftNumerator_eq`,
`MacdonaldFlow.Cone.Presentation.threeEqualities_iff_numerators` and
`MacdonaldFlow.Cone.Presentation.threeEqualities_of_clearedWords` use Claim K, whose proof depends on the
two cited theorems of Haiman (`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat` and
`UnionCorr.haiman2001_theorem_2_monomial_fibre`). This is the verification record in
`notes/inprogress/macdonald_flow_polytope/progress.md`, section "The strip shift and the cone".
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun Geo

namespace MacdonaldFlow

variable {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram}

/-- The shift numerator N^{shift}_s(T) with s = μ′₂: the sum, over the partitions κ with
|κ| ≤ |μ| − ℓ(μ) and at most s rows, of the input coefficient of κ times the shift sum of the
cleared product for capacity s along the rows of κ, at the source nodes and starting at the zero
shift vector. It does not include the endpoint factor.
`MacdonaldFlow.clearedNumerator_eq_shiftNumerator` proves that it equals the cleared numerator
𝒩_s(T) for all diagrams. -/
def shiftNumerator (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) : QQt :=
  ∑ κ ∈ words (μ.size - μ.length) (μ.colLen 1), inputCoeff P μ κ *
    shiftSum (Xnode ν lam) (clearedProduct ν lam (μ.colLen 1)) κ.rowLens 0

/-- Let P be a Macdonald family, μ nonempty, |μ| + |ν| = |λ| and ν ⊆ λ. Then
G_T = E_s · N^{shift}_s(T) with s = μ′₂. The first-column expansion writes G_T as a sum of
Pieri sums over the words κ (`MacdonaldFlow.macPair_eq_sum_pieri`).
`MacdonaldFlow.stripShiftIdentity` evaluates each Pieri sum, and `MacdonaldFlow.path_cancellation`
replaces B/A times the shift sum of the residual strip product by E_s times the shift sum of the
cleared product. Schur support is not assumed, and the identity holds when E_s = 0. -/
theorem macPair_eq_endpointFactor_mul_shiftNumerator (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hs : μ.size + ν.size = lam.size) (hn : ν ≤ lam) :
    macPair macQ macT P μ ν lam = endpointFactor ν lam (μ.colLen 1) * shiftNumerator P μ ν lam := by
  have hl : 0 < μ.length := by
    obtain ⟨c, hc⟩ := card_pos.mp hm
    exact YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc)
  rw [macPair_eq_sum_pieri hP hl, shiftNumerator, mul_sum]
  refine sum_congr rfl fun κ hκ => ?_
  rw [mul_left_comm (endpointFactor _ _ _), path_cancellation _ _ _ _ (mem_words.mp hκ).2]
  exact congrArg (inputCoeff P μ κ * ·) (stripShiftIdentity hn hs (word_size_lt hl hκ).le _ _)

/-- Let P be a Macdonald family, μ nonempty, |μ| + |ν| = |λ| and ν ⊆ λ. Then
E_s · N^{shift}_s(T) = D_T · K_{V_T}(TC_T). This combines
`MacdonaldFlow.macPair_eq_endpointFactor_mul_shiftNumerator` with Claim K
(`MacdonaldFlow.macPair_eq_claimKFactor_mul_corrRestrK`). No presentation of the cone in 𝒱_s is
used. -/
theorem endpointFactor_mul_shiftNumerator_eq (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hs : μ.size + ν.size = lam.size) (hn : ν ≤ lam) :
    endpointFactor ν lam (μ.colLen 1) * shiftNumerator P μ ν lam =
      macClaimKFactor μ ν lam * corrRestrK μ ν lam := by
  rw [← macPair_eq_endpointFactor_mul_shiftNumerator hP hm hs hn,
    macPair_eq_claimKFactor_mul_corrRestrK hP]

/-- Let P be a Macdonald family, μ nonempty, |μ| + |ν| = |λ|, ν ⊆ λ, and assume there is no
excess overlap at level s = μ′₂. Then 𝒩_s(T) = N^{shift}_s(T) if and only if
G_T = E_s · 𝒩_s(T). Without excess overlap E_s ≠ 0, so
`MacdonaldFlow.macPair_eq_endpointFactor_mul_shiftNumerator` allows cancelling E_s. The equivalence
holds also when G_T = 0. -/
theorem clearedNumerator_eq_shiftNumerator_iff (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hs : μ.size + ν.size = lam.size) (hn : ν ≤ lam)
    (ho : ¬ ExcessOverlap ν lam (μ.colLen 1)) :
    clearedNumerator P μ ν lam = shiftNumerator P μ ν lam ↔
      macPair macQ macT P μ ν lam = endpointFactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam := by
  rw [macPair_eq_endpointFactor_mul_shiftNumerator hP hm hs hn,
    mul_right_inj' (mt endpointFactor_eq_zero_iff.mp ho), eq_comm]

namespace Cone

/-- Let A be a presentation of the tangent cone of a triple with Schur support and nonempty μ, and
let P be a Macdonald family. Then N^{shift}_s(T) = m_μ · K_{𝒱_s}(TC_T). The endpoint identity of
`MacdonaldFlow.Cone.HasAmbientWeights.endpointIdentity` gives G_T = E_s · m_μ · K_{𝒱_s}(TC_T) and
E_s ≠ 0, and `MacdonaldFlow.macPair_eq_endpointFactor_mul_shiftNumerator` gives
G_T = E_s · N^{shift}_s(T). -/
theorem Presentation.shiftNumerator_eq (A : Presentation μ ν lam)
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (h : SchurSupported μ ν lam) :
    shiftNumerator P μ ν lam = coneMonomial μ * A.coneK := by
  have he := A.ambient.endpointIdentity h hm
  apply mul_left_cancel₀ he.endpointFactor_ne_zero
  rw [← macPair_eq_endpointFactor_mul_shiftNumerator hP hm h.size h.diagrams_le.2,
    he.macPair_eq A hP h.size]

/-- Let A be a presentation of the tangent cone of a triple with Schur support and nonempty μ, and
let P be a Macdonald family. Then the three equalities for A and P
(`MacdonaldFlow.Cone.ThreeEqualities`) hold if and only if 𝒩_s(T) = N^{shift}_s(T). This
equality of finite sums is proved for all diagrams by
`MacdonaldFlow.clearedNumerator_eq_shiftNumerator`. -/
theorem Presentation.threeEqualities_iff_numerators (A : Presentation μ ν lam)
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (h : SchurSupported μ ν lam) :
    ThreeEqualities A P ↔ clearedNumerator P μ ν lam = shiftNumerator P μ ν lam := by
  rw [threeEqualities_iff A hP h, and_iff_left (A.ambient.endpointIdentity h hm),
    clearedNumerator_eq_shiftNumerator_iff hP hm h.size h.diagrams_le.2 (h.not_excessOverlap hm)]

/-- Let A be a presentation of the tangent cone of a triple with Schur support and nonempty μ, and
let P be a Macdonald family. If the cleared word identities hold for the nonempty words whose rows
fit the growing columns (`MacdonaldFlow.FittingClearedWords`), then the three equalities for A and
P (`MacdonaldFlow.Cone.ThreeEqualities`) hold. `MacdonaldFlow.fittingClearedWords` proves the
hypothesis for every triple. -/
theorem Presentation.threeEqualities_of_clearedWords (A : Presentation μ ν lam)
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (h : SchurSupported μ ν lam)
    (hc : FittingClearedWords P μ ν lam) : ThreeEqualities A P :=
  A.threeEqualities hP hm h (fittingWordComparisons_iff.mpr hc)

end Cone
end MacdonaldFlow
