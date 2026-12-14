import StanleyConj.MacdonaldFlowInteraction
import StanleyConj.MacdonaldFlowDeterminant

/-!
# The endpoint identity

This module proves the endpoint identity, equation (8) of
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4, from the weight balance of the
ambient space. The identity relates the endpoint factor `E_s`, which converts the cleared flow
numerator into the integral Macdonald pairing `G_T := ⟨J_μ J_ν, J_λ⟩_{q,t}`, to the signed monomial
`D_T` of Claim K, which converts the K-polynomial of the tangent cone into `G_T`. With Claim K and
the change of ambient space it shows, for a triple with Schur support and nonempty μ, that the
cleared-numerator formula `G_T = E_s · 𝒩_s(T)` and the cone formula `𝒩_s(T) = m_μ · K_{𝒱_s}(TC_T)`
are equivalent. Here `𝒩_s(T)` is the cleared flow numerator (`MacdonaldFlow.clearedNumerator`) and
`K_{𝒱_s}(TC_T)` is the K-polynomial of a presentation of the tangent cone `TC_T` in the ambient
space `𝒱_s` (`MacdonaldFlow.Cone.Presentation.coneK`). The proof uses no equations of the tangent
cone and no comparison of flow and Pieri weights.

## Main results

* `MacdonaldFlow.Cone.Character.virtual_endpoint`: the identity as an equality of Euler data, for
  `ν ⊆ λ` with `|μ| + |ν| = |λ|` and no excess overlap at level `s`.
* `MacdonaldFlow.Cone.HasAmbientWeights.endpointIdentity_of_not_excessOverlap`: under the same
  hypotheses, weights that satisfy the weight balance give `MacdonaldFlow.Cone.EndpointIdentity`.
* `MacdonaldFlow.Cone.HasAmbientWeights.endpointIdentity`: the same conclusion for a triple with
  Schur support and nonempty μ.
* `MacdonaldFlow.Cone.Presentation.ambientIdentity_iff`: for a presentation of the cone, the cone
  formula holds if and only if `G_T = E_s · 𝒩_s(T)`.
* `MacdonaldFlow.Cone.ambientSpaceTheorem_iff`: the ambient space theorem is equivalent to the
  existence of a presentation together with the cleared-numerator formula.

## Notation

`T = (μ, ν; λ)` is a triple of Young diagrams, `N := |λ|`, `k := |μ|` and `s := μ′₂` is the height
of the second column of μ. Write `u := t⁻¹` and `β := q/t`. For a diagram ρ, `a(ρ)` is the sum of
the arms and `n(ρ)` the sum of the legs of its cells.

* `D_T := (-1)^N q^{a(μ)+a(ν)} t^{n(λ)+N}` is the signed monomial of Claim K
  (`UnionCorr.macClaimKFactor`), and `m_μ := q^{a(μ)} t^{k(k+1)/2}` (`MacdonaldFlow.coneMonomial`).
* `E_s := (B/A) ∏_{i,j} C(h_j, s, Z_i X_j)` is the endpoint factor (`MacdonaldFlow.endpointFactor`),
  where the reversed hook product `B`, the interaction `A`, the correction `C(h, s, v)`, the heights
  `h_j` and the nodes `Z_i`, `X_j` of the growing columns are those of `MacdonaldFlowEndpoint`. It
  is zero exactly when two adjacent columns of `λ/ν` share more than `s` rows, the excess overlap at
  level `s` (`MacdonaldFlow.endpointFactor_eq_zero_iff`, `MacdonaldFlow.ExcessOverlap`).
* A weight has two plane exponents `(a, b)`, standing for the monomial `q^a u^b`, and an ordinary
  degree. For a multiset `M` of weights, `e(M) := ∏_{(a,b) ∈ M} (1 - q^a u^b)`
  (`MacdonaldFlow.Cone.planeEuler`); the ordinary degree is ignored.
* `V_T` is the multiset of tangent weights of the three Hilbert schemes at the monomial ideals
  (`UnionCorr.vtWts`). `D_s` is the multiset of weights `u^p Z_i X_j` of the direct slots, for
  growing columns `i`, `j` and `0 ≤ p < s` (`MacdonaldFlow.Cone.directWeights`). `M` is the multiset
  of mixed hook weights (`MacdonaldFlow.Cone.mixedWeights`). `qD` and `βD` are the weights of
  `End_ℂ(W)`, for `W := I_ν/I_λ`, twisted by `q` and by `β` (`MacdonaldFlow.Cone.endWeights`).
* The weight balance for weights `w` of the coordinates of the ambient space `𝒱_s` is the multiset
  equation `w + M + qD = V_T + D_s + βD` (`MacdonaldFlow.Cone.HasAmbientWeights`). The multiset
  difference `V_T + D_s + βD - qD - M` is `MacdonaldFlow.Cone.ambientWeights`. Under the weight
  balance it is the multiset of the weights `w` (`MacdonaldFlow.Cone.HasAmbientWeights.weights_eq`).
* The endpoint identity is `D_T · e(V_T) = E_s · m_μ · e(V_T + D_s + βD - qD - M)`
  (`MacdonaldFlow.Cone.EndpointIdentity`), equation (8) with the denominators cleared.

## Euler data

A factor in the Euler products can vanish: the weight `u^p Z_i X_j` of a direct slot equals 1 when
two adjacent columns of `λ/ν` overlap in `p + 1` rows. The proof therefore works with Euler data
(`MacdonaldFlow.Cone.Character.EulerData`). The Euler data `rec(x)` of a scalar `x` is `(1, 0)` if
`x = 0` and `(0, x)` otherwise, in the additive group `ℤ × ℚ(q,t)ˣ`
(`MacdonaldFlow.Cone.Character.record`). The Euler data `ε(M)` of a multiset `M` of weights is the
sum of `rec(1 - q^a u^b)` over its weights (`MacdonaldFlow.Cone.Character.euler`). The Euler data of
a virtual character `∑ c_w w` of weights is `∑ c_w rec(1 - w)`. Equal weights with opposite signs
cancel in this group before any scalar is evaluated. An element with first entry zero has a value in
`ℚ(q,t)ˣ`, and every other element has value zero (`MacdonaldFlow.Cone.Character.value`).

## Sources

The endpoint identity (8) and its proof through the virtual characters (9)–(11) are in
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4. The ambient space `𝒱_s` and the
weight balance are in §3 of the same note. The place of this module in the proof is described in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, sections "When can we divide by the
endpoint factor?" and "Proof of the endpoint identity".

## Proof status

`MacdonaldFlow.Cone.Character.virtual_endpoint` and
`MacdonaldFlow.Cone.HasAmbientWeights.endpointIdentity` have no admitted dependencies, according to
the verification record in `notes/inprogress/macdonald_flow_polytope/progress.md`, section "Endpoint
identity". `MacdonaldFlow.Cone.Presentation.threeEqualities`,
`MacdonaldFlow.Cone.Presentation.ambientIdentity_iff` and
`MacdonaldFlow.Cone.ambientSpaceTheorem_iff` use Claim K, whose proof depends on the two cited
theorems of Haiman (`UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat` and
`UnionCorr.haiman2001_theorem_2_monomial_fibre`).
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun Geo

namespace MacdonaldFlow.Cone.Character


variable {μ ν lam : YoungDiagram}

/-- Let `ν ⊆ λ` with `A ≠ 0`. In Euler data, the change from ν to λ of the hook terms of the growing
columns (`MacdonaldFlow.Cone.Character.hookChange`), plus the Euler data of the virtual character
`(T_0 - T_0/β) - (qD - βD)`, where `T_0` is the multiset of the direct-slot weights `u^p Z_i X_j`
with `p < h_j`, plus `∑_{i<j} h_i h_j` copies of `rec(t)`, equals `rec(A)`.
This combines `MacdonaldFlow.Cone.Character.character_identity`, equations (9)–(11) of
`ambient_theorem.md`, §4, with the determinant of each pair term
(`MacdonaldFlow.Cone.Character.antisymmetric_eq`). For growing columns `i < j` the pair term
contributes `h_j` copies of the Euler data of β, which is the power of β in `A`, minus `h_i h_j`
copies of that of `t`, which the added term cancels. -/
theorem character_add_cross (h : ν ≤ lam) (ha : endpointA ν lam ≠ 0) :
    hookChange bin ν lam lam - hookChange bin ν lam ν +
      (fullSum bin ν lam - endChange bin ν lam) +
      (∑ i, ∑ j with i < j, height ν lam i * height ν lam j) • record macT =
    record (endpointA ν lam) := by
  rw [character_identity bin h, record_endpointA ha, sum_smul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_smul, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [antisymmetric_eq h ((column ν lam).strictMono (mem_filter.mp hj).2)]
  unfold height
  abel

/-- The Euler data of the signed monomial `D_T` is `N` copies of the Euler data of `-1`, plus
`a(μ) + a(ν)` copies of that of `q`, plus `n(λ) + N` copies of that of `t`. -/
theorem record_claimK (μ ν lam : YoungDiagram) :
    record (macClaimKFactor μ ν lam) =
      lam.size • record (-1) + (armSum μ + armSum ν) • record macQ +
        (legSum lam + lam.size) • record macT := by
  have he := macClaimKFactor_ne_zero μ ν lam
  rw [macClaimKFactor, macMono_eq] at he ⊢
  rw [record_mul he, record_mul (right_ne_zero_of_mul he),
    record_pow (neg_ne_zero.mpr one_ne_zero), record_pow macQ_ne_zero,
    record_pow macT_ne_zero, add_assoc]

/-- The Euler data of `m_μ` is `a(μ)` copies of the Euler data of `q` plus `k(k+1)/2` copies of that
of `t`. -/
theorem record_coneMonomial (μ : YoungDiagram) :
    record (coneMonomial μ) = armSum μ • record macQ + tri μ.size • record macT := by
  rw [coneMonomial, record_mul (mul_ne_zero (pow_ne_zero _ macQ_ne_zero)
    (pow_ne_zero _ macT_ne_zero)), record_pow macQ_ne_zero, record_pow macT_ne_zero]
  rfl

/-- Let `ν ⊆ λ` with `|μ| + |ν| = |λ|`, and assume there is no excess overlap at level `s = μ′₂`.
Then, in Euler data,
`rec(E_s) + ε(D_s) + rec(m_μ) = rec(D_T) + ε(M) + (ε(qD) - ε(βD))`. This is
equation (8) as an identity of virtual characters. Zero factors, such as those from weights of
`D_s` equal to 1, are counted in the first entry of the Euler data, so the identity holds when some
weight equals 1. It needs neither coordinates of `𝒱_s` nor a presentation of the cone. The proof
combines `MacdonaldFlow.Cone.Character.record_endpointFactor`,
`MacdonaldFlow.Cone.Character.record_endpointB`, `MacdonaldFlow.Cone.Character.character_add_cross`
and the leg count `MacdonaldFlow.Cone.Character.mixedLeg_add_cross`. -/
theorem virtual_endpoint (h : ν ≤ lam) (hs : μ.size + ν.size = lam.size)
    (ho : ¬ ExcessOverlap ν lam (μ.colLen 1)) :
    record (endpointFactor ν lam (μ.colLen 1)) + euler (directWeights ν lam (μ.colLen 1)) +
      record (coneMonomial μ) =
    record (macClaimKFactor μ ν lam) + euler (mixedWeights ν lam) +
      (euler (endWeights ν lam (wt2 1 0)) - euler (endWeights ν lam (wt2 1 1))) := by
  have he : endpointFactor ν lam (μ.colLen 1) ≠ 0 := mt endpointFactor_eq_zero_iff.mp ho
  obtain ⟨hb, ha⟩ := div_ne_zero_iff.mp (left_ne_zero_of_mul he)
  have hu := congrArg (fun n : ℕ => n • record macT) (mixedLeg_add_cross h hs)
  rw [add_smul, add_smul (legSum lam + lam.size)] at hu
  rw [record_endpointFactor he, record_endpointB h hb, ← character_add_cross h ha,
    record_coneMonomial, record_claimK, euler_endChange, add_smul (armSum μ)]
  rw [show mixedLeg ν lam • record macT =
    (legSum lam + lam.size) • record macT +
      (∑ i, ∑ j with i < j, height ν lam i * height ν lam j) • record macT -
      tri μ.size • record macT from eq_sub_iff_add_eq.mpr hu]
  abel

end MacdonaldFlow.Cone.Character

namespace MacdonaldFlow.Cone

open Character

variable {μ ν lam : YoungDiagram}

/-- Let `ν ⊆ λ` with `|μ| + |ν| = |λ|` and no excess overlap at level `s = μ′₂`. If weights `w` of
the coordinates of `𝒱_s` satisfy the weight balance (`MacdonaldFlow.Cone.HasAmbientWeights`), then
the endpoint identity `D_T · e(V_T) = E_s · m_μ · e(V_T + D_s + βD - qD - M)` holds. The weight
balance gives an equality of Euler data. With `MacdonaldFlow.Cone.Character.virtual_endpoint` the
subtracted terms cancel in Euler data, and only then is the equality evaluated, so no Euler factor
`1 - w` with `w = 1` is divided by. Neither equations of the cone nor Schur support are used. -/
theorem HasAmbientWeights.endpointIdentity_of_not_excessOverlap
    {w : Fin (ambientDim μ ν lam) → Weight} (hw : HasAmbientWeights μ ν lam w)
    (h : ν ≤ lam) (hs : μ.size + ν.size = lam.size) (ho : ¬ ExcessOverlap ν lam (μ.colLen 1)) :
    EndpointIdentity μ ν lam := by
  have hm := hw.weights_eq
  unfold HasAmbientWeights at hw
  rw [hm] at hw
  have ha := congrArg euler hw
  simp only [euler_add] at ha
  have hv := virtual_endpoint h hs ho
  have ht :
      record (macClaimKFactor μ ν lam) + euler (vtWts μ ν lam) =
      record (endpointFactor ν lam (μ.colLen 1)) + record (coneMonomial μ) +
        euler (ambientWeights μ ν lam) := by
    rw [eq_sub_iff_add_eq.mpr (eq_sub_iff_add_eq.mpr ha),
      eq_sub_iff_add_eq.mpr (eq_sub_iff_add_eq.mpr hv)]
    abel
  have he := congrArg value ht
  rw [value_add (record_nonneg _) (euler_nonneg _),
    value_add (add_nonneg (record_nonneg _) (record_nonneg _) :
      0 ≤ (record (endpointFactor ν lam (μ.colLen 1)) + record (coneMonomial μ)).1) (euler_nonneg _),
    value_add (record_nonneg _) (record_nonneg _), value_record, value_record, value_record,
    value_euler, value_euler] at he
  exact he

/-- For a triple with Schur support and nonempty μ, weights that satisfy the weight balance
(`MacdonaldFlow.Cone.HasAmbientWeights`) give the endpoint identity (8). Schur support gives `ν ⊆ λ`
and `|μ| + |ν| = |λ|` (`MacdonaldFlow.SchurSupported.diagrams_le`, `MacdonaldFlow.SchurSupported.size`) and
excludes excess overlap (`MacdonaldFlow.SchurSupported.not_excessOverlap`). No comparison of words is
used. This is the form of (8) used by `MacdonaldFlow.Cone.Presentation.threeEqualities` and
`MacdonaldFlow.Cone.Presentation.ambientIdentity_iff`. -/
theorem HasAmbientWeights.endpointIdentity {w : Fin (ambientDim μ ν lam) → Weight}
    (hw : HasAmbientWeights μ ν lam w) (h : SchurSupported μ ν lam) (hm : 0 < μ.size) :
    EndpointIdentity μ ν lam :=
  hw.endpointIdentity_of_not_excessOverlap h.diagrams_le.2 h.size (h.not_excessOverlap hm)

/-- Let `A` be a presentation of the tangent cone of a triple with Schur support and nonempty μ, and
let `P` be a Macdonald family. If the fitting-word comparisons
(`MacdonaldFlow.FittingWordComparisons`) hold, then the three equalities
(`MacdonaldFlow.Cone.ThreeEqualities`) hold for `A` and `P`. The endpoint identity comes from the
weights of `A` by `MacdonaldFlow.Cone.HasAmbientWeights.endpointIdentity`.
`MacdonaldFlow.Cone.Presentation.threeEqualities_holds` proves the conclusion without the word
hypothesis. -/
theorem Presentation.threeEqualities (A : Presentation μ ν lam) {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (h : SchurSupported μ ν lam)
    (hc : FittingWordComparisons P μ ν lam) : ThreeEqualities A P :=
  threeEqualities_of_fittingWords A hP hm h hc (A.ambient.endpointIdentity h hm)

/-- Let `A` be a presentation of the tangent cone of a triple with Schur support and nonempty μ, and
let `P` be a Macdonald family. Then the cone formula `𝒩_s(T) = m_μ · K_{𝒱_s}(TC_T)` for `A` holds if
and only if `G_T = E_s · 𝒩_s(T)`. No word comparison and no resolution is assumed. The proof applies
`MacdonaldFlow.Cone.EndpointIdentity.ambientIdentity_iff` to the endpoint identity of
`MacdonaldFlow.Cone.HasAmbientWeights.endpointIdentity`. -/
theorem Presentation.ambientIdentity_iff (A : Presentation μ ν lam)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (h : SchurSupported μ ν lam) :
    AmbientIdentity A P ↔ macPair macQ macT P μ ν lam =
      endpointFactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam :=
  (A.ambient.endpointIdentity h hm).ambientIdentity_iff A hP h.size

/-- The ambient space theorem (`MacdonaldFlow.Cone.AmbientSpaceTheorem`) holds if and only if, for
every triple with Schur support and nonempty μ and ν, the tangent cone has a presentation and
`G_T = E_s · 𝒩_s(T)` for every Macdonald family. This separates the geometric part, the existence of
a presentation, from the algebraic part, the cleared-numerator formula. They are proved by
`MacdonaldFlow.Cone.nonempty_presentation` and `MacdonaldFlow.Cone.Presentation.threeEqualities_holds`,
which give `MacdonaldFlow.Cone.ambientSpaceTheorem_holds`. -/
theorem ambientSpaceTheorem_iff :
    AmbientSpaceTheorem ↔ ∀ μ ν lam : YoungDiagram,
      0 < μ.size → 0 < ν.size → SchurSupported μ ν lam →
      Nonempty (Presentation μ ν lam) ∧
        ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
          macPair macQ macT P μ ν lam =
            endpointFactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam := by
  constructor
  · intro ha μ ν lam hm hn h
    obtain ⟨A, hA⟩ := ha μ ν lam hm hn h
    exact ⟨⟨A⟩, fun P hP => (A.ambientIdentity_iff hP hm h).mp (hA P hP)⟩
  · intro ha μ ν lam hm hn h
    obtain ⟨⟨A⟩, hA⟩ := ha μ ν lam hm hn h
    exact ⟨A, fun P hP => (A.ambientIdentity_iff hP hm h).mpr (hA P hP)⟩

end MacdonaldFlow.Cone
