import StanleyConj.MacdonaldFlowInteraction
import StanleyConj.MacdonaldFlowDeterminant

/-!
# The endpoint identity for the union tangent cone

Equation (8) of `879bab1:notes/macdonald_flow_tangent_cone.md`, §4,
follows from the prescribed ambient weights at every contained skew diagram
of the correct size and with no excess overlap. On Schur support, the
overlap bound follows from the Pieri rule. This proof uses neither a
choice of cone equations nor the comparison of the flow and Pieri weights.
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun Geo

namespace MacdonaldFlow.Cone.Character


variable {μ ν lam : YoungDiagram}

/-- The antisymmetric contribution in (11) restores the β power of
the interaction. The remaining t exponent counts pairs of skew boxes
in distinct columns. -/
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

/-- The signed monomial of Claim K, with both arm sums displayed. -/
theorem record_claimK (μ ν lam : YoungDiagram) :
    record (macClaimKFactor μ ν lam) =
      lam.size • record (-1) + (armSum μ + armSum ν) • record macQ +
        (legSum lam + lam.size) • record macT := by
  have he := macClaimKFactor_ne_zero μ ν lam
  rw [macClaimKFactor, macMono_eq] at he ⊢
  rw [record_mul he, record_mul (right_ne_zero_of_mul he),
    record_pow (neg_ne_zero.mpr one_ne_zero), record_pow macQ_ne_zero,
    record_pow macT_ne_zero, add_assoc]

/-- The monomial multiplying the cone numerator in the new presentation. -/
theorem record_coneMonomial (μ : YoungDiagram) :
    record (coneMonomial μ) = armSum μ • record macQ + tri μ.size • record macT := by
  rw [coneMonomial, record_mul (mul_ne_zero (pow_ne_zero _ macQ_ne_zero)
    (pow_ne_zero _ macT_ne_zero)), record_pow macQ_ne_zero, record_pow macT_ne_zero]
  rfl

/-- Equation (8) on the virtual difference of ambient spaces. Multiplicities
of trivial slots are recorded separately, so this identity makes sense
without choosing either new coordinates or a cone presentation. -/
theorem virtual_endpoint (h : ν ≤ lam) (hs : μ.size + ν.size = lam.size)
    (ho : ¬ ExcessOverlap ν lam (μ.colLen 1)) :
    record (prefactor ν lam (μ.colLen 1)) + euler (directWeights ν lam (μ.colLen 1)) +
      record (coneMonomial μ) =
    record (macClaimKFactor μ ν lam) + euler (mixedWeights ν lam) +
      (euler (endWeights ν lam (wt2 1 0)) - euler (endWeights ν lam (wt2 1 1))) := by
  have he : prefactor ν lam (μ.colLen 1) ≠ 0 := mt prefactor_eq_zero_iff.mp ho
  obtain ⟨hb, ha⟩ := div_ne_zero_iff.mp (left_ne_zero_of_mul he)
  have hu := congrArg (fun n : ℕ => n • record macT) (mixedLeg_add_cross h hs)
  rw [add_smul, add_smul (legSum lam + lam.size)] at hu
  rw [record_prefactor he, record_endpointB h hb, ← character_add_cross h ha,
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

/-- For ν ⊆ λ with |λ| = |μ| + |ν| and no excess overlap, the ambient
weight balance implies the scalar identity (8). Pass first to the
additive record of Euler factors, so common terms cancel before
specialization. Evaluate the resulting equality only after the
subtractions have been removed. This avoids division by Euler
factors of weight one. No equations of the cone or Schur support
are needed. -/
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
      record (prefactor ν lam (μ.colLen 1)) + record (coneMonomial μ) +
        euler (ambientWeights μ ν lam) := by
    rw [eq_sub_iff_add_eq.mpr (eq_sub_iff_add_eq.mpr ha),
      eq_sub_iff_add_eq.mpr (eq_sub_iff_add_eq.mpr hv)]
    abel
  have he := congrArg value ht
  rw [value_add (record_nonneg _) (euler_nonneg _),
    value_add (add_nonneg (record_nonneg _) (record_nonneg _) :
      0 ≤ (record (prefactor ν lam (μ.colLen 1)) + record (coneMonomial μ)).1) (euler_nonneg _),
    value_add (record_nonneg _) (record_nonneg _), value_record, value_record, value_record,
    value_euler, value_euler] at he
  exact he

/-- On Schur support with nonempty first input, (8) follows from the
ambient character alone. No comparison of words is used. -/
theorem HasAmbientWeights.endpointIdentity {w : Fin (ambientDim μ ν lam) → Weight}
    (hw : HasAmbientWeights μ ν lam w) (h : Supported μ ν lam) (hm : 0 < μ.size) :
    EndpointIdentity μ ν lam :=
  hw.endpointIdentity_of_not_excessOverlap h.diagrams_le.2 h.size (h.not_excessOverlap hm)

/-- For a nonempty first input on Schur support, the prescribed weights
of A imply the endpoint identity. The fitting-word comparisons then
give all three equalities. `Presentation.triangle_holds` in
`MacdonaldFlowLatticeTriangle` also discharges the word hypothesis. -/
theorem Presentation.triangle (A : Presentation μ ν lam) {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (h : Supported μ ν lam)
    (hc : FittingWordComparisons P μ ν lam) : Triangle A P :=
  triangle_of_fittingWords A hP hm h hc (A.ambient.endpointIdentity h hm)

/-- In the prescribed embedding the lower edge of the triangle is
equivalent to the physical pairing formula, without assuming any word
comparison or a resolution. -/
theorem Presentation.ambientIdentity_iff (A : Presentation μ ν lam)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (h : Supported μ ν lam) :
    AmbientIdentity A P ↔ macPair macQ macT P μ ν lam =
      prefactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam :=
  (A.ambient.endpointIdentity h hm).ambientIdentity_iff A hP h.size

/-- Separate the geometric and algebraic parts of the ambient theorem
on Schur support with nonempty inputs. A presentation gives the
endpoint identity, so the remaining comparison is exactly the
pairing formula with its prefactor. These two parts are proved in
`MacdonaldFlowPresentation` and `MacdonaldFlowLatticeTriangle`
respectively. -/
theorem ambientSpaceTheorem_iff :
    AmbientSpaceTheorem ↔ ∀ μ ν lam : YoungDiagram,
      0 < μ.size → 0 < ν.size → Supported μ ν lam →
      Nonempty (Presentation μ ν lam) ∧
        ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
          macPair macQ macT P μ ν lam =
            prefactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam := by
  constructor
  · intro ha μ ν lam hm hn h
    obtain ⟨A, hA⟩ := ha μ ν lam hm hn h
    exact ⟨⟨A⟩, fun P hP => (A.ambientIdentity_iff hP hm h).mp (hA P hP)⟩
  · intro ha μ ν lam hm hn h
    obtain ⟨⟨A⟩, hA⟩ := ha μ ν lam hm hn h
    exact ⟨A, fun P hP => (A.ambientIdentity_iff hP hm h).mpr (hA P hP)⟩

end MacdonaldFlow.Cone
