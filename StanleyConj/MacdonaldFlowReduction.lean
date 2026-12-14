import StanleyConj.MacdonaldFlowStabilization
import StanleyConj.MacdonaldFlowSaturation

/-!
# Reduction of the flow resolution property to two conditions

The flow resolution property of a triple T = (μ, ν; λ)
(`MacdonaldFlow.Cone.HasFlowResolution`) asks for a finite graded free resolution
of the coordinate ring of the tangent cone of the union correspondence in a
graded presentation, with generators labelled by the fibres of the flow
polytope, such that the labelling satisfies the exterior condition and the
labelled generators of each fibre have the alternating character prescribed by
the flows in it. The flow resolution conjecture
(`MacdonaldFlow.Cone.FlowResolutionConjecture`) asserts this property for every
triple with nonempty inputs and Schur support. The written proof in
`notes/inprogress/macdonald_flow_polytope/stabilization.md`, §§3–5,
uses this reduction. `MacdonaldFlowDiagramCriterion` records the remaining
Lean hypotheses.

This module proves that, for each triple, the flow resolution property holds if
and only if two conditions hold (`MacdonaldFlow.Cone.hasFlowResolution_iff`):

* `MacdonaldFlow.Cone.ResolvedAmbient`: some presentation satisfies the identity
  𝒩_s(T) = m_μ · K_{𝒱_s}(TC_T) for every Macdonald family and has a finite graded
  free resolution, without labels;
* `MacdonaldFlow.Cone.FibreExpansion`: there is one multiset of homological
  degrees and weights for each pair of through margins such that, for every
  Macdonald family, every fibre sum is m_μ times the alternating character of
  that multiset shifted by the exterior shift of the direct mask of the fibre.
  This condition involves no maps of modules.

## Notation

* 𝒩_s(T) is the cleared numerator, m_μ := q^{a(μ)} t^{|μ|(|μ|+1)/2}
  (`MacdonaldFlow.coneMonomial`), and K_{𝒱_s}(TC_T) is the K-polynomial of the
  tangent cone in a presentation, as in `MacdonaldFlowThreeEqualities`.
* The fibres, fibre sums (`MacdonaldFlow.Cone.fibreSum`), through margins and
  exterior shifts (`MacdonaldFlow.Cone.maskShift`) are defined in
  `MacdonaldFlowCone`.
* For a multiset M of pairs (i, γ) of a homological degree and a weight, its
  alternating character (`MacdonaldFlow.Cone.alternatingCharacter`) is the sum of
  (−1)^i q^a u^b over M, where (a, b) are the plane exponents of γ and u = t⁻¹.

## Main results

* `MacdonaldFlow.Cone.realizesWeights_of_except`: given a resolution in a
  presentation satisfying the ambient identity and a labelling, if the fibre
  identities hold at all fibres except one, they hold at that fibre too.
* `MacdonaldFlow.Cone.hasFlowResolution_of_expansion`: the two conditions imply
  the flow resolution property. The proof adds identity pairs, that is,
  direct summands A(−a) → A(−a) with identity differential
  (`MacdonaldFlow.FreeTerms.prescribe_profiles`), labels all remaining generators
  by the fibre of `MacdonaldFlow.Cone.exists_saturated`, and applies
  `MacdonaldFlow.Cone.realizesWeights_of_except`. The resolution obtained is not
  minimal.
* `MacdonaldFlow.Cone.hasFlowResolution_iff` and
  `MacdonaldFlow.Cone.flowResolutionConjecture_iff`: the equivalence for one
  triple, and for all triples with nonempty inputs and Schur support.

## Sources

`notes/inprogress/macdonald_flow_polytope/stabilization.md`, §§2–3, and
`notes/inprogress/macdonald_flow_polytope/one_vertex_resolution.md`, §9, "The
flow resolution conjecture".
-/

noncomputable section

open MvPolynomial Geo UnionCorr SymFun Finset

namespace MacdonaldFlow.Cone

variable {μ ν lam : YoungDiagram} {F : FreeTerms}

/-- The alternating character of a multiset M of pairs (i, γ) of a homological
degree and a weight: the sum of (−1)^i q^a u^b over M, where (a, b) are the plane
exponents of γ and u = t⁻¹. The ordinary degree of γ is ignored. -/
def alternatingCharacter (M : Multiset (ℕ × Weight)) : QQt :=
  (M.map fun p => (-1 : QQt) ^ p.1 * macQ ^ p.2 .e1 * macT⁻¹ ^ p.2 .e2).sum

/-- The fibre expansion condition for a triple: there is a multiset of pairs
(homological degree, weight) for each pair of through margins such that, for
every Macdonald family P and every fibre b, the fibre sum of b equals m_μ times
the alternating character of the multiset at the through margins of b, with
every pair shifted by the exterior shift of b. The condition involves no maps
of modules. -/
def FibreExpansion (μ ν lam : YoungDiagram) : Prop :=
  ∃ base : Margins (growingColumns ν lam) → Multiset (ℕ × Weight),
    ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
      ∀ b ∈ fibres μ ν lam, fibreSum P μ ν lam b = coneMonomial μ *
        alternatingCharacter ((base (through b)).map fun p => p + maskShift ν lam b)

/-- The resolved ambient condition for a triple: there is a presentation A such
that the identity 𝒩_s(T) = m_μ · K_{𝒱_s}(TC_T) holds for every Macdonald family
and the quotient ring of A has a finite graded free resolution. No labels are
required. On Schur support with nonempty inputs,
`MacdonaldFlow.Cone.ambientSpaceTheorem_holds` gives a presentation with the
identity. The existence of the resolution is a separate condition
(`MacdonaldFlow.Cone.GradedResolutionTheorem`, an explicit hypothesis). -/
def ResolvedAmbient (μ ν lam : YoungDiagram) : Prop :=
  ∃ (A : Presentation μ ν lam) (F : FreeTerms),
    Nonempty (FreeTerms.Resolution (addDeg ∘ A.weight) A.ideal F) ∧
    ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P → AmbientIdentity A P

/-- The alternating character of the generators with label b equals the
alternating character of the profile of b. -/
theorem fibreEuler_eq (L : Labelling μ ν lam F) (b : ↥(fibres μ ν lam)) :
    fibreEuler L b.val = alternatingCharacter (FreeTerms.profile L b) := by
  unfold fibreEuler alternatingCharacter FreeTerms.profile
  simp only [← Subtype.ext_iff, Multiset.map_map, sum_eq_multiset_sum]
  rfl

/-- The flow resolution property implies the fibre expansion condition. The proof
uses the labels and the exterior condition, not the differential. -/
theorem HasFlowResolution.fibreExpansion (h : HasFlowResolution μ ν lam) :
    FibreExpansion μ ν lam := by
  obtain ⟨A, G, L, _, ⟨base, he⟩, hr⟩ := h
  refine ⟨base, fun P hP b hb => ?_⟩
  rw [hr P hP b hb, ← he b hb]
  unfold fibreEuler alternatingCharacter
  simp only [Multiset.map_map, sum_eq_multiset_sum]
  rfl

/-- The flow resolution property implies the resolved ambient condition. The
labelled resolution, without its labels, is the resolution, and the fibre
identities sum to the ambient identity. -/
theorem HasFlowResolution.resolvedAmbient (h : HasFlowResolution μ ν lam) :
    ResolvedAmbient μ ν lam := by
  obtain ⟨A, G, L, ⟨D⟩, _, hr⟩ := h
  exact ⟨A, G, ⟨D⟩, fun P hP => ambientIdentity_of_resolution D (hr P hP)⟩

/-- Let A be a presentation satisfying the ambient identity for P, D a resolution
of its quotient ring and L a labelling of the generators of D. If the fibre
identity holds at every fibre except one fibre c, then it holds at c, so L
realizes the weights for P. The proof subtracts the other fibre identities from
the ambient identity, which `MacdonaldFlow.FreeTerms.Resolution.kEval_eq_sum`
expresses as a sum over all generators. -/
theorem realizesWeights_of_except {A : Presentation μ ν lam}
    {P : YoungDiagram → SymFun QQt} (h : AmbientIdentity A P)
    (D : FreeTerms.Resolution (addDeg ∘ A.weight) A.ideal F)
    (L : Labelling μ ν lam F) (c : ↥(fibres μ ν lam))
    (he : ∀ b ∈ fibres μ ν lam, b ≠ c.val →
      fibreSum P μ ν lam b = coneMonomial μ * fibreEuler L b) :
    RealizesWeights L P := by
  have ht : ∑ b ∈ fibres μ ν lam, fibreSum P μ ν lam b =
      ∑ b ∈ fibres μ ν lam, coneMonomial μ * fibreEuler L b := by
    rw [sum_fibreSum, ← mul_sum]
    unfold AmbientIdentity Presentation.coneK at h
    rw [h, D.kEval_eq_sum A.positive]
    exact congrArg (coneMonomial μ * ·) (sum_fiberwise_of_maps_to
      (g := fun g => (L g).val) (fun g _ => (L g).property) _).symm
  intro b hb
  by_cases hbc : b = c.val
  · subst b
    rw [← sum_erase_add _ _ c.property, ← sum_erase_add _ (fun b => coneMonomial μ *
      fibreEuler L b) c.property] at ht
    have ht' : ∑ b ∈ (fibres μ ν lam).erase c.val, fibreSum P μ ν lam b =
        ∑ b ∈ (fibres μ ν lam).erase c.val, coneMonomial μ * fibreEuler L b :=
      sum_congr rfl fun b h' => he b (mem_erase.mp h').2 (mem_erase.mp h').1
    rw [ht'] at ht
    exact add_left_cancel ht
  · exact he b hb hbc

/-- The resolved ambient condition and the fibre expansion condition imply the
flow resolution property. Starting with the resolution of the first condition,
add identity pairs so that the generators at every fibre other than the
fibre c of `MacdonaldFlow.Cone.exists_saturated` form the shifted multisets of
the second condition (`MacdonaldFlow.FreeTerms.prescribe_profiles`). All other
generators receive the label c. Since c has empty direct mask and is the only
fibre with its through margins, the exterior condition holds.
`MacdonaldFlow.Cone.realizesWeights_of_except` gives the fibre identity at c.
The resolution obtained contains identity pairs and is not minimal. -/
theorem hasFlowResolution_of_expansion (ha : ResolvedAmbient μ ν lam)
    (hw : FibreExpansion μ ν lam) : HasFlowResolution μ ν lam := by
  classical
  obtain ⟨A, E, ⟨D⟩, he⟩ := ha
  obtain ⟨base, hbase⟩ := hw
  obtain ⟨c, hc, hu⟩ := exists_saturated μ ν lam
  let M := fun b : ↥(fibres μ ν lam) =>
    (base (through b.val)).map (fun p => p + maskShift ν lam b.val)
  obtain ⟨G, L, ⟨D'⟩, hp⟩ := FreeTerms.prescribe_profiles D c M
  refine ⟨A, G, L, ⟨D'⟩, ?_, ?_⟩
  · refine ⟨fun m => if m = through c.val then FreeTerms.profile L c else base m, ?_⟩
    intro b hb
    have eq : (G.generators.filter fun g => (L g).val = b).val.map
        (fun g => (g.1, G.shift g.1 g.2)) = FreeTerms.profile L ⟨b,hb⟩ := by
      simp only [FreeTerms.profile, Subtype.ext_iff]
    rw [eq]
    by_cases ht : through b = through c.val
    · have hbc := hu b hb ht
      subst b
      simp [maskShift_zero hc]
    · simp only [ht, ↓reduceIte]
      exact hp ⟨b,hb⟩ (fun h => ht (congrArg (fun z => through z.val) h))
  · intro P hP
    apply realizesWeights_of_except (he P hP) D' L c
    intro b hb hbc
    have hne : (⟨b,hb⟩ : ↥(fibres μ ν lam)) ≠ c := fun h => hbc (congrArg Subtype.val h)
    rw [hbase P hP b hb, show fibreEuler L b = _ from fibreEuler_eq L ⟨b,hb⟩, hp _ hne]

/-- For every triple, the flow resolution property holds if and only if the
resolved ambient condition and the fibre expansion condition hold. There is no
hypothesis on the triple. -/
theorem hasFlowResolution_iff (μ ν lam : YoungDiagram) :
    HasFlowResolution μ ν lam ↔ ResolvedAmbient μ ν lam ∧ FibreExpansion μ ν lam :=
  ⟨fun h => ⟨h.resolvedAmbient, h.fibreExpansion⟩, fun h =>
    hasFlowResolution_of_expansion h.1 h.2⟩

/-- The flow resolution conjecture holds if and only if the resolved ambient
condition and the fibre expansion condition hold for every triple with nonempty
inputs and Schur support. -/
theorem flowResolutionConjecture_iff :
    FlowResolutionConjecture ↔ ∀ μ ν lam : YoungDiagram, 0 < μ.size → 0 < ν.size →
      SchurSupported μ ν lam → ResolvedAmbient μ ν lam ∧ FibreExpansion μ ν lam := by
  simp only [FlowResolutionConjecture, hasFlowResolution_iff]

end MacdonaldFlow.Cone
