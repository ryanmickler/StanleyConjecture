import StanleyConj.MacdonaldFlowStabilization
import StanleyConj.MacdonaldFlowSaturation

/-!
# Reduction of the flow resolution conjecture by stabilization

The formulation in `b5711f0:notes/macdonald_flow_resolution.md`, §9,
permits nonminimal resolutions and imposes no locality condition on the
differential. Thus every prescribed generator away from a single saturated
fibre can be paired with its copy in the next degree on that fibre.
The equality of total characters fixes the missing Euler contribution.
This separates the ordinary resolution problem from a question about
the integral coefficients of the flows.
-/

noncomputable section

open MvPolynomial Geo UnionCorr SymFun Finset

namespace MacdonaldFlow.Cone

variable {μ ν lam : YoungDiagram} {F : FreeTerms}

/-- Evaluate a multiset of homological degrees and refined weights at the
physical torus. Forget ordinary degree only after taking the shifts. -/
def euler (M : Multiset (ℕ × Weight)) : QQt :=
  (M.map fun p => (-1 : QQt) ^ p.1 * macQ ^ p.2 .e1 * macT⁻¹ ^ p.2 .e2).sum

/-- The coefficient condition separated from resolution theory. One signed
list per pair of through margins gives all feasible fibre sums by the
exterior shift. There are no maps of modules in this condition. -/
def FibreExpansion (μ ν lam : YoungDiagram) : Prop :=
  ∃ base : Margins (growingColumns ν lam) → Multiset (ℕ × Weight),
    ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
      ∀ b ∈ fibres μ ν lam, fibreSum P μ ν lam b = coneMonomial μ *
        euler ((base (through b)).map fun p => p + maskShift ν lam b)

/-- One presentation of the cone must both satisfy the ambient identity
for every Macdonald family and admit a finite graded free resolution
of its coordinate ring. The generators need no flow labels at this stage.
On Schur support with nonempty inputs, `ambientSpaceTheorem_holds`
supplies a presentation with the identity. The existence of the
resolution in that presentation is a separate requirement. -/
def ResolvedAmbient (μ ν lam : YoungDiagram) : Prop :=
  ∃ (A : Presentation μ ν lam) (F : FreeTerms),
    Nonempty (FreeTerms.Resolution (addDeg ∘ A.weight) A.ideal F) ∧
    ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P → AmbientIdentity A P

/-- Collecting the generators by their feasible label recovers the Euler
sum on the corresponding fibre. -/
theorem fibreEuler_eq (L : Labelling μ ν lam F) (b : ↥(fibres μ ν lam)) :
    fibreEuler L b.val = euler (FreeTerms.profile L b) := by
  unfold fibreEuler euler FreeTerms.profile
  simp only [← Subtype.ext_iff, Multiset.map_map, sum_eq_multiset_sum]
  rfl

/-- A labelled resolution supplies the coefficient condition without any
use of its differential. -/
theorem HasFlowResolution.fibreExpansion (h : HasFlowResolution μ ν lam) :
    FibreExpansion μ ν lam := by
  obtain ⟨A, G, L, _, ⟨base, he⟩, hr⟩ := h
  refine ⟨base, fun P hP b hb => ?_⟩
  rw [hr P hP b hb, ← he b hb]
  unfold fibreEuler euler
  simp only [Multiset.map_map, sum_eq_multiset_sum]
  rfl

/-- Forgetting all labels gives the geometric inputs by the Euler theorem. -/
theorem HasFlowResolution.resolvedAmbient (h : HasFlowResolution μ ν lam) :
    ResolvedAmbient μ ν lam := by
  obtain ⟨A, G, L, ⟨D⟩, _, hr⟩ := h
  exact ⟨A, G, ⟨D⟩, fun P hP => ambientIdentity_of_resolution D (hr P hP)⟩

/-- The total K-polynomial fixes the last fibre if all other fibre
identities have been verified for the same resolution. -/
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

/-- Given a resolved presentation and a signed list for each pair of
through margins, construct a labelled resolution by adding two-term
identity complexes. Prescribe the shifted lists away from one saturated
fibre. Its direct mask is empty and no other fibre has its through
margins, so the remaining generators may all receive this label.

The ambient identity gives the total Euler sum. Subtracting the verified
fibre sums proves the last identity by `realizesWeights_of_except`.
The construction permits contractible summands and imposes no minimality. -/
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

/-- The stated flow resolution property is equivalent to the ordinary
geometric inputs and the independent numerical condition on through margins.
No positivity, limit dimensions or additional assumptions on the shape enter
this equivalence. -/
theorem hasFlowResolution_iff (μ ν lam : YoungDiagram) :
    HasFlowResolution μ ν lam ↔ ResolvedAmbient μ ν lam ∧ FibreExpansion μ ν lam :=
  ⟨fun h => ⟨h.resolvedAmbient, h.fibreExpansion⟩, fun h =>
    hasFlowResolution_of_expansion h.1 h.2⟩

/-- The all-triples version of stabilization, with exactly the same support
and nonemptiness conditions as the conjecture. -/
theorem flowResolutionConjecture_iff :
    FlowResolutionConjecture ↔ ∀ μ ν lam : YoungDiagram, 0 < μ.size → 0 < ν.size →
      Supported μ ν lam → ResolvedAmbient μ ν lam ∧ FibreExpansion μ ν lam := by
  simp only [FlowResolutionConjecture, hasFlowResolution_iff]

end MacdonaldFlow.Cone
