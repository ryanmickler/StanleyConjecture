import StanleyConj.MacdonaldFlowComponentEndpoint
import StanleyConj.MacdonaldFlowGapInsertion
import StanleyConj.MacdonaldFlowSliceComparison
import StanleyConj.UnionMacTorRestriction

/-!
# The component-equivariant polytope formula under graded slice comparison

Source: `notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md`,
§§1–4, 19 December 2026. `GapComparison` isolates the geometric input of
the written proof. It requires inserted diagrams and stable graded ring
isomorphisms with ambient weight balance at each gap. It assumes neither
a Macdonald identity nor an equality of K-polynomials. The theorem
`MacdonaldFlow.Component.exists_sliceTransport` in
`MacdonaldFlowSliceTransport` supplies this comparison for the selected grading.

The left side is the Laurent restriction of `UnionCorr.equivariantMacPair`.
The theorem also applies after the geometric Weyl action on both lattice
maps. At the physical point we need no slice comparison.
-/

noncomputable section

open Finset Geo SymFun UnionCorr UnionCorr.MonSymm

namespace MacdonaldFlow.Component

variable {ι : Type} [Fintype ι] {μ ν lam : YoungDiagram}
  {L : Type*} {A : TangentCoordinates μ ν lam} (D : ConeGrading A L)
  (π : (L →₀ ℤ) →+ (ι → ℤ)) (a : Fin (growingColumns ν lam) → ι → ℤ)
  {P : YoungDiagram → SymFun QQt}

/-- The geometric hypothesis of the component formula. At every gap vector
the regraded cone and an inserted flow presentation agree up to free
variables, with the two ambient lists balanced by J + U and C + P.
For successive gaps a column in component b has label `gapPrefix b`. -/
def GapComparison : Prop :=
  ∀ g : ι → ℕ, ∃ (ν' lam' : YoungDiagram) (B : Cone.Presentation μ ν' lam'),
    Inserted ν lam ν' lam' a g ∧ ν' ≤ lam' ∧
    StableComparison (regraded D π g) A.coneIdeal (addDeg ∘ B.weight) B.ideal
      (shifted g ((normals μ ν lam a).missing + (normals μ ν lam a).orbitDual))
      (shifted g ((normals μ ν lam a).nested + (normals μ ν lam a).high))

/-- Component-equivariant polytope sum, equation (1) after clearing
the explicit Euler denominator. Interpolation takes place before division. -/
theorem polytope_sum_cleared (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hs : SchurSupported μ ν lam) (h : GapComparison D π a) :
    bottom μ (normals μ ν lam a) * character D D.physical π =
      top μ ν lam (normals μ ν lam a) * numerator P μ ν lam a := by
  apply gap_ext
  intro g
  obtain ⟨ν', lam', B, hcol, hle, hc⟩ := h g
  have hi := StairTC.isHomogeneousIdeal_comp D.weight (specialize D.physical π g)
    A.coneIdeal D.homogeneous
  have he := hc.eval hi B.homogeneous
  have hf := (B.threeEqualities_of_not_excessOverlap hP hm (hcol.size hs hle) hle
    (hcol.not_excessOverlap (hs.not_excessOverlap hm))).flow_cone
  unfold Cone.AmbientIdentity Cone.Presentation.coneK at hf
  rw [bottom, top, map_mul, map_mul, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
    atGap_euler, atGap_euler, atGap_character_eq_kEval D π hs.size,
    hcol.atGap_numerator, hf]
  change coneMonomial μ * _ * (macClaimKFactor μ ν lam * _) =
    macClaimKFactor μ ν lam * _ * (coneMonomial μ * _)
  linear_combination coneMonomial μ * macClaimKFactor μ ν lam * he

/-- The rational function field of the component ratios over ℚ(q,t). -/
abbrev Ratios (ι : Type) := FractionRing (Laurent ι)

/-- Include Laurent polynomials in their fraction field. -/
abbrev includeLaurent {ι : Type} := algebraMap (Laurent ι) (Ratios ι)

/-- Endpoint (3) with the Claim K normalization of the original triple. -/
def endpoint (μ ν lam : YoungDiagram) (a : Fin (growingColumns ν lam) → ι → ℤ) : Ratios ι :=
  includeLaurent (top μ ν lam (normals μ ν lam a)) /
    includeLaurent (bottom μ (normals μ ν lam a))

/-- The equivariant Macdonald coefficient restricted to the component
ratios equals the endpoint times the signed lattice sum under the graded
slice hypothesis. The equality is in the fraction field of the Laurent ring. -/
theorem polytope_sum (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hs : SchurSupported μ ν lam) (h : GapComparison D π a) :
    includeLaurent (character D D.physical π) =
      endpoint μ ν lam a * includeLaurent (numerator P μ ν lam a) := by
  have hn := (map_ne_zero_iff includeLaurent
    (IsFractionRing.injective (Laurent ι) (Ratios ι))).mpr (bottom_ne_zero μ ν lam a)
  rw [endpoint, div_mul_eq_mul_div, eq_div_iff hn, mul_comm, ← map_mul, ← map_mul,
    polytope_sum_cleared D π a hP hm hs h]

/-- The same polytope computes every geometric Weyl translate of the pair
of lattice maps. No invariance of the individual summands is required. -/
theorem polytope_sum_weyl {S : Subgroup (linSymm A.coneIdeal)}
    (E : WeylGrading S D.weight) (w : geometricWeylGroup S)
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (hs : SchurSupported μ ν lam)
    (h : GapComparison D π a) :
    includeLaurent (character D ((specializationAction E.action).smul w D.physical)
      ((specializationAction E.action).smul w π)) =
      endpoint μ ν lam a * includeLaurent (numerator P μ ν lam a) := by
  rw [character_weyl, polytope_sum D π a hP hm hs h]

/-- At gap zero the ordinary endpoint times the lattice sum computes the
GSG specialization for every cone grading. No graded slice hypothesis,
positivity of the Littlewood–Richardson coefficient or nonzero endpoint
is required. -/
theorem physical_polytope_sum (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size)
    (hs : μ.size + ν.size = lam.size) (hn : ν ≤ lam) :
    atGap 0 (character D D.physical π) =
      endpointFactor ν lam (μ.colLen 1) * atGap 0 (numerator P μ ν lam a) := by
  have hz : specialize D.physical π 0 = D.physical := by
    ext γ i
    simp [specialize, shift]
  rw [atGap_character, hz, evalEquivariantMacPair_physical D hP,
    atGap_zero_numerator, macPair_eq_endpointFactor_mul_latticeSum hP hm hs hn]


/-- With no extra component characters the formula holds as a Laurent
polynomial for every cone grading, including the one-component case.
This uses the physical endpoint and requires no slice comparison. -/
theorem trivial_polytope_sum (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size)
    (hs : μ.size + ν.size = lam.size) (hn : ν ≤ lam) :
    character D D.physical (0 : (L →₀ ℤ) →+ (ι → ℤ)) =
      algebraMap QQt (Laurent ι) (endpointFactor ν lam (μ.colLen 1)) *
        numerator P μ ν lam (0 : Fin (growingColumns ν lam) → ι → ℤ) := by
  apply gap_ext
  intro g
  have hc : specialize D.physical (0 : (L →₀ ℤ) →+ (ι → ℤ)) g = D.physical := by
    ext γ i
    simp [specialize]
  have hz : Inserted ν lam ν lam 0 g := ⟨rfl, by simp, by simp, by simp⟩
  rw [atGap_character, hc, evalEquivariantMacPair_physical D hP, map_mul, AlgHom.commutes,
    hz.atGap_numerator, macPair_eq_endpointFactor_mul_latticeSum hP hm hs hn]
  rfl

section Tor

open ConeTor
open scoped TensorProduct

variable {Λ : Type} (C : ConeGrading A Λ) {S : Subgroup (linSymm A.coneIdeal)}
  (E : DiagonalLattice S C.weight)

/-- Signed alternating multiplicities in the restriction of the full
stabilizer's Koszul Tor groups. Index n is complementary to homological degree. -/
def torCoefficient (γ : Λ →₀ ℤ) : QQt :=
  macClaimKFactor μ ν lam *
    ((∑ n ∈ range (Fintype.card A.Coord + 1), (-1 : ℤ) ^ (Fintype.card A.Coord - n) *
      (chars E).mult (hRep S n) γ : ℤ) : QQt)

/-- Tor multiplicities give the library equivariant coefficient before
any plane or gap specialization. -/
theorem torCoefficient_eq (hs : μ.size + ν.size = lam.size) :
    torCoefficient C E = ⇑(equivariantMacPair C) := by
  funext γ
  rw [torCoefficient, tor_mult_eq_kPoly E C.positive, equivariantMacPair_apply C hs.symm]

/-- The same signed Tor coefficients expand the restriction of the GSG
class and compute the component Laurent polynomial by the polytope sum.
The second identity uses the graded comparison, the first does not. -/
theorem restrict_macdonaldClass_polytope_sum (ρ : (Λ →₀ ℤ) →+ (ι → ℤ))
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (hs : SchurSupported μ ν lam)
    (h : GapComparison C ρ a) :
    restrictQt S (macdonaldClass A) = ∑ᶠ γ, torCoefficient C E γ ⊗ₜ[ℤ] weightLine E γ ∧
    includeLaurent (∑ᶠ γ, AddMonoidAlgebra.single (ρ γ)
      (torCoefficient C E γ * (macQ ^ C.physical γ .e1 * macT⁻¹ ^ C.physical γ .e2))) =
      endpoint μ ν lam a * includeLaurent (numerator P μ ν lam a) := by
  rw [torCoefficient_eq C E hs.size]
  refine ⟨restrict_macdonaldClass C E, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := (equivariantMacPair C).support)]
  · exact polytope_sum C ρ a hP hm hs h
  · intro γ hγ
    apply Finsupp.mem_support_iff.mpr
    intro hz
    exact hγ (by simp [hz])

end Tor


/-- The remaining geometric compatibility for the canonical gaps. The
inserted diagrams and their presentations already exist. This asks for
stable graded isomorphisms and ambient weight balance, with no hypothesis
about the polytope sum, the Macdonald family or K-polynomials. -/
def SliceTransport (ρ : (L →₀ ℤ) →+ (Gap ν lam → ℤ)) : Prop :=
  let N := normals μ ν lam (labels ν lam)
  ∀ (g : Gap ν lam → ℕ) (B : Cone.Presentation μ (expand g ν) (expand g lam)),
    StableComparison (regraded D ρ g) A.coneIdeal (addDeg ∘ B.weight) B.ideal
      (shifted g (N.missing + N.orbitDual)) (shifted g (N.nested + N.high))

/-- The canonical gap construction supplies every input to the general
comparison except transport of the graded slice. -/
theorem gapComparison_of_sliceTransport (ρ : (L →₀ ℤ) →+ (Gap ν lam → ℤ))
    (hm : 0 < μ.size) (hn : 0 < ν.size) (hs : SchurSupported μ ν lam)
    (h : SliceTransport D ρ) : GapComparison D ρ (labels ν lam) := by
  intro g
  obtain ⟨B⟩ := presentation_expand g hm hn hs
  exact ⟨_, _, B, inserted_expand g hs.diagrams_le.2, expand_le g hs.diagrams_le.2, h g B⟩

/-- Equation (1) for the actual cuts of the skew diagram, conditional on
the graded comparison for the given GSG grading. -/
theorem component_polytope_sum (ρ : (L →₀ ℤ) →+ (Gap ν lam → ℤ))
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (hn : 0 < ν.size)
    (hs : SchurSupported μ ν lam) (h : SliceTransport D ρ) :
    includeLaurent (character D D.physical ρ) =
      endpoint μ ν lam (labels ν lam) * includeLaurent (numerator P μ ν lam (labels ν lam)) :=
  polytope_sum D ρ _ hP hm hs (gapComparison_of_sliceTransport D ρ hm hn hs h)

/-- When the skew shape has no separating cut, both the gap character
and the kernel are untwisted. The physical endpoint suffices without a
transport hypothesis. -/
theorem noGap_polytope_sum [IsEmpty (Gap ν lam)] (ρ : (L →₀ ℤ) →+ (Gap ν lam → ℤ))
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (hs : SchurSupported μ ν lam) :
    character D D.physical ρ =
      algebraMap QQt (Laurent (Gap ν lam)) (endpointFactor ν lam (μ.colLen 1)) *
        numerator P μ ν lam (labels ν lam) := by
  have hρ : ρ = 0 := by ext γ b; exact isEmptyElim b
  have ha : labels ν lam = 0 := by funext i b; exact isEmptyElim b
  rw [hρ, ha]
  exact trivial_polytope_sum D hP hm hs.size hs.diagrams_le.2

end MacdonaldFlow.Component
