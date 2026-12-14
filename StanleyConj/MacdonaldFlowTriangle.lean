import StanleyConj.MacdonaldFlowClearing
import StanleyConj.MacdonaldFlowCone
import StanleyConj.GenLinearCone
import StanleyConj.MacAtZero

/-!
# The integral Macdonald pairing, the union tangent cone and the flow polytope

We use `879bab1:notes/macdonald_flow_tangent_cone.md`, §§1–4, (1)–(8).
The pairing and the relative cone restriction agree up to the signed monomial
in Claim K. The Pieri weights give a lattice sum for this value on every triple.
The physical edge weights instead give the cleared numerator in (2).
Here we use the reduction to `FittingWordComparisons`. The unconditional
comparison is `MacdonaldFlow.macPair_eq_flowPairing` in
`MacdonaldFlowLatticeTriangle`.

For a presentation of the scheme-theoretic cone, the change of ambient space
follows from equality of the graded Hilbert functions. On Schur support the
scalar identity (8) is necessary and sufficient for the passage from the
pairing formula (3) to the new cone formula (4). The proof of (8) is in
`MacdonaldFlowEndpointIdentity`. The shift evaluation and its comparison
with the cone are in `MacdonaldFlowShiftCone`.
-/

noncomputable section

open MvPolynomial Geo UnionCorr UnionCorr.Windowing SymFun Finset

namespace MacdonaldFlow

variable {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram}

/-- Equation (1) for the integral pairing. At matching sizes `corrRestrK` divides
the chart cone numerator by the chart tangent-space numerator at `(q,t⁻¹)`.
In other degrees both sides vanish. -/
theorem macPair_eq_claimKFactor_mul_corrRestrK (hP : IsMacdonaldP macQ macT P)
    (μ ν lam : YoungDiagram) :
    macPair macQ macT P μ ν lam = macClaimKFactor μ ν lam * corrRestrK μ ν lam := by
  by_cases hs : μ.size + ν.size = lam.size
  · rw [← normalizedMacPair_eq_corrRestrK unionMacAll hP hs.symm, normalizedMacPair,
      mul_div_cancel₀ _ (macClaimKFactor_ne_zero _ _ _)]
  · rw [macPair_eq_zero_of_size_ne hP hs, corrRestrK, ite_eq_right (Ne.symm hs), mul_zero]

/-- The Pieri-weighted sum on the projected polytope computes the signed
relative cone restriction for all triples. This uses no word comparisons. -/
theorem pieri_latticeSum_eq_claimKFactor_mul_corrRestrK (hP : IsMacdonaldP macQ macT P)
    (μ ν lam : YoungDiagram) :
    latticeSum (signedPieriWeight P μ ν lam) =
      macClaimKFactor μ ν lam * corrRestrK μ ν lam := by
  rw [← macPair_eq_pieri_latticeSum hP, macPair_eq_claimKFactor_mul_corrRestrK hP]

/-- The integral pairing specializes to the ordinary LR coefficient at
`q = t = 0`, so it is nonzero on Schur support. -/
theorem Supported.macPair_ne_zero (h : Supported μ ν lam) (hP : IsMacdonaldP macQ macT P) :
    macPair macQ macT P μ ν lam ≠ 0 :=
  fun hz => ne_of_gt h (MacZero.hasRes_zero_iff (MacZero.hasRes_macPair hP μ ν lam) hz)

/-- Both inputs of a Schur-supported triple are contained in the output. -/
theorem Supported.diagrams_le (h : Supported μ ν lam) : μ ≤ lam ∧ ν ≤ lam := by
  obtain ⟨Q, hQ⟩ := macdonald1995_vi_eq_4_7_existence
  exact of_not_not fun hn => h.macPair_ne_zero hQ (macPair_eq_zero_of_not_diagrams_le hQ hn)

/-- Positive size supplies the first column and hence a positive number of rows. -/
private theorem length_pos {ρ : YoungDiagram} (h : 0 < ρ.size) : 0 < ρ.length := by
  obtain ⟨c, hc⟩ := Finset.card_pos.mp h
  exact YoungDiagram.mem_iff_lt_colLen.mp (ρ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc)

/-- Schur support rules out an overlap longer than the second column of μ.
This follows from the vanishing of the Pieri sum, independently of the
comparison with the physical weights. -/
theorem Supported.not_excessOverlap (h : Supported μ ν lam) (hm : 0 < μ.size) :
    ¬ ExcessOverlap ν lam (μ.colLen 1) := by
  obtain ⟨Q, hQ⟩ := macdonald1995_vi_eq_4_7_existence
  exact fun ho => h.macPair_ne_zero hQ (macPair_overlap hQ (length_pos hm) ho)

/-- All reversed hooks and both binomials in the interaction are nonzero
at the generic Macdonald parameters. -/
private theorem endpoint_ratio_ne_zero (ν lam : YoungDiagram) :
    endpointB ν lam / endpointA ν lam ≠ 0 := by
  have hn (a b : ℕ) (h : a ≠ 0 ∨ b ≠ 0) : 1 - macQ ^ a * macT ^ b ≠ 0 := by
    apply sub_ne_zero.mpr
    apply Ne.symm
    simpa using (MacPieri.qt_zpow_ne_one (A := a) (B := b) (by exact_mod_cast h))
  have hb : beta ≠ 0 := div_ne_zero macQ_ne_zero macT_ne_zero
  have hf (b d : ℕ) : endpointF b d ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun p _ => div_ne_zero (div_ne_zero ?_ (hn b (p+1) (by omega))) hb
    rw [show beta * (macQ ^ b * macT ^ (p + 1)) = macQ ^ (b + 1) * macT ^ p by
      unfold beta
      have := macT_ne_zero
      rw [pow_succ, pow_succ]
      field_simp]
    exact hn _ _ (by omega)
  refine div_ne_zero ?_ (prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ =>
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hb) (hf _ _)) (hf _ _))
  unfold endpointB
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun c _ => ?_) (prod_ne_zero_iff.mpr fun c _ => ?_)
  all_goals split <;> apply neg_ne_zero.mpr <;> apply hn <;> omega

/-- The endpoint factor vanishes exactly when adjacent physical columns
overlap in more than s rows. This accounts for all numerator zeros after
the shared levels have been cancelled. -/
theorem prefactor_eq_zero_iff {s : ℕ} :
    prefactor ν lam s = 0 ↔ ExcessOverlap ν lam s := by
  refine ⟨fun hz => Classical.byContradiction fun ho => ?_, prefactor_overlap⟩
  refine mul_ne_zero (endpoint_ratio_ne_zero ν lam)
    (prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => ?_) hz
  refine div_ne_zero (prod_ne_zero_iff.mpr fun p hp => ?_)
    (mul_ne_zero (prod_ne_zero_iff.mpr fun p hp => normalized_ne ν lam i j p (mem_range.mp hp))
      (prod_ne_zero_iff.mpr fun p hp => linear_ne ν lam i j p (mem_Ico.mp hp).1))
  have hb : beta ≠ 0 := div_ne_zero macQ_ne_zero macT_ne_zero
  rw [← div_mul_cancel₀ (u ^ p * _) hb, normalized_node]
  unfold beta
  rw [div_eq_mul_inv, mul_mul_mul_comm, ← zpow_add_one₀ macQ_ne_zero,
    ← zpow_sub_one₀ macT_ne_zero]
  apply sub_ne_zero.mpr
  apply Ne.symm
  apply MacPieri.qt_zpow_ne_one
  by_cases he : column ν lam j = column ν lam i + 1
  · have hh := not_lt.mp (fun h => ho ⟨column ν lam i, h⟩)
    have hs := (mem_Ico.mp hp).1
    rw [he]
    right
    omega
  left
  omega

/-- On Schur support the endpoint factor can be inverted before either
the word comparisons or the scalar identity has been proved. -/
theorem Supported.prefactor_ne_zero (h : Supported μ ν lam) (hm : 0 < μ.size) :
    prefactor ν lam (μ.colLen 1) ≠ 0 :=
  mt prefactor_eq_zero_iff.mp (h.not_excessOverlap hm)

/-- Equation (3) for nonempty first input and contained skew shape of the
correct size. The finite comparisons concern only fitting words with
nonzero coefficient. Schur support is unnecessary here. -/
theorem macPair_eq_prefactor_mul_clearedNumerator (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hs : μ.size + ν.size = lam.size) (hn : ν ≤ lam)
    (hc : FittingWordComparisons P μ ν lam) :
    macPair macQ macT P μ ν lam =
      prefactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam := by
  classical
  have hlen := length_pos hm
  rw [macPair_eq_flowPairing_of_fittingWords hP hc, flowPairing, ite_eq_right hlen.ne',
    ite_eq_left ⟨hs, hn⟩, endpointSum_eq_prefactor_mul]

/-- On Schur support, comparing any proposed numerator with the original
cone restriction is equivalent to the endpoint formula for the pairing.
There is no presentation or word hypothesis in this equivalence. -/
theorem Supported.eq_claimKFactor_mul_corrRestrK_div_iff (h : Supported μ ν lam)
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (x : QQt) :
    x = macClaimKFactor μ ν lam * corrRestrK μ ν lam / prefactor ν lam (μ.colLen 1) ↔
      macPair macQ macT P μ ν lam = prefactor ν lam (μ.colLen 1) * x := by
  rw [← macPair_eq_claimKFactor_mul_corrRestrK hP, eq_div_iff (h.prefactor_ne_zero hm),
    mul_comm x, eq_comm]

/-- On Schur support the cleared numerator is determined by the original cone
restriction under the fitting-word comparisons. The overlap bound justifies
division by the entire endpoint factor. -/
theorem Supported.clearedNumerator_eq (h : Supported μ ν lam) (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hc : FittingWordComparisons P μ ν lam) :
    clearedNumerator P μ ν lam =
      macClaimKFactor μ ν lam * corrRestrK μ ν lam / prefactor ν lam (μ.colLen 1) :=
  (h.eq_claimKFactor_mul_corrRestrK_div_iff hP hm _).mpr
    (macPair_eq_prefactor_mul_clearedNumerator hP hm h.size h.diagrams_le.2 hc)

namespace Cone

open StairTC

/-- The candidate weights of (6), with equal weights cancelled as multisets
before specialization. A presentation certifies that the subtractions are
exact and identifies this multiset with the new ambient coordinates. -/
def ambientWeights (μ ν lam : YoungDiagram) : Multiset Weight :=
  vtWts μ ν lam + directWeights ν lam (μ.colLen 1) + endWeights ν lam (wt2 1 1) -
    endWeights ν lam (wt2 1 0) - mixedWeights ν lam

/-- The character condition fixes the multiset of ambient weights, independently
of any complements used to embed the cone. -/
theorem HasAmbientWeights.weights_eq {w : Fin (ambientDim μ ν lam) → Weight}
    (ha : HasAmbientWeights μ ν lam w) : univ.val.map w = ambientWeights μ ν lam := by
  unfold HasAmbientWeights at ha
  rw [ambientWeights, ← ha, Multiset.add_sub_cancel_right, Multiset.add_sub_cancel_right]

/-- The new K-polynomial, before specialization, is obtained by applying the
ambient differences to the Hilbert function of the original cone ring. -/
theorem Presentation.kPoly_eq (A : Presentation μ ν lam) :
    kPoly (addDeg ∘ A.weight) A.ideal =
      altSumM ((ambientWeights μ ν lam).map addDeg)
        (fun γ => (hilb (wT' μ ν lam) (tangentConeIdeal (unionIdeal μ ν lam)) γ : ℤ)) := by
  have hh := Window.hilb_eq_of_isEquivariant (wT' μ ν lam) (addDeg ∘ A.weight)
    (Window.refineW_ne_zero _ (wT_deg μ ν lam)) (fun i => addDeg_ne_zero _ (A.plane i))
    _ _ A.homogeneous A.equiv A.forward
  rw [kPoly_eq_altSum, altSum_eq_altSumM, ← A.ambient.weights_eq, Multiset.map_map, hh]

/-- Any two such presentations give the same K-polynomial even with the
ordinary degree retained. -/
theorem Presentation.kPoly_eq_of_presentation (A B : Presentation μ ν lam) :
    kPoly (addDeg ∘ A.weight) A.ideal = kPoly (addDeg ∘ B.weight) B.ideal :=
  A.kPoly_eq.trans B.kPoly_eq.symm

/-- For the specialized K-polynomial the choice of presentation is immaterial. -/
theorem Presentation.coneK_eq (A B : Presentation μ ν lam) : A.coneK = B.coneK :=
  congrArg (kEval macQ macT⁻¹) (A.kPoly_eq_of_presentation B)

/-- The ambient identity for one presentation holds for every presentation
of the same triple with the prescribed weights. -/
theorem AmbientIdentity.of_presentation {A : Presentation μ ν lam} (h : AmbientIdentity A P)
    (B : Presentation μ ν lam) : AmbientIdentity B P := by
  unfold AmbientIdentity
  rw [B.coneK_eq A]
  exact h

/-- Euler product for a multiset of weights at the physical plane torus.
This specialization forgets the ordinary degree. -/
def planeEuler (M : Multiset Weight) : QQt :=
  (M.map fun γ => 1 - macQ ^ γ .e1 * macT⁻¹ ^ γ .e2).prod

/-- Adding ordinary degree one to each coordinate does not alter its
specialized Euler product. -/
theorem planeEuler_addDeg (M : Multiset Weight) :
    planeEuler (M.map addDeg) = planeEuler M := by
  simp [planeEuler, Multiset.map_map, addDeg]

/-- No tangent weight of the product of Hilbert schemes is trivial. This
is the Euler product by which we may divide in the change of ambient space. -/
theorem tangentEuler_ne_zero (μ ν lam : YoungDiagram) : planeEuler (vtWts μ ν lam) ≠ 0 := by
  refine Multiset.prod_ne_zero fun hz => ?_
  obtain ⟨γ, hγ, he⟩ := Multiset.mem_map.mp hz
  obtain ⟨hd, hn⟩ := vtWts_mem μ ν lam γ hγ
  refine macQ_zpow_mul_ne_one (γ .e1) (γ .e2) ?_ (sub_eq_zero.mp he).symm
  by_contra! h
  apply hn
  ext b
  cases b
  · exact h.1
  · exact h.2
  · exact hd

/-- Multiplying each numerator by the Euler factors of the other embedding
gives the same refined character. Both orders act on one Hilbert function. -/
theorem Presentation.changeAmbient_refined (A : Presentation μ ν lam) :
    altSumM ((ambientWeights μ ν lam).map addDeg) (kTC μ ν lam) =
      altSumM (univ.val.map (wT' μ ν lam)) (kPoly (addDeg ∘ A.weight) A.ideal) := by
  rw [A.kPoly_eq, kTC, kPoly_eq_altSum, altSum_eq_altSumM,
    ← altSumM_add, ← altSumM_add, add_comm]

/-- Equation (7) after eliminating the common smaller presentation.
Only the old chart tangent numerator is cancelled. In particular no Euler
factor of an individual direct slot has to be inverted. -/
theorem Presentation.changeAmbient (A : Presentation μ ν lam)
    (hs : μ.size + ν.size = lam.size) :
    planeEuler (ambientWeights μ ν lam) * corrRestrK μ ν lam =
      planeEuler (vtWts μ ν lam) * A.coneK := by
  have ht := inv_ne_zero macT_ne_zero
  have hc : (Function.support (kTC μ ν lam)).Finite :=
    kPoly_support_finite _ (isPositive_of_deg _ (refineW_deg _ (wT_deg μ ν lam))) _
      (LinCone.tc_homogeneous μ ν lam)
  have h := congrArg (kEval macQ macT⁻¹) A.changeAmbient_refined
  have hv := congrArg (kEval macQ macT⁻¹) (tangentSpaceKPoly μ ν lam)
  rw [kEval_altSumM _ _ macQ_ne_zero ht _ _ hc,
    kEval_altSumM _ _ macQ_ne_zero ht _ _ (kPoly_support_finite _ A.positive _ A.homogeneous)] at h
  rw [kEval_altSumM _ _ macQ_ne_zero ht _ _ (kTS_finite _ _ _),
    kEval_altSumM _ _ macQ_ne_zero ht _ _ delta0_support_finite, kEval_delta0, mul_one] at hv
  change planeEuler _ * _ = planeEuler _ * A.coneK at h
  change planeEuler _ * _ = planeEuler _ at hv
  rw [planeEuler_addDeg] at hv
  rw [planeEuler_addDeg, ← hv] at h
  rw [corrRestrK, ite_eq_left hs.symm, ← mul_div_assoc,
    div_eq_iff (tangentSpaceKNonzero_of_kPoly tangentSpaceKPoly μ ν lam hs.symm), h,
    mul_right_comm]

/-- Equation (8) after cross multiplication, using the full ambient Euler
products of (7). All terms depend only on the three diagrams. For positive
first input size on Schur support, `HasAmbientWeights.endpointIdentity`
proves it from the prescribed ambient character. -/
def EndpointIdentity (μ ν lam : YoungDiagram) : Prop :=
  macClaimKFactor μ ν lam * planeEuler (vtWts μ ν lam) =
    prefactor ν lam (μ.colLen 1) * coneMonomial μ * planeEuler (ambientWeights μ ν lam)

/-- The character identity forces the endpoint factor to be nonzero.
No nonvanishing of individual direct slots is assumed. -/
theorem EndpointIdentity.prefactor_ne_zero (he : EndpointIdentity μ ν lam) :
    prefactor ν lam (μ.colLen 1) ≠ 0 := by
  have hn := mul_ne_zero (macClaimKFactor_ne_zero μ ν lam) (tangentEuler_ne_zero μ ν lam)
  rw [show _ = _ from he] at hn
  exact left_ne_zero_of_mul (left_ne_zero_of_mul hn)

/-- Assuming (8), Claim K in the new presentation has the product of the
endpoint factor and the cone monomial as its multiplier. This implication
uses size matching alone, with no word or support hypothesis. -/
theorem EndpointIdentity.macPair_eq (he : EndpointIdentity μ ν lam)
    (A : Presentation μ ν lam) (hP : IsMacdonaldP macQ macT P)
    (hs : μ.size + ν.size = lam.size) :
    macPair macQ macT P μ ν lam =
      prefactor ν lam (μ.colLen 1) * (coneMonomial μ * A.coneK) := by
  apply mul_right_cancel₀ (tangentEuler_ne_zero μ ν lam)
  rw [macPair_eq_claimKFactor_mul_corrRestrK hP, mul_right_comm,
    show _ = _ from he, mul_assoc, A.changeAmbient hs]
  ring

/-- Conversely, on Schur support the pairing in a prescribed presentation
determines the endpoint identity. We can cancel the original cone restriction
because the pairing has nonzero Schur specialization. -/
theorem endpointIdentity_of_macPair_eq (A : Presentation μ ν lam)
    (hP : IsMacdonaldP macQ macT P) (h : Supported μ ν lam)
    (hp : macPair macQ macT P μ ν lam =
      prefactor ν lam (μ.colLen 1) * (coneMonomial μ * A.coneK)) :
    EndpointIdentity μ ν lam := by
  have hk := macPair_eq_claimKFactor_mul_corrRestrK hP μ ν lam
  have hn := h.macPair_ne_zero hP
  rw [hk] at hn
  unfold EndpointIdentity
  apply mul_right_cancel₀ (right_ne_zero_of_mul hn)
  rw [mul_right_comm, ← hk, hp, mul_assoc (_ * _) (planeEuler _) (corrRestrK _ _ _),
    A.changeAmbient h.size]
  ring

/-- The three equalities (1), (3), (4) with their different normalizations.
The geometric vertex uses the same scheme-theoretic cone in two ambient
spaces. The combinatorial vertex uses the physical edge and block weights. -/
structure Triangle (A : Presentation μ ν lam) (P : YoungDiagram → SymFun QQt) : Prop where
  /-- Claim K in the tangent space of the product of Hilbert schemes. -/
  pairing_cone : macPair macQ macT P μ ν lam = macClaimKFactor μ ν lam * corrRestrK μ ν lam
  /-- The pairing from the physical signed sum, including the endpoint factor. -/
  pairing_flow : macPair macQ macT P μ ν lam =
    prefactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam
  /-- The cleared numerator in the new ambient space. -/
  flow_cone : AmbientIdentity A P

/-- Given the endpoint identity and the embedding, either comparison with
the physical lattice sum implies the other. This also gives the pairing
formula from a resolution without assuming the fitting-word identities. -/
theorem EndpointIdentity.ambientIdentity_iff (he : EndpointIdentity μ ν lam)
    (A : Presentation μ ν lam) (hP : IsMacdonaldP macQ macT P)
    (hs : μ.size + ν.size = lam.size) :
    AmbientIdentity A P ↔ macPair macQ macT P μ ν lam =
      prefactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam := by
  rw [he.macPair_eq A hP hs, mul_right_inj' he.prefactor_ne_zero, eq_comm]
  rfl

/-- On Schur support a presentation gives all three identities exactly when
the edge sum evaluates to the pairing and the scalar character identity (8)
holds. Both tests are independent of the chosen presentation. -/
theorem triangle_iff (A : Presentation μ ν lam) (hP : IsMacdonaldP macQ macT P)
    (h : Supported μ ν lam) :
    Triangle A P ↔
      macPair macQ macT P μ ν lam = prefactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam ∧
      EndpointIdentity μ ν lam := by
  constructor
  · intro t
    refine ⟨t.pairing_flow, endpointIdentity_of_macPair_eq A hP h ?_⟩
    rw [t.pairing_flow, show _ = _ from t.flow_cone]
  · rintro ⟨hp, he⟩
    exact ⟨macPair_eq_claimKFactor_mul_corrRestrK hP μ ν lam, hp,
      (he.ambientIdentity_iff A hP h.size).mpr hp⟩

/-- The triangle for a nonempty first input on Schur support, conditional
on the remaining word identities, the character calculation and the given
presentation. No free resolution is required. -/
theorem triangle_of_fittingWords (A : Presentation μ ν lam) (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (h : Supported μ ν lam) (hc : FittingWordComparisons P μ ν lam)
    (he : EndpointIdentity μ ν lam) : Triangle A P :=
  (triangle_iff A hP h).mpr
    ⟨macPair_eq_prefactor_mul_clearedNumerator hP hm h.size h.diagrams_le.2 hc, he⟩

/-- With the word comparisons on supported triples, the general ambient
theorem is equivalent to two obligations independent of the Macdonald family.
One is the existence of the graded presentation of the actual cone. The
other is (8), a finite identity of rational functions of the diagrams. -/
theorem ambientSpaceTheorem_iff_of_fittingWords
    (hc : ∀ μ ν lam : YoungDiagram, 0 < μ.size → 0 < ν.size → Supported μ ν lam →
      ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
        FittingWordComparisons P μ ν lam) :
    AmbientSpaceTheorem ↔ ∀ μ ν lam : YoungDiagram,
      0 < μ.size → 0 < ν.size → Supported μ ν lam →
      Nonempty (Presentation μ ν lam) ∧ EndpointIdentity μ ν lam := by
  constructor
  · intro ha μ ν lam hm hn h
    obtain ⟨A, hA⟩ := ha μ ν lam hm hn h
    obtain ⟨Q, hQ⟩ := macdonald1995_vi_eq_4_7_existence
    refine ⟨⟨A⟩, endpointIdentity_of_macPair_eq A hQ h ?_⟩
    rw [macPair_eq_prefactor_mul_clearedNumerator hQ hm h.size h.diagrams_le.2
      (hc μ ν lam hm hn h Q hQ), show _ = _ from hA Q hQ]
  · intro ha μ ν lam hm hn h
    obtain ⟨⟨A⟩, he⟩ := ha μ ν lam hm hn h
    refine ⟨A, fun P hP => ?_⟩
    exact (triangle_of_fittingWords A hP hm h (hc μ ν lam hm hn h P hP) he).flow_cone

end Cone
end MacdonaldFlow
