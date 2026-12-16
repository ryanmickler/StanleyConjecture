import StanleyConj.UnionGorensteinLocal
import StanleyConj.UnionGorensteinHaiman

/-!
# The type-one criterion for local rings of the union correspondence

For two nonempty inputs of matching total size, the proof uses the
ordered resolution at every prime of the triple chart containing the
image of the union ideal. Haiman's single-cover pairing supplies the
perfect multiplication pairings on the residue algebras.
The local calculation follows three notes in `ryanmickler/StanleyConjecture`:
`notes/bdd_artin.md`, §2 at `52e4bc7`, and two working copies under
`notes/inprogress/`, `macdonald_flow_polytope/union_canonical.md`, §3
(16 December 2026, base `72beb16`), and `prove-tangent-cone-cm/one_axis.md`,
§1 (15 December 2026, base `9c04f38`). The result concerns the union itself.
-/

open CategoryTheory MvPolynomial IsLocalRing
namespace UnionCorr.Isospectral
noncomputable section
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- A sufficient condition for a local quotient to be Gorenstein in
positive codimension `d`, proved in
`UnionCorr.TypeOne.gorenstein_of_last_betti_one`.
The ambient ring is regular local, the quotient is Cohen–Macaulay of
codimension `d`, it has a finite projective resolution of length at most
`d`, and the last Betti number is one. We express Tor as left-derived
extension of scalars to the residue field, as in `unionLeftDerivedBaseChangeIso`.
This formulation follows the local argument of `one_axis.md`, §1
(15 December 2026). For positive codimension, the passage to the Stacks
definition at all primes is proved in `isGorensteinRing_of_local_criterion`
in `StanleyConj.UnionGorensteinRing`. -/
def GorensteinQuotientInCodimension {S : Type} [CommRing S] [IsLocalRing S]
    (I : Ideal S) (d : ℕ) : Prop :=
  IsRegularLocalRing S ∧
  (∃ _ : IsLocalRing (S ⧸ I), Module.IsMaximalCohenMacaulay (S ⧸ I) (S ⧸ I)) ∧
  ringKrullDim (S ⧸ I) + d = ringKrullDim S ∧
  (∃ P : ProjectiveResolution (ModuleCat.of S (S ⧸ I)),
    (∀ n, Module.Finite S (P.complex.X n)) ∧
    ∀ n, d < n → Limits.IsZero (P.complex.X n)) ∧
  Module.finrank (ResidueField S)
    (((ModuleCat.extendScalars (residue S)).leftDerived d).obj (ModuleCat.of S (S ⧸ I))) = 1

variable {μ ν lam : YoungDiagram}
local notation "A" => TripleChartRing μ ν lam
local notation "π" => tripleChartCoordinateMap μ ν lam
local notation "Y" => Cell μ ⊕ Cell ν
variable (q : Ideal (TripleChartRing μ ν lam)) [q.IsPrime] (e : Cell lam ≃ Cell μ ⊕ Cell ν) (i : Cell μ) (j : Cell ν)
local notation "R" => Localization.AtPrime q
local notation "g" => IsScalarTower.toAlgHom ℂ A R
local notation "p" => AlgHom.comp g (tripleChartOutput μ ν lam)
local notation "p₁" => AlgHom.comp g (tripleChartFirst μ ν lam)
local notation "p₂" => AlgHom.comp g (tripleChartSecond μ ν lam)
local notation "L" => orderedFibreDualKoszulComplex (ι := Cell μ) (κ := Cell ν) p p₁ p₂
local notation "J" => Ideal.map (AlgHom.toRingHom (AlgHom.comp g π)) (unionIdeal μ ν lam)
local notation "c" => (2 * (Fintype.card (Cell μ) + Fintype.card (Cell ν)))


local notation "k" => ResidueField R
local notation "z" => IsScalarTower.toAlgHom ℂ R k
local notation "K" => orderedFibreDualKoszulComplex (ι := Cell μ) (κ := Cell ν)
  (AlgHom.comp z p) (AlgHom.comp z p₁) (AlgHom.comp z p₂)
local notation "pairings" => HasOrderedFibrePairings (ι := Cell μ) (κ := Cell ν)
  (AlgHom.comp z p) (AlgHom.comp z p₁) (AlgHom.comp z p₂)

/-- The triple chart acts on itself by ring multiplication. This fixes
the scalar action used for modules over the localization. -/
local instance unionResidueChartSelfAction : DistribMulAction A A :=
  (inferInstance : Module A A).toDistribMulAction

include e i j

/-- The derived residue fibre at any prime is the dual ordered complex
of the residue families, including on the collision boundary. -/
theorem unionAtPrime_derivedFibreIso (n : ℕ) :
    Nonempty (((ModuleCat.extendScalars (residue R)).leftDerived n).obj (ModuleCat.of R (R ⧸ J)) ≅
      (K).homology n) := by
  let := (unionAtPrime_ordered_free q e i j).1
  let := (unionAtPrime_ordered_free q e i j).2
  obtain ⟨P,hP⟩ := unionAtPrime_resolution q e i j
  have t := P.isoLeftDerivedObj (ModuleCat.extendScalars (algebraMap R k)) n
  rw [hP] at t
  exact ⟨t ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.down ℕ) n).mapIso
      (orderedDualKernelBaseChangeIso (ι := Cell μ) (κ := Cell ν) (T := k) p p₁ p₂)⟩

/-- At any prime containing the union ideal the zeroth homology of the
residue complex is the one-dimensional residue field. -/
theorem unionAtPrime_finrank_zeroDegree (hq : (unionIdeal μ ν lam).map (π).toRingHom ≤ q) :
    Module.finrank k ((K).homology 0) = 1 := by
  obtain ⟨ho,hi⟩ := unionAtPrime_ordered_free q e i j
  obtain ⟨F⟩ := unionAtPrime_homologyZero q e i j
  let G := orderedDualH0BaseChange (ι := Cell μ) (κ := Cell ν) (S := k) p p₁ p₂
  have hJ : (J).map (algebraMap R k) = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker, ResidueField.algebraMap_eq, ker_residue]
    exact localUnionIdeal_le_maximalIdeal q hq
  let H := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot k J).toLinearEquiv.trans
    ((F.baseChange R k _ _).trans G)
  let E := (Ideal.quotientEquivAlgOfEq k hJ).trans (AlgEquiv.quotientBot k k)
  exact H.finrank_eq.symm.trans (E.toLinearEquiv.finrank_eq.trans (Module.finrank_self k))

/-- At every point of the union, perfect multiplication pairings on the
two ordered residue algebras imply that the actual last Tor over the
ambient local ring has dimension one. -/
theorem unionAtPrime_finrank_topTor_of_pairings (hq : (unionIdeal μ ν lam).map (π).toRingHom ≤ q)
    (h : pairings) :
    Module.finrank k (((ModuleCat.extendScalars (residue R)).leftDerived (2 * lam.size)).obj
      (ModuleCat.of R (R ⧸ J))) = 1 := by
  have hp : 0 < c := by
    have hμ := Fintype.card_pos_iff.mpr (show Nonempty (Cell μ) from ⟨i⟩)
    omega
  rw [← unionResolution_length e]
  obtain ⟨t⟩ := unionAtPrime_derivedFibreIso q e i j c
  exact t.toLinearEquiv.finrank_eq.trans
    ((finrank_orderedTopHomology_eq_zeroDegree _ _ _ h hp).trans
      (unionAtPrime_finrank_zeroDegree q e i j hq))

/-- For two nonempty inputs of matching total length, every prime on
the union satisfies the Gorenstein criterion for a perfect quotient,
provided the two ordered algebras at that prime have perfect multiplication
pairings with the same character. The dimension and Cohen–Macaulay
claims use only the ordered resolution. -/
theorem unionAtPrime_gorenstein_of_pairings
    (hq : (unionIdeal μ ν lam).map (π).toRingHom ≤ q) (h : pairings) :
    GorensteinQuotientInCodimension J (2 * lam.size) := by
  let := regular_tripleChart μ ν lam
  obtain ⟨hcm,hd⟩ := unionAtPrime_cm q e i j hq
  obtain ⟨P,hP⟩ := unionAtPrime_resolution q e i j
  refine ⟨inferInstance, ⟨_,hcm⟩, hd, ⟨P, ?_, ?_⟩,
    unionAtPrime_finrank_topTor_of_pairings q e i j hq h⟩
  · obtain ⟨ho,hi⟩ := unionAtPrime_ordered_free q e i j
    rw [hP]
    intro n
    exact (orderedDualKoszulTerm_finite_projective (ι := Cell μ) (κ := Cell ν) p p₁ p₂ n).1
  · rw [hP, ← unionResolution_length e]
    exact isZero_orderedDualKoszulTerm_above_dimension (ι := Cell μ) (κ := Cell ν) p p₁ p₂

/-- The single-cover theorem applies to all three residue families for
any matching labelling with both input blocks nonempty. -/
theorem unionAtPrime_pairings : pairings := by
  let : Nonempty (Cell μ) := ⟨i⟩
  let : Nonempty (Cell ν) := ⟨j⟩
  apply hasOrderedFibrePairings_of_haiman
  · rw [← Fintype.card_congr e]
    simp [Cell, YoungDiagram.size]
  · simp [Cell, YoungDiagram.size]
  · simp [Cell, YoungDiagram.size]

/-- For matching sizes and two nonempty inputs the last Tor of the union
quotient at every prime on the correspondence is one-dimensional over
the residue field of the ambient chart. -/
theorem unionAtPrime_finrank_topTor (hq : (unionIdeal μ ν lam).map (π).toRingHom ≤ q) :
    Module.finrank k (((ModuleCat.extendScalars (residue R)).leftDerived (2 * lam.size)).obj
      (ModuleCat.of R (R ⧸ J))) = 1 :=
  unionAtPrime_finrank_topTor_of_pairings q e i j hq (unionAtPrime_pairings q e i j)

/-- At every prime on the union, the local quotient satisfies the last
Betti criterion `GorensteinQuotientInCodimension` in codimension twice the
output length. Both input sizes are positive and sum to the output size. -/
theorem unionAtPrime_gorenstein (hq : (unionIdeal μ ν lam).map (π).toRingHom ≤ q) :
    GorensteinQuotientInCodimension J (2 * lam.size) :=
  unionAtPrime_gorenstein_of_pairings q e i j hq (unionAtPrime_pairings q e i j)

end
end UnionCorr.Isospectral
