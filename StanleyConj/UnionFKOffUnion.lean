import StanleyConj.UnionFKLocalRestriction

/-!
# Vanishing of the derived restriction outside the union

At an off-union point a defining equation is a unit in the ambient
local ring. The local union ring is zero, so every derived fibre group
vanishes. The Hall pairing then gives Macdonald vanishing independently
of the finite-jet comparison.
-/

open MvPolynomial SymFun MacCongruence CategoryTheory
namespace UnionCorr
open Isospectral
noncomputable section
set_option maxSynthPendingDepth 6
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Isospectral.tripleChartSelfAction

variable {μ ν lam : YoungDiagram}
local notation "A" => TripleChartRing μ ν lam
local notation "π" => tripleChartCoordinateMap μ ν lam
local notation "m" => monomialTripleIdeal μ ν lam
local notation "R" => Localization.AtPrime m
local notation "L" => orderedFibreDualKoszulComplex (ι := Cell μ) (κ := Cell ν)
  (monomialChartPoint lam) (monomialChartPoint μ) (monomialChartPoint ν)

/-- Every left-derived functor of an additive functor sends a zero module
to zero. The module is projective, and degree zero agrees with the original
functor on projectives. -/
private theorem isZero_leftDerived_of_isZero {S : Type} [Ring S] (F : ModuleCat S ⥤ ModuleCat ℂ)
    [F.Additive] {X : ModuleCat S} (hz : Limits.IsZero X) (n : ℕ) :
    Limits.IsZero ((F.leftDerived n).obj X) := by
  let : Projective X := hz.projective
  cases n with
  | zero => exact (F.map_isZero hz).of_iso (asIso (F.fromLeftDerivedZero.app X))
  | succ i => exact F.isZero_leftDerived_obj_projective_succ i X

/-- At an off-union point the ideal of the union becomes the unit ideal
in the ambient local ring. A single equation with nonzero constant term
suffices, without any choice of a smaller free chart. -/
private theorem localUnionIdeal_eq_top (hoff : ¬ OnUnion μ ν lam) :
    (unionIdeal μ ν lam).map ((IsScalarTower.toAlgHom ℂ A R).comp π).toRingHom = ⊤ := by
  obtain ⟨f, hf, h₀⟩ := FKProofs.exists_unionEquation_of_not_onUnion hoff
  have hu : IsUnit (algebraMap A R (π f)) := by
    apply (IsLocalization.AtPrime.isUnit_to_map_iff R m (π f)).mpr
    change tripleChartEvaluation (monomialChartPoint lam) (monomialChartPoint μ)
      (monomialChartPoint ν) (π f) ≠ 0
    rwa [origin_coordinateMap_eq_constantCoeff]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hf) hu

/-- At a matching off-union triple with nonempty inputs the specialized
ordered complex has zero homology in every degree. The local resolution
identifies this homology with derived scalar extension of the zero module. -/
theorem isZero_fixedDualHomology_of_not_onUnion (U : UnionResolutionChart μ ν lam)
    (hoff : ¬ OnUnion μ ν lam) (n : ℕ) : Limits.IsZero ((L).homology n) := by
  let J := (unionIdeal μ ν lam).map ((IsScalarTower.toAlgHom ℂ A R).comp π).toRingHom
  have hz : Limits.IsZero (ModuleCat.of R (R ⧸ J)) :=
    ModuleCat.isZero_iff_subsingleton.mpr
      (Ideal.Quotient.subsingleton_iff.mpr (localUnionIdeal_eq_top hoff))
  let F := ModuleCat.extendScalars (monomialTripleLocalPoint μ ν lam).toRingHom
  exact (isZero_leftDerived_of_isZero F hz n).of_iso (monomialLocalDerivedFibreIso U n).symm

/-- Outside the union all Tor characters vanish, for every torus element
and every resolution chart. This includes off-union triples satisfying
both diagram containments. -/
theorem UnionResolutionChart.torEuler_of_not_onUnion (U : UnionResolutionChart μ ν lam)
    (hoff : ¬ OnUnion μ ν lam) (z : PlaneTorus) : U.torEuler z = 0 := by
  rw [U.torEuler_eq_fixedHomology]
  apply Finset.sum_eq_zero
  intro n _
  have : Subsingleton ((L).homology n) := ModuleCat.isZero_iff_subsingleton.mp
    (isZero_fixedDualHomology_of_not_onUnion U hoff n)
  rw [Subsingleton.elim (fixedDualHomologyTorus (ι := Cell μ) (κ := Cell ν) μ ν lam n z) 0, map_zero, mul_zero]

/-- Off the geometric support both the normalized union coefficient and
the top-degree shifted Macdonald coefficient vanish. The two empty-input
cases use the unit identities. For positive input lengths the argument
uses the support of the derived fibre and Haiman (2001), §3.9,
equation (56) and Theorem 2, through the Hall pairing comparison. -/
theorem shiftedLR_eq_zero_of_not_onUnion {Js : YoungDiagram → SymFun QQt}
    (hJs : IsShiftedMacJ Js) {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt}
    (hd : IsShiftedLR Js d) (hs : lam.size = μ.size + ν.size) (hoff : ¬ OnUnion μ ν lam) :
    d μ ν lam = 0 := by
  have hc : corrRestrK μ ν lam = 0 := by
    rw [corrRestrK, if_pos hs, FKProofs.kEval_kTC_of_not_onUnion hoff, zero_div]
  obtain ⟨φ⟩ := nonempty_complexMacdonaldEmbedding
  have he := coefK_eq_shiftedLR_of_tor_restriction φ hJs hd hs fun U => by
    rw [U.torEuler_of_not_onUnion hoff, hc, map_zero]
  exact he.symm.trans (coefK_eq_zero_iff.mpr hc)

/-- The Macdonald coefficient vanishes at every matching-size triple outside
the union correspondence. This proves the off-union assertion of
Appendix F, Corollary F.3, from the ordered resolution and Haiman's fibre
character formula, independently of the on-union comparison. -/
theorem offUnionVanish : OffUnionVanish := by
  intro P hP μ ν lam hs hoff
  obtain ⟨Js, hJs⟩ := exists_isShiftedMacJ
  obtain ⟨d, hd⟩ := exists_isShiftedLR hJs
  rw [macPair_eq_shiftedLR_mul_norm hP hJs hd hs, shiftedLR_eq_zero_of_not_onUnion hJs hd hs hoff, zero_mul]

/-- With off-union vanishing proved from the derived fibre, Proposition
C.2 of the union note identifies Statement F_K with Claim K on the
correspondence alone. -/
theorem union_correspondence_k_product_iff_unionMac :
    union_correspondence_k_product_eq_macdonald_j_product ↔ UnionMac :=
  union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_and_off_union_vanish.trans
    ⟨And.left, fun h => ⟨h, offUnionVanish⟩⟩

/-- Statement F_K is equivalent to the Tor numerator comparison at
points lying on the union. Positive input lengths and matching size are
encoded by the resolution chart. Outside the union the entire derived
fibre and the tangent-cone numerator vanish separately. For the geometric
interpretation see Graham–Kreiman, *Cominuscule points and Schubert
varieties*, arXiv:1701.05956, §3.1, Propositions 3.1(2) and 3.2(1),
on the tangent-cone class and the normal Euler factor. The proof in
`UnionFKJetComparison.lean` computes these numerators using finite jets. -/
theorem union_correspondence_k_product_iff_onUnion_kernel_numerator (φ : QQt →+* ℂ) :
    union_correspondence_k_product_eq_macdonald_j_product ↔
      ∀ (μ ν lam : YoungDiagram) (U : UnionResolutionChart μ ν lam), OnUnion μ ν lam →
        U.torEuler (dualPlaneParameter φ) * φ (kEval macQ macT⁻¹ (kTS μ ν lam)) =
          φ (kEval macQ macT⁻¹ (Geo.kPoly (wT' μ ν lam) (tangentConeIdeal U.kernelEquations))) := by
  rw [union_correspondence_k_product_iff_kernel_numerator φ]
  constructor
  · intro h μ ν lam U hon
    have hn := diagrams_le_of_onUnion U.size_eq hon
    exact h μ ν lam U hn.1 hn.2
  · intro h μ ν lam U _ _
    by_cases hon : OnUnion μ ν lam
    · exact h μ ν lam U hon
    · rw [U.torEuler_of_not_onUnion hon, zero_mul, U.tangentCone_kernelEquations]
      change 0 = φ (kEval macQ macT⁻¹ (kTC μ ν lam))
      rw [FKProofs.kEval_kTC_of_not_onUnion hon, map_zero]

end
end UnionCorr
