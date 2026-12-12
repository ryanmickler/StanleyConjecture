import StanleyConj.UnionFKDerivedRestriction

/-!
# Vanishing of the derived restriction outside the union

At an off-union point an equation of the union becomes a unit on a
smaller resolution chart. The entire derived fibre vanishes there.
Haiman's character formula then gives the off-union Macdonald vanishing
without assuming the comparison on the union.
-/

open MvPolynomial SymFun MacCongruence CategoryTheory
namespace UnionCorr
open Isospectral
noncomputable section
set_option maxSynthPendingDepth 6
set_option backward.isDefEq.respectTransparency false

variable {μ ν lam : YoungDiagram}
local notation "A" => TripleChartRing μ ν lam
local notation "π" => tripleChartCoordinateMap μ ν lam
local notation "origin" => tripleChartEvaluation (monomialChartPoint lam) (monomialChartPoint μ) (monomialChartPoint ν)
local notation "L" => orderedFibreDualKoszulComplex (ι := Cell μ) (κ := Cell ν)
  (monomialChartPoint lam) (monomialChartPoint μ) (monomialChartPoint ν)

/-- Every left-derived functor of an additive functor sends a zero module
to zero. The module is projective, and degree zero agrees with the original
functor on projectives. -/
private theorem isZero_leftDerived_of_isZero {R : Type} [Ring R] (F : ModuleCat R ⥤ ModuleCat ℂ)
    [F.Additive] {X : ModuleCat R} (hz : Limits.IsZero X) (n : ℕ) :
    Limits.IsZero ((F.leftDerived n).obj X) := by
  let : Projective X := hz.projective
  cases n with
  | zero => exact (F.map_isZero hz).of_iso (asIso (F.fromLeftDerivedZero.app X))
  | succ i => exact F.isZero_leftDerived_obj_projective_succ i X

set_option maxHeartbeats 1000000 in
/-- Off the union, the homology of the specialized ordered complex
vanishes in every degree. Inverting a union equation nonzero at the
point makes the resolved module zero without changing the fixed complex. -/
theorem isZero_fixedDualHomology_of_not_onUnion (U : UnionResolutionChart μ ν lam)
    (hoff : ¬ OnUnion μ ν lam) (n : ℕ) : Limits.IsZero ((L).homology n) := by
  classical
  unfold OnUnion at hoff
  push Not at hoff
  obtain ⟨d, hd, h0⟩ := hoff
  let p := RingHom.ker (origin).toRingHom
  have : p.IsPrime := RingHom.ker_isPrime _
  have hd0 : π d ∉ p := by
    change origin (π d) ≠ 0
    rwa [origin_coordinateMap_eq_constantCoeff]
  obtain ⟨f, hf, hu, ho, hi⟩ := exists_ordered_free_open_inside p (π d) hd0 U.split U.firstCell U.secondCell
  let V : UnionResolutionChart μ ν lam := ⟨U.split, U.firstCell, U.secondCell, f, hf, ho, hi⟩
  let S := Localization.Away f
  let q := (IsScalarTower.toAlgHom ℂ A S).comp π
  let J := (unionIdeal μ ν lam).map q.toRingHom
  have hJ : J = ⊤ := Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem q.toRingHom hd) hu
  have hz : Limits.IsZero (ModuleCat.of S (S ⧸ J)) :=
    ModuleCat.isZero_iff_subsingleton.mpr (Ideal.Quotient.subsingleton_iff.mpr hJ)
  let := V.finiteType
  let := regular_tripleChart_localization (S := S) (.powers f)
  let := V.freeOutput
  let := V.freeInputs
  let F := ModuleCat.extendScalars (monomialPointOnPrincipalOpen (S := S) f hf).toRingHom
  exact (isZero_leftDerived_of_isZero F hz n).of_iso
    (unionMonomialFibreIso (S := S) f U.split U.firstCell U.secondCell hf n).symm

/-- Outside the union all Tor characters vanish, for every torus element
and every resolution chart. This includes off-union triples satisfying
both diagram containments. -/
theorem UnionResolutionChart.torEuler_of_not_onUnion (U : UnionResolutionChart μ ν lam)
    (hoff : ¬ OnUnion μ ν lam) (z : PlaneTorus) : U.torEuler z = 0 := by
  unfold UnionResolutionChart.torEuler
  apply Finset.sum_eq_zero
  intro n _
  rw [unionMonomialFibreTorus_trace]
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
  have hk := coefK_eq_zero_iff.mpr hc
  by_cases hμ : μ = ⊥
  · subst μ
    rwa [coefK_empty_left, ← shiftedLR_bot hJs hd] at hk
  by_cases hν : ν = ⊥
  · subst ν
    rw [shiftedLR_symm hJs hd μ ⊥ lam, shiftedLR_bot hJs hd]
    rwa [coefK_empty_right] at hk
  obtain ⟨U⟩ := nonempty_unionResolutionChart hμ hν hs
  obtain ⟨φ⟩ := nonempty_complexMacdonaldEmbedding
  obtain ⟨ι, hq, ht⟩ := exists_inversion
  obtain ⟨P, hP⟩ := macdonald1995_vi_eq_4_7_existence
  have hi := hP.macdonald1995_vi_eq_4_14_iv_inverse_parameters macQ_ne_zero macT_ne_zero
  have h := eulerRestriction_iff_coefK_eq_shiftedLR φ ι hq ht hP
    (monomialFibreMacdonaldCharacter_of_haiman φ hi)
    (monomialFibreMacdonaldCharacter_of_haiman (φ.comp ι) hi) hJs hd hs
  have he : FKProofs.coefK μ ν lam = d μ ν lam := h.mp (by
    rw [← U.torEuler_eq_fixedUnionEulerValue, U.torEuler_of_not_onUnion hoff, hc, map_zero])
  exact he.symm.trans hk

/-- The Macdonald pairing vanishes at every matching-size triple outside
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
    have hs : lam.size = μ.size + ν.size := by
      simpa only [Fintype.card_sum, Fintype.card_coe, YoungDiagram.size] using Fintype.card_congr U.split
    have hn := diagrams_le_of_onUnion hs hon
    exact h μ ν lam U hn.1 hn.2
  · intro h μ ν lam U _ _
    by_cases hon : OnUnion μ ν lam
    · exact h μ ν lam U hon
    · rw [U.torEuler_of_not_onUnion hon, zero_mul, U.tangentCone_kernelEquations]
      change 0 = φ (kEval macQ macT⁻¹ (kTC μ ν lam))
      rw [FKProofs.kEval_kTC_of_not_onUnion hon, map_zero]

end
end UnionCorr
