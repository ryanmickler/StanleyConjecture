import StanleyConj.UnionProcesiFreeOpen
import StanleyConj.UnionFKHaimanCited
import StanleyConj.WGAStage0

/-!
# The fixed-point comparison on the derived union fibre

At a matching triple with two nonempty inputs, Haiman's flatness theorem
gives a principal chart with a projective resolution of the actual
union ring. Its Tor groups have the action transported from the ordered
Koszul model. We compare their alternating trace with the fixed-complex
value for every choice of this chart. The reduction here is used in
`UnionFKJetComparison.lean` to identify that trace with the normalized
tangent-cone numerator.
-/

open MvPolynomial SymFun MacCongruence
namespace UnionCorr
open Isospectral
noncomputable section
set_option maxSynthPendingDepth 6

variable {μ ν lam : YoungDiagram}
local notation "A" => TripleChartRing μ ν lam
local notation "g" f => IsScalarTower.toAlgHom ℂ A (Localization.Away f)
local notation "origin" => tripleChartEvaluation (monomialChartPoint lam)
  (monomialChartPoint μ) (monomialChartPoint ν)

variable (μ ν lam) in
/-- A principal chart on which the ordered resolution of the union is
defined at the monomial triple. The denominator is a unit at that point.
The labelling and input cells record the matching length and positive
input hypotheses of the affine resolution. -/
structure UnionResolutionChart where
  /-- A labelling of the output by the two input blocks. -/
  split : Cell lam ≃ Cell μ ⊕ Cell ν
  /-- A witness that the first input has positive length. -/
  firstCell : Cell μ
  /-- A witness that the second input has positive length. -/
  secondCell : Cell ν
  /-- The element whose nonvanishing defines the principal neighborhood. -/
  denom : A
  /-- The principal neighborhood contains the specified monomial triple. -/
  atPoint : origin denom ≠ 0
  /-- The ordered output is free on the neighborhood. -/
  freeOutput : Module.Free (Localization.Away denom)
    (MvPolynomial ((Cell μ ⊕ Cell ν) × Fin 2) (Localization.Away denom) ⧸
      orderedSpectrumFibreIdeal lam (Cell μ ⊕ Cell ν) ((g denom).comp (tripleChartOutput μ ν lam)))
  /-- The tensor product of the two ordered inputs is free on the same neighborhood. -/
  freeInputs : Module.Free (Localization.Away denom)
    (MvPolynomial ((Cell μ ⊕ Cell ν) × Fin 2) (Localization.Away denom) ⧸
      orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) ((g denom).comp (tripleChartFirst μ ν lam))
        ((g denom).comp (tripleChartSecond μ ν lam)))

/-- The labels of a resolution chart witness the size constraint in convolution.
No incidence condition is needed. -/
theorem UnionResolutionChart.size_eq (U : UnionResolutionChart μ ν lam) :
    lam.size = μ.size + ν.size := by
  simpa only [Fintype.card_sum, Fintype.card_coe, YoungDiagram.size] using Fintype.card_congr U.split

/-- Every matching triple with nonempty inputs has a resolution chart at
its monomial point. This includes triples at which the two inputs collide. -/
theorem nonempty_unionResolutionChart (hμ : μ ≠ ⊥) (hν : ν ≠ ⊥)
    (hs : lam.size = μ.size + ν.size) : Nonempty (UnionResolutionChart μ ν lam) := by
  have cell (ρ : YoungDiagram) (hρ : ρ ≠ ⊥) : ρ.cells.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun he => hρ (YoungDiagram.ext he)
  obtain ⟨i, hi⟩ := cell μ hμ
  obtain ⟨j, hj⟩ := cell ν hν
  let e : Cell lam ≃ Cell μ ⊕ Cell ν := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_sum, Fintype.card_coe, YoungDiagram.size] using hs)
  let p := RingHom.ker (origin).toRingHom
  have : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨f, hf, ho, ha⟩ := exists_ordered_free_open p e ⟨i,hi⟩ ⟨j,hj⟩
  exact ⟨⟨e, ⟨i,hi⟩, ⟨j,hj⟩, f, hf, ho, ha⟩⟩

/-- The principal coordinate ring of a resolution chart is of finite
type over the complex numbers, as required by the affine comparison. -/
theorem UnionResolutionChart.finiteType (U : UnionResolutionChart μ ν lam) :
    Algebra.FiniteType ℂ (Localization.Away U.denom) := by
  let := tripleChartRing_finiteType μ ν lam
  let : Algebra.FinitePresentation A (Localization.Away U.denom) := IsLocalization.Away.finitePresentation U.denom
  exact Algebra.FiniteType.trans (S := A) inferInstance inferInstance

/-- The alternating character on the Tor groups of the union coordinate
ring with the residue field at the monomial triple. The torus action here
is transported through the ordered resolution. The comparison with
the tangent cone uses this action in every homological degree. -/
def UnionResolutionChart.torEuler (U : UnionResolutionChart μ ν lam) (z : PlaneTorus) : ℂ := by
  let S := Localization.Away U.denom
  let := U.finiteType
  let := regular_tripleChart_localization (S := S) (.powers U.denom)
  let := U.freeOutput
  let := U.freeInputs
  exact ∑ n ∈ Finset.range (2 * (μ.size + ν.size) + 1), (-1 : ℂ)^n * LinearMap.trace ℂ _
    (unionMonomialFibreTorus (S := S) U.denom U.split U.firstCell U.secondCell U.atPoint n z)

/-- On any resolution chart the Tor Euler character is the alternating
trace on the homology of the fixed dual complex. Transporting the action
across the fibre isomorphism preserves each trace. The resulting expression
has no choice of principal open and works also off the union. -/
theorem UnionResolutionChart.torEuler_eq_fixedHomology (U : UnionResolutionChart μ ν lam)
    (z : PlaneTorus) :
    U.torEuler z = ∑ n ∈ Finset.range (2 * (μ.size + ν.size) + 1), (-1 : ℂ)^n *
      LinearMap.trace ℂ _ (fixedDualHomologyTorus (ι := Cell μ) (κ := Cell ν) μ ν lam n z) := by
  rw [torEuler]
  simp_rw [unionMonomialFibreTorus_trace]

/-- Changing the finite label set by a bijection preserves the specialized
Frobenius characteristic. Conjugation reindexes the group average and
preserves both the trace and the partition of cycle lengths. -/
theorem fibreFrobenius_congr {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (ρ : YoungDiagram) (z : PlaneTorus) :
    fibreFrobenius ρ z ι = fibreFrobenius ρ z κ := by
  classical
  rw [fibreFrobenius, fibreFrobenius, Fintype.card_congr e.permCongr]
  congr 1
  apply Fintype.sum_equiv e.permCongr
  intro perm
  rw [orderedMonomialFibreCharacter_relabel, permutationPowerType_relabel]

/-- On every resolution chart, in all lengths, the Tor Euler trace of the
union equals the fixed-complex value in the Hall-pairing proof. Thus the
trace is independent of the common free open and of its labelling. -/
theorem UnionResolutionChart.torEuler_eq_fixedUnionEulerValue
    (U : UnionResolutionChart μ ν lam) (z : PlaneTorus) :
    U.torEuler z = fixedUnionEulerValue μ ν lam z := by
  have e (ρ : YoungDiagram) : Cell ρ ≃ Fin ρ.size :=
    Fintype.equivFinOfCardEq (by simp [Cell, YoungDiagram.size])
  rw [U.torEuler_eq_fixedHomology, fixedUnionEulerValue_eq_outputFunctional,
    ← fibreFrobenius_congr (e μ), ← fibreFrobenius_congr (e ν)]
  simpa only [Fintype.card_coe, YoungDiagram.size] using
    fixedDualHomology_eulerTrace_eq_frobeniusProduct (ι := Cell μ) (κ := Cell ν) μ ν lam z

/-- At one matching triple, the Tor comparison implies equality of the
geometric and shifted integral Macdonald coefficients. An empty input
gives the unit on both sides. Otherwise choose a resolution chart and
apply the Hall calculation with Haiman's fibre character at the direct
and inverse parameters (`UnionFKHaimanCited`, Haiman 2001, §3.9, Theorem 2).
This is the pointwise step of Appendix C, Proposition C.2(ii), in
`union_correspondence_note.tex` (commit `a0b4982`). It lets the finite-jet
and off-union arguments supply the geometric comparison independently. -/
theorem coefK_eq_shiftedLR_of_tor_restriction (φ : QQt →+* ℂ)
    {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    (hs : lam.size = μ.size + ν.size)
    (hTor : ∀ U : UnionResolutionChart μ ν lam,
      U.torEuler (dualPlaneParameter φ) = φ (corrRestrK μ ν lam)) :
    FKProofs.coefK μ ν lam = d μ ν lam := by
  by_cases hμ : μ = ⊥
  · subst μ
    rw [coefK_empty_left, shiftedLR_bot hJs hd]
  by_cases hν : ν = ⊥
  · subst ν
    rw [coefK_empty_right, shiftedLR_symm hJs hd μ ⊥ lam, shiftedLR_bot hJs hd]
  obtain ⟨U⟩ := nonempty_unionResolutionChart hμ hν hs
  obtain ⟨ι, hq, ht⟩ := exists_inversion
  obtain ⟨P, hP⟩ := macdonald1995_vi_eq_4_7_existence
  have hInv := hP.macdonald1995_vi_eq_4_14_iv_inverse_parameters macQ_ne_zero macT_ne_zero
  apply (eulerRestriction_iff_coefK_eq_shiftedLR φ ι hq ht hP
    (monomialFibreMacdonaldCharacter_of_haiman φ hInv)
    (monomialFibreMacdonaldCharacter_of_haiman (φ.comp ι) hInv) hJs hd hs).mp
  exact (U.torEuler_eq_fixedUnionEulerValue _).symm.trans (hTor U)

/-- With Haiman's character and flatness theorems, Statement F_K is
equivalent to identifying the Tor Euler trace of the union with its
normalized tangent-cone class on the nested monomial triples. Each such
triple of matching length and positive inputs has a resolution chart. -/
theorem union_correspondence_k_product_iff_tor_restriction (φ : QQt →+* ℂ) :
    union_correspondence_k_product_eq_macdonald_j_product ↔
      ∀ (μ ν lam : YoungDiagram) (U : UnionResolutionChart μ ν lam),
        μ ≤ lam → ν ≤ lam → U.torEuler (dualPlaneParameter φ) = φ (corrRestrK μ ν lam) := by
  rw [union_correspondence_k_product_iff_nested_euler φ]
  constructor
  · intro h μ ν lam U hm hn
    have hpos (ρ : YoungDiagram) (i : Cell ρ) : ρ ≠ ⊥ := by
      rintro rfl
      exact Finset.notMem_empty _ i.2
    rw [U.torEuler_eq_fixedUnionEulerValue]
    exact h μ ν lam (hpos μ U.firstCell) (hpos ν U.secondCell) U.size_eq hm hn
  · intro h μ ν lam hμ hν hs hm hn
    obtain ⟨U⟩ := nonempty_unionResolutionChart hμ hν hs
    simpa only [U.torEuler_eq_fixedUnionEulerValue] using h μ ν lam U hm hn

/-- The equations, in the ambient polynomial coordinates, annihilating the
zeroth homology of the ordered resolution on this open. Localizing can
change the contraction as a global ideal. Its tangent cone at the chosen
monomial point agrees with the union tangent cone. -/
def UnionResolutionChart.kernelEquations (U : UnionResolutionChart μ ν lam) :
    Ideal (MvPolynomial (TVar μ ν lam) ℂ) :=
  let S := Localization.Away U.denom
  let c := g U.denom
  let K := orderedFibreDualKoszulComplex (ι := Cell μ) (κ := Cell ν)
    (c.comp (tripleChartOutput μ ν lam)) (c.comp (tripleChartFirst μ ν lam))
    (c.comp (tripleChartSecond μ ν lam))
  (Module.annihilator S (K.homology 0)).comap (c.comp (tripleChartCoordinateMap μ ν lam)).toRingHom

/-- The ambient polynomial coordinates take value zero at the triple of
monomial ideals. Thus a polynomial representing a chart denominator has
nonzero constant term exactly when that denominator is a unit at the triple. -/
theorem origin_coordinateMap_eq_constantCoeff (f : MvPolynomial (TVar μ ν lam) ℂ) :
    origin (tripleChartCoordinateMap μ ν lam f) = constantCoeff f := by
  obtain ⟨hl, hr, ho⟩ := tripleChartEvaluation_factors (monomialChartPoint lam)
    (monomialChartPoint μ) (monomialChartPoint ν)
  rw [← AlgHom.comp_apply, comp_tripleChartCoordinateMap, hl, hr, ho]
  have hz : tripleFamilyCoordinates (monomialChartPoint lam) (monomialChartPoint μ) (monomialChartPoint ν) = 0 := by
    funext v
    rcases v with v | v | v <;> simp [tripleFamilyCoordinates, monomialChartPoint]
  rw [hz, aeval_eq_eval, eval_zero]

/-- An ambient polynomial annihilates zeroth homology on the chosen
principal chart exactly when multiplication by some power of its
denominator puts the polynomial in the original union ideal. This
saturation description works for any polynomial lift of the denominator. -/
theorem UnionResolutionChart.mem_kernelEquations_iff (U : UnionResolutionChart μ ν lam)
    (d : MvPolynomial (TVar μ ν lam) ℂ) (hd : tripleChartCoordinateMap μ ν lam d = U.denom)
    (f : MvPolynomial (TVar μ ν lam) ℂ) :
    f ∈ U.kernelEquations ↔ ∃ n : ℕ, d ^ n * f ∈ unionIdeal μ ν lam := by
  let S := Localization.Away U.denom
  let π := tripleChartCoordinateMap μ ν lam
  let J := unionIdeal μ ν lam
  let := U.finiteType
  let := regular_tripleChart_localization (S := S) (.powers U.denom)
  let := U.freeOutput
  let := U.freeInputs
  have hker : (J.map π.toRingHom).comap π.toRingHom = J := by
    rw [Ideal.comap_map_of_surjective' π.toRingHom (tripleChartCoordinateMap_surjective μ ν lam) J,
      sup_eq_left.mpr (ker_tripleChartCoordinateMap_le_unionIdeal U.split)]
  have he (f : MvPolynomial (TVar μ ν lam) ℂ) : f ∈ U.kernelEquations ↔
      ∃ m ∈ Submonoid.powers U.denom, m * π f ∈ J.map π.toRingHom := by
    dsimp only [kernelEquations]
    rw [orderedDualH0_annihilator_eq_union (S := S) U.denom U.split U.firstCell U.secondCell]
    change algebraMap A S (π f) ∈ J.map ((algebraMap A S).comp π.toRingHom) ↔ _
    rw [← Ideal.map_map, IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers U.denom) S]
  have hm (n : ℕ) : d ^ n * f ∈ J ↔ U.denom ^ n * π f ∈ J.map π.toRingHom := by
    conv_lhs => rw [← hker]
    change π (d ^ n * f) ∈ J.map π.toRingHom ↔ _
    rw [map_mul, map_pow, show π d = U.denom from hd]
  rw [he]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, hn⟩
    exact ⟨n, (hm n).mpr hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, ⟨n, rfl⟩, (hm n).mp hn⟩

/-- The kernel equations and the union equations give the same ideal
after any base change in which the resolution denominator is a unit.
This includes local slice rings and their quotients by arbitrary powers
of a position ideal, even when the slice is nonflat. The assertion
compares the defining ideals of the schemes after base change. -/
theorem UnionResolutionChart.map_kernelEquations_of_isUnit (U : UnionResolutionChart μ ν lam)
    {S : Type*} [CommRing S] (φ : MvPolynomial (TVar μ ν lam) ℂ →+* S)
    (d : MvPolynomial (TVar μ ν lam) ℂ) (hd : tripleChartCoordinateMap μ ν lam d = U.denom)
    (hu : IsUnit (φ d)) :
    U.kernelEquations.map φ = (unionIdeal μ ν lam).map φ := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    obtain ⟨n, hn⟩ := (U.mem_kernelEquations_iff d hd f).mp hf
    have h := Ideal.mem_map_of_mem φ hn
    rw [map_mul, map_pow] at h
    exact (Ideal.unit_mul_mem_iff_mem _ (hu.pow n)).mp h
  · apply Ideal.map_mono
    intro f hf
    exact (U.mem_kernelEquations_iff d hd f).mpr ⟨0, by simpa using hf⟩

/-- On every resolution chart the tangent cone of the zeroth homology
annihilator in ambient coordinates is exactly the tangent cone used in
`kTC`. Clearing the open denominator in an annihilating equation multiplies
it by a polynomial with nonzero constant term, which preserves the generated
lowest-degree forms. This includes scheme-theoretic multiplicities. -/
theorem UnionResolutionChart.tangentCone_kernelEquations (U : UnionResolutionChart μ ν lam) :
    tangentConeIdeal U.kernelEquations = tangentConeIdeal (unionIdeal μ ν lam) := by
  obtain ⟨d, hd⟩ := tripleChartCoordinateMap_surjective μ ν lam U.denom
  have h0 : constantCoeff d ≠ 0 := by
    rw [← origin_coordinateMap_eq_constantCoeff, hd]
    exact U.atPoint
  apply le_antisymm
  · apply WGA.tangentConeIdeal_le_of_local
    intro f hf
    obtain ⟨n, hn⟩ := (U.mem_kernelEquations_iff d hd f).mp hf
    exact ⟨d ^ n, by simpa using pow_ne_zero n h0, hn⟩
  · apply Ideal.span_mono ∘ Set.image_mono
    intro f hf
    exact (U.mem_kernelEquations_iff d hd f).mpr ⟨0, by simpa using hf⟩

/-- A function nonzero at the origin is invertible in any jet quotient
that kills all monomials of degree at least `k`. Its difference from its
constant term is nilpotent there. -/
theorem isUnit_mk_of_degGe_le {σ : Type*} {J : Ideal (MvPolynomial σ ℂ)}
    {k : ℕ} (hJ : degGe k ≤ J) {d : MvPolynomial σ ℂ} (h0 : constantCoeff d ≠ 0) :
    IsUnit (Ideal.Quotient.mk J d) := by
  let π := Ideal.Quotient.mk J
  have hn : IsNilpotent (π (d - C (constantCoeff d))) := by
    refine ⟨k, ?_⟩
    rw [← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hd1 : d - C (constantCoeff d) ∈ degGe 1 := StairTC.mem_degGe_one (by simp)
    exact hJ (StairTC.pow_mem_degGe hd1 k)
  have hc := ((isUnit_iff_ne_zero.mpr h0).map (C : ℂ →+* MvPolynomial σ ℂ)).map π
  simpa only [map_sub, add_sub_cancel] using hn.isUnit_add_left_of_commute hc (Commute.all _ _)

/-- Every finite jet of the contracted kernel equations at the monomial
point agrees with the corresponding jet of the union ideal. In the order
`k` truncation the nonconstant part of the denominator is nilpotent, so
the denominator is invertible. This identifies the filtered charts before
taking associated graded pieces, even when the selected open moves under
the torus. -/
theorem UnionResolutionChart.kernelEquations_sup_degGe (U : UnionResolutionChart μ ν lam) (k : ℕ) :
    U.kernelEquations ⊔ degGe k = unionIdeal μ ν lam ⊔ degGe k := by
  obtain ⟨d, hd⟩ := tripleChartCoordinateMap_surjective μ ν lam U.denom
  have h0 : constantCoeff d ≠ 0 := by
    rw [← origin_coordinateMap_eq_constantCoeff, hd]
    exact U.atPoint
  let J := unionIdeal μ ν lam ⊔ degGe k
  let π := Ideal.Quotient.mk J
  have hu : IsUnit (π d) := isUnit_mk_of_degGe_le le_sup_right h0
  apply le_antisymm (sup_le ?_ le_sup_right)
  · apply sup_le_sup_right
    intro f hf
    exact (U.mem_kernelEquations_iff d hd f).mpr ⟨0, by simpa using hf⟩
  · intro f hf
    obtain ⟨n, hn⟩ := (U.mem_kernelEquations_iff d hd f).mp hf
    apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
    apply (hu.pow n).smul_eq_zero.mp
    change π d ^ n * π f = 0
    rw [← map_pow, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hn)

/-- Each finite jet ideal of the ordered kernel is homogeneous for the
geometric plane torus, even if its principal denominator is inhomogeneous.
Consequently every jet quotient has its intrinsic weight decomposition. -/
theorem UnionResolutionChart.kernelJet_homogeneous (U : UnionResolutionChart μ ν lam) (k : ℕ) :
    Geo.IsHomogeneousIdeal (wT μ ν lam) (U.kernelEquations ⊔ degGe k) := by
  rw [U.kernelEquations_sup_degGe]
  intro f hf γ
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
  rw [map_add]
  exact add_mem (Ideal.mem_sup_left (LinCone.unionIdeal_homogeneous μ ν lam a ha γ))
    (Ideal.mem_sup_right (StairTC.weightedHomogeneousComponent_mem_degGe _ γ hb))

/-- In each torus weight the increase in dimension from one kernel jet
to the next is the corresponding Hilbert function of its tangent cone.
This gives the graded dimensions in the numerator of F_K directly from
the finite quotients of the zeroth homology equations. -/
theorem UnionResolutionChart.hilb_kernelCone_add_truncDim (U : UnionResolutionChart μ ν lam)
    (γ : TBasis →₀ ℤ) (hγ : γ .deg = 0) (k : ℕ) :
    Geo.hilb (wT' μ ν lam) (tangentConeIdeal U.kernelEquations)
        (γ + (k : ℤ) • Finsupp.single .deg 1) +
      truncDim (wT μ ν lam) U.kernelEquations γ k =
      truncDim (wT μ ν lam) U.kernelEquations γ (k + 1) := by
  have h := StairTC.hilb_tangentCone_add_truncDim .deg (wT μ ν lam) (wT_deg μ ν lam)
    (unionIdeal μ ν lam) (LinCone.unionIdeal_homogeneous μ ν lam) γ hγ k
  have he (n : ℕ) : truncDim (wT μ ν lam) U.kernelEquations γ n =
      truncDim (wT μ ν lam) (unionIdeal μ ν lam) γ n := by
    let V := Geo.gradedPiece (wT μ ν lam) γ
    exact congrArg (fun J : Ideal (MvPolynomial (TVar μ ν lam) ℂ) =>
      Module.finrank ℂ (V ⧸ (J.restrictScalars ℂ).comap V.subtype)) (U.kernelEquations_sup_degGe n)
  rw [U.tangentCone_kernelEquations, he, he]
  exact h

/-- For a matching triple with nonempty inputs the Tor comparison can be
checked before division. The ambient tangent numerator is nonzero in
`ℚ(q,t)` and stays nonzero under the embedding `φ`. This uses the tangent
space of the ambient chart, with no smoothness hypothesis on the union. -/
theorem UnionResolutionChart.torEuler_eq_corrRestrK_iff_mul_kTS (U : UnionResolutionChart μ ν lam)
    (φ : QQt →+* ℂ) :
    U.torEuler (dualPlaneParameter φ) = φ (corrRestrK μ ν lam) ↔
      U.torEuler (dualPlaneParameter φ) * φ (kEval macQ macT⁻¹ (kTS μ ν lam)) =
        φ (kEval macQ macT⁻¹ (kTC μ ν lam)) := by
  have hTS := tangentSpaceKNonzero_of_kPoly tangentSpaceKPoly μ ν lam U.size_eq
  rw [corrRestrK, if_pos U.size_eq, map_div₀, eq_div_iff ((map_ne_zero φ).mpr hTS)]

/-- Statement F_K is equivalent to a character identity for a single local
complex. The Tor Euler trace times the ambient tangent-space numerator must
equal the numerator of the tangent cone of the annihilator of its own zeroth
homology. The scheme-theoretic identification with the union and the choice
of a free neighborhood have already been discharged. -/
theorem union_correspondence_k_product_iff_kernel_numerator (φ : QQt →+* ℂ) :
    union_correspondence_k_product_eq_macdonald_j_product ↔
      ∀ (μ ν lam : YoungDiagram) (U : UnionResolutionChart μ ν lam), μ ≤ lam → ν ≤ lam →
        U.torEuler (dualPlaneParameter φ) * φ (kEval macQ macT⁻¹ (kTS μ ν lam)) =
          φ (kEval macQ macT⁻¹ (Geo.kPoly (wT' μ ν lam) (tangentConeIdeal U.kernelEquations))) := by
  rw [union_correspondence_k_product_iff_tor_restriction φ]
  simp only [UnionResolutionChart.torEuler_eq_corrRestrK_iff_mul_kTS,
    UnionResolutionChart.tangentCone_kernelEquations, kTC]

end
end UnionCorr
