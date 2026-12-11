import StanleyConj.UnionFKLocalJets
import StanleyConj.UnionOrderedJetTrace

/-!
# The ordered Tor character as a comparison of local jet traces

At every matching triple with nonempty inputs, the normalized trace
identifies the augmentation of the ordered resolution equivariantly.
The point-ideal difference formula then compares the two jet sequences
with the same Tor character as in the fixed-fibre formula for F_K.
-/

open CategoryTheory MvPolynomial Geo UnionCorr.Window.AidealAux Filter
namespace UnionCorr.Isospectral
open FilteredTrace
noncomputable section
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {μ ν lam : YoungDiagram}
local notation "T" => (TBasis → ℂˣ)
local notation "A" => TripleChartRing μ ν lam
local notation "m" => monomialTripleIdeal μ ν lam
local notation "R" => Localization.AtPrime m
local notation "g" => IsScalarTower.toAlgHom ℂ A R
local notation "b" => monomialTripleLocalTorus μ ν lam
local notation "π" => tripleChartCoordinateMap μ ν lam
local notation "ε" => monomialTripleLocalPoint μ ν lam
local notation "J" => Ideal.map (AlgHom.toRingHom (AlgHom.comp g π)) (unionIdeal μ ν lam)
local notation "p" => AlgHom.comp g (tripleChartOutput μ ν lam)
local notation "p₁" => AlgHom.comp g (tripleChartFirst μ ν lam)
local notation "p₂" => AlgHom.comp g (tripleChartSecond μ ν lam)
local notation "Y" => Cell μ ⊕ Cell ν
local notation "ho" => monomialLocalOrderedOutput_stable (μ := μ) (ν := ν) (lam := lam) Y
local notation "hi" => monomialLocalOrderedInputs_stable (μ := μ) (ν := ν) (lam := lam) (Cell μ) (Cell ν)
local notation "forms" => orderedFibreInvariantCochains (ι := Cell μ) (κ := Cell ν) p p₁ p₂
local notation "δ" => orderedFibreInvariantDifferential (ι := Cell μ) (κ := Cell ν) p p₁ p₂
local notation "K" => orderedFibreDualKoszulComplex (ι := Cell μ) (κ := Cell ν) p p₁ p₂
local notation "t" => orderedFamilyDualTorus b p p₁ p₂ ho hi
local notation "pt" => monomialChartPoint
local notation "L" => orderedFibreDualKoszulComplex (ι := Cell μ) (κ := Cell ν) (pt lam) (pt μ) (pt ν)
local notation "F" => fixedDualKernelTorus (ι := Cell μ) (κ := Cell ν) μ ν lam

/-- The transported Tor character equals the alternating trace on the
terms of the fixed dual complex. This uses the comparison of the derived
fibre on a free chart and the Hopf trace identity, with the same bound
of twice the total number of labels. -/
theorem torEuler_eq_fixed_terms (U : UnionResolutionChart μ ν lam) (z : PlaneTorus) :
    U.torEuler z = ∑ i ∈ Finset.range (2 * (μ.size + ν.size) + 1),
      (-1 : ℂ)^i * LinearMap.trace ℂ _ ((F z).f i).hom := by
  let S := Localization.Away U.denom
  let := U.finiteType
  let := regular_tripleChart_localization (S := S) (.powers U.denom)
  let := U.freeOutput
  let := U.freeInputs
  have hf (i : ℕ) : Module.Finite ℂ ((L).X i) := by
    let := finite_orderedFibreInvariantCochains (ι := Cell μ) (κ := Cell ν) (pt lam) (pt μ) (pt ν) i
    change Module.Finite ℂ (Module.Dual ℂ
      (orderedFibreInvariantCochains (ι := Cell μ) (κ := Cell ν) (pt lam) (pt μ) (pt ν) i))
    infer_instance
  have htop : Limits.IsZero ((L).X (2 * (μ.size + ν.size) + 1)) :=
    isZero_orderedDualKoszulTerm_above_dimension (pt lam) (pt μ) (pt ν) _ (by simp [Cell, YoungDiagram.size])
  rw [alternating_trace_eq_homology L (F z) hf _ htop, UnionResolutionChart.torEuler]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg ((-1 : ℂ)^i * ·) (unionMonomialFibreTorus_trace (S := S)
    U.denom U.split U.firstCell U.secondCell U.atPoint i z)

set_option maxHeartbeats 1400000 in
/-- The actual degree-zero term admits an equivariant surjection to the
local union ring, with kernel the first dual boundary. Equivariance is
deduced from the behavior of representatives of multiples of normalized
trace, so this uses the scheme-theoretic augmentation even at collisions. -/
theorem exists_localUnion_augmentation (U : UnionResolutionChart μ ν lam) :
    ∃ q : Module.Dual R (forms 0) →ₗ[R] (R ⧸ J),
      (δ 0).dualMap.range = q.ker ∧ Function.Surjective q ∧
        ∀ (τ : T) y, localUnionOperator μ ν lam τ (q y) = q (t 0 τ y) := by
  exact equivariant_augmentation_of_generator K
    (orderedFamilyTraceClass (ι := Cell μ) (κ := Cell ν) p p₁ p₂ U.inputRank)
    (monomialLocalUnionH0 U) (fun τ r => b τ r) (fun τ y => t 0 τ y)
    (fun τ y => localUnionOperator μ ν lam τ y) (fun _ _ => rfl)
    (fun τ => orderedFamilyDualTorus_traceClass b p p₁ p₂ ho hi τ U.inputRank)

/-- The ambient local ring at a monomial triple is Noetherian. The three
chart algebras are of finite type and this property of the ring passes
to the localization. -/
theorem localTriple_noetherian : IsNoetherianRing R := by
  let : Algebra.FiniteType ℂ (PairChartRing μ ν) :=
    Algebra.FiniteType.trans (S := ChartRing μ) inferInstance inferInstance
  let : Algebra.FiniteType ℂ A := Algebra.FiniteType.trans (S := PairChartRing μ ν) inferInstance inferInstance
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  exact IsLocalization.isNoetherianRing (m).primeCompl R inferInstance

set_option maxHeartbeats 2000000 in
/-- At every matching monomial triple with nonempty inputs, the product
of the border-coordinate differences applied to the union jet traces
eventually equals the Tor Euler character times the same differences
applied to the ambient jet traces. This comparison is valid at collisions.
It requires neither strictness of the resolution nor smoothness of the union. -/
theorem difference_unionJetTrace (U : UnionResolutionChart μ ν lam) (z : PlaneTorus) :
    let τ := planeTorusParameter z
    let w := borderCharacter (μ := μ) (ν := ν) (lam := lam) τ
    ∀ᶠ n in atTop, difference w Finset.univ (unionJetTrace μ ν lam τ) n =
      U.torEuler z * difference w Finset.univ (ambientJetTrace μ ν lam τ) n := by
  intro τ w
  let := localTriple_noetherian (μ := μ) (ν := ν) (lam := lam)
  obtain ⟨hO,hI⟩ := monomialLocalOrdered_free U
  obtain ⟨q,he₀,hs,hq⟩ := exists_localUnion_augmentation U
  rw [torEuler_eq_fixed_terms]
  exact difference_orderedDual_jetTraces b p p₁ p₂ ho hi ε
    (span_localBorder (μ := μ) (ν := ν) (lam := lam)) z
    (localBorder_scales (μ := μ) (ν := ν) (lam := lam) τ)
    (borderCharacter_ne_zero τ) (monomialLocalDualSpecialization U)
    (fun i => monomialLocalDual_exact U _ (Nat.succ_pos i))
    (localUnion_scales (μ := μ) (ν := ν) (lam := lam) τ) q he₀ hs (hq τ)
    (2 * (μ.size + ν.size)) (by simp [Cell, YoungDiagram.size])

end
end UnionCorr.Isospectral
