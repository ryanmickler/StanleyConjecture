import StanleyConj.UnionFKSpecializedUnion
import StanleyConj.UnionFixedLocalTorus
import StanleyConj.UnionRelativeTorusBaseChange

/-!
# Specialization of the equivariant ordered complex at the monomial triple

The torus acts on the full ambient local ring. At a matching triple
with positive input lengths, Haiman's flatness theorem gives free
ordered algebras over that ring. Evaluation is therefore an equivariant
base change of the dual complex in every degree.
-/

open CategoryTheory MvPolynomial Geo UnionCorr.Window.AidealAux
namespace UnionCorr.Isospectral
noncomputable section
set_option maxSynthPendingDepth 6
set_option backward.isDefEq.respectTransparency false

variable {μ ν lam : YoungDiagram}
local notation "T" => (TBasis → ℂˣ)
local notation "A" => TripleChartRing μ ν lam
local notation "m" => monomialTripleIdeal μ ν lam
local notation "R" => Localization.AtPrime m
local notation "g" => IsScalarTower.toAlgHom ℂ A R
local notation "b" => monomialTripleLocalTorus μ ν lam
local notation "p" => AlgHom.comp g (tripleChartOutput μ ν lam)
local notation "p₁" => AlgHom.comp g (tripleChartFirst μ ν lam)
local notation "p₂" => AlgHom.comp g (tripleChartSecond μ ν lam)
local notation "Y" => Cell μ ⊕ Cell ν
local notation "origin" => tripleChartEvaluation (monomialChartPoint lam) (monomialChartPoint μ) (monomialChartPoint ν)
local notation "π" => tripleChartCoordinateMap μ ν lam

/-- In the local ring each border coordinate transforms by its chart
weight. This calculation applies before imposing any union equation. -/
theorem monomialTripleLocalTorus_coordinate (τ : T) (v : TVar μ ν lam) :
    b τ (g (π (X v))) = (chiU (wT μ ν lam v) τ : ℂ) • g (π (X v)) := by
  rw [show b τ (g (π (X v))) = g (tripleChartTorus μ ν lam τ (π (X v))) from
    monomialTripleLocalTorus_algebraMap τ _]
  rw [← AlgHom.comp_apply (tripleChartTorus μ ν lam τ), tripleChartTorus_coordinates, AlgHom.comp_apply,
    chartWeightScale_homogeneous _ τ (isWeightedHomogeneous_X ℂ _ v), map_smul, map_smul]

/-- Over the ambient local ring the ideal of the ordered output family
is stable under simultaneous scaling of border entries and labels. -/
theorem monomialLocalOrderedOutput_stable (η : Type) [Fintype η] :
    StableOrderedIdeal b η (orderedSpectrumFibreIdeal lam η p) := by
  intro τ
  apply orderedFamilyScale_preserves
  intro v
  simpa only [tripleChartCoordinateMap, aeval_X, tripleFamilyCoordinates, chartHomEquiv, wT,
    Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, AlgHom.comp_apply] using
    (monomialTripleLocalTorus_coordinate (μ := μ) (ν := ν) (lam := lam) τ (.inr (.inr v)))

/-- Both ordered input blocks over the ambient local ring are jointly
stable, including where their supports meet. -/
theorem monomialLocalOrderedInputs_stable (ι κ : Type) [Fintype ι] [Fintype κ] :
    StableOrderedIdeal b (ι ⊕ κ) (orderedSpectrumFibreProductIdeal ι κ p₁ p₂) := by
  intro τ
  apply orderedFamilyScale_preserves_product <;> intro v
  · simpa only [tripleChartCoordinateMap, aeval_X, tripleFamilyCoordinates, chartHomEquiv, wT,
      Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, AlgHom.comp_apply] using
      (monomialTripleLocalTorus_coordinate (μ := μ) (ν := ν) (lam := lam) τ (.inl v))
  · simpa only [tripleChartCoordinateMap, aeval_X, tripleFamilyCoordinates, chartHomEquiv, wT,
      Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, AlgHom.comp_apply] using
      (monomialTripleLocalTorus_coordinate (μ := μ) (ν := ν) (lam := lam) τ (.inr (.inl v)))

variable (μ ν lam) in
/-- Evaluation of an ambient germ at the monomial triple. Each
denominator in the local ring has nonzero value there. -/
def monomialTripleLocalPoint : R →ₐ[ℂ] ℂ :=
  IsLocalization.liftAlgHom (M := (m).primeCompl) (f := origin)
    (fun a => isUnit_iff_ne_zero.mpr a.property)

local notation "ε" => monomialTripleLocalPoint μ ν lam

/-- Evaluating a polynomial chart function as a germ gives its original
value. In particular the three localized families have the specified
monomial residue fibres. -/
theorem monomialTripleLocalPoint_comp : (ε).comp g = origin :=
  AlgHom.ext fun a => IsLocalization.lift_eq (M := (m).primeCompl) (S := R)
    («g» := (origin).toRingHom) (fun v => isUnit_iff_ne_zero.mpr v.property) a

/-- Evaluation from the ambient local ring to its complex residue
field intertwines the geometric action with the trivial base action. -/
theorem monomialTripleLocalPoint_equivariant (τ : T) : (ε).comp (b τ) = ε := by
  apply IsLocalization.algHom_ext (m).primeCompl
  apply AlgHom.ext
  intro a
  change ε (b τ (algebraMap A R a)) = ε (algebraMap A R a)
  rw [monomialTripleLocalTorus_algebraMap]
  exact (AlgHom.congr_fun monomialTripleLocalPoint_comp _).trans
    ((AlgHom.congr_fun (tripleChartTorus_fixes_origin τ) a).trans (AlgHom.congr_fun monomialTripleLocalPoint_comp a).symm)

/-- Restricting the germ of each universal family to the closed point
recovers the corresponding monomial ideal with its chosen chart basis. -/
theorem monomialTripleLocalPoint_factors :
    (ε).comp p = monomialChartPoint lam ∧
      (ε).comp p₁ = monomialChartPoint μ ∧ (ε).comp p₂ = monomialChartPoint ν := by
  obtain ⟨h₁, h₂, h₃⟩ := tripleChartEvaluation_factors (μ := μ) (ν := ν) (lam := lam)
    (monomialChartPoint lam) (monomialChartPoint μ) (monomialChartPoint ν)
  simp only [← AlgHom.comp_assoc, monomialTripleLocalPoint_comp, h₁, h₂, h₃, and_self]

local notation "Io" => orderedSpectrumFibreIdeal lam Y p
local notation "Ji" => orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) p₁ p₂
local notation "ho" => monomialLocalOrderedOutput_stable (μ := μ) (ν := ν) (lam := lam) Y
local notation "hi" => monomialLocalOrderedInputs_stable (μ := μ) (ν := ν) (lam := lam) (Cell μ) (Cell ν)

/-- Haiman, *Hilbert schemes, polygraphs and the Macdonald positivity
conjecture*, Theorem 1 and §5.1 before Theorem 6 (arXiv:math/0010246v2,
p. 57), gives flatness of each ordered cover. Hence both ordered algebras
are free over the ambient local ring
at every matching triple with two nonempty inputs. Finiteness and
Noetherianity supply finite presentation before local freeness is used. -/
theorem monomialLocalOrdered_free (U : UnionResolutionChart μ ν lam) :
    Module.Free R (MvPolynomial (Y × Fin 2) R ⧸ Io) ∧
      Module.Free R (MvPolynomial (Y × Fin 2) R ⧸ Ji) := by
  let : Nonempty (Cell μ) := ⟨U.firstCell⟩
  let : Nonempty (Cell ν) := ⟨U.secondCell⟩
  let := tripleChartRing_finiteType μ ν lam
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  let : IsNoetherianRing R := IsLocalization.isNoetherianRing (m).primeCompl R inferInstance
  let := orderedSpectrumFibre_finite (ι := Y) p
  let := orderedSpectrumFibreProduct_finite (ι := Cell μ) (κ := Cell ν) p₁ p₂
  let := orderedSpectrumFibre_flat (ι := Y) p
    ((Fintype.card_congr U.split).symm.trans (by simp [Cell, YoungDiagram.size]))
  let := orderedSpectrumFibreProduct_flat (ι := Cell μ) (κ := Cell ν) p₁ p₂
    (by simp [Cell, YoungDiagram.size]) (by simp [Cell, YoungDiagram.size])
  exact ⟨Module.free_of_flat_of_isLocalRing, Module.free_of_flat_of_isLocalRing⟩

/-- At the ambient local ring the ordered dual complex is exact in every
positive degree. The cycle-height bound and Peskine–Szpiro, *Dimension projective finie et cohomologie locale*,
I, Lemma 1.8, apply to this localization because it is regular and both ordered algebras
are free. The conclusion precedes tensoring with the residue field. -/
theorem monomialLocalDual_exact (U : UnionResolutionChart μ ν lam) (n : ℕ) (hn : 0 < n) :
    (orderedFibreDualKoszulComplex (ι := Cell μ) (κ := Cell ν) p p₁ p₂).ExactAt n := by
  obtain ⟨hO, hI⟩ := monomialLocalOrdered_free U
  let := regular_tripleChart_localization (S := R) (m).primeCompl
  apply localizedTripleKernel_exact_of_regular (S := R) (m).primeCompl _ n hn
  rw [← Fintype.card_sum, ← Fintype.card_congr U.split]
  simp [Cell, YoungDiagram.size]

/-- Over the ambient local ring itself, the quotient by the localized
union ideal identifies with zeroth dual homology by the normalized trace.
Together with positive-degree exactness, this supplies the homology of
the ordered complex over the torus-stable local ring. -/
theorem monomialLocalUnionH0 (U : UnionResolutionChart μ ν lam) :
    OrderedTracePresentation p p₁ p₂ ((unionIdeal μ ν lam).map ((g).comp π).toRingHom) U.inputRank := by
  apply U.specializedUnionH0 g
  exact (IsLocalization.AtPrime.isUnit_to_map_iff R m U.denom).mpr U.atPoint

local notation "K" => orderedFibreDualKoszulComplex (ι := Cell μ) (κ := Cell ν) p p₁ p₂
local notation "J" => Ideal.map (AlgHom.toRingHom (AlgHom.comp g π)) (unionIdeal μ ν lam)

/-- Use multiplication on the triple chart ring as the scalar action
when forming modules over its localization. -/
local instance tripleChartSelfAction : DistribMulAction A A :=
  (inferInstance : Module A A).toDistribMulAction

/-- At a matching monomial triple with nonempty inputs, the actual
local ordered complex is a projective resolution of the local union
ring. Its augmentation sends the normalized trace class to one.
The ambient local ring is preserved by the geometric torus. -/
def monomialLocalUnionResolution (U : UnionResolutionChart μ ν lam) :
    ProjectiveResolution (ModuleCat.of R (R ⧸ J)) := by
  let := (monomialLocalOrdered_free U).1
  let := (monomialLocalOrdered_free U).2
  let e := Classical.choose (monomialLocalUnionH0 U)
  refine projectiveResolutionOfHomologyZero K e.symm.toModuleIso ?_ (monomialLocalDual_exact U)
  intro n
  let : Module.Projective R ((K).X n) :=
    (orderedDualKoszulTerm_finite_projective (ι := Cell μ) (κ := Cell ν) p p₁ p₂ n).2
  infer_instance

/-- Derived restriction of the local union ring to its monomial residue
point is the homology of the closed ordered complex, including the higher
Tor groups at a collision. The comparison tensors the local projective
resolution term by term. Its scalar-extension maps commute with the
geometric action by `monomialLocalDualSpecialization` below. -/
def monomialLocalDerivedFibreIso (U : UnionResolutionChart μ ν lam) (n : ℕ) :
    ((ModuleCat.extendScalars (ε).toRingHom).leftDerived n).obj (ModuleCat.of R (R ⧸ J)) ≅
      (orderedFibreDualKoszulComplex (ι := Cell μ) (κ := Cell ν)
        (monomialChartPoint lam) (monomialChartPoint μ) (monomialChartPoint ν)).homology n := by
  let := (monomialLocalOrdered_free U).1
  let := (monomialLocalOrdered_free U).2
  let := (ε).toRingHom.toAlgebra
  let : IsScalarTower ℂ R ℂ := IsScalarTower.of_algebraMap_eq' (ε).comp_algebraMap.symm
  let baseMap := IsScalarTower.toAlgHom ℂ R ℂ
  have hz : baseMap = ε := rfl
  have hr : algebraMap R ℂ = (ε).toRingHom := rfl
  obtain ⟨h₃, h₁, h₂⟩ := monomialTripleLocalPoint_factors (μ := μ) (ν := ν) (lam := lam)
  let e : ((ModuleCat.extendScalars (algebraMap R ℂ)).leftDerived n).obj (ModuleCat.of R (R ⧸ J)) ≅
      (orderedFibreDualKoszulComplex (ι := Cell μ) (κ := Cell ν)
        (baseMap.comp p) (baseMap.comp p₁) (baseMap.comp p₂)).homology n :=
    (monomialLocalUnionResolution U).isoLeftDerivedObj (ModuleCat.extendScalars (algebraMap R ℂ)) n ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.down ℕ) n).mapIso
      (orderedDualKernelBaseChangeIso (ι := Cell μ) (κ := Cell ν) («T» := ℂ) p p₁ p₂)
  simpa only [hz, hr, h₃, h₁, h₂] using e

/-- The geometric action on the dual ordered kernel over the ambient
local ring, before taking the residue fibre or passing to the union. -/
def monomialLocalDualTorus (n : ℕ) :=
  orderedFamilyDualTorus b p p₁ p₂ ho hi n

/-- At a matching monomial triple with nonempty inputs, evaluating ambient
germs gives the closed dual Koszul complex by scalar extension in each
degree. The same maps specialize the boundaries and normalized trace and
intertwine geometric scaling with the fixed-complex chain operators used
in the Tor character. This statement includes triples on the collision locus. -/
theorem monomialLocalDualSpecialization (U : UnionResolutionChart μ ν lam) :
    HasMonomialDualSpecialization b p p₁ p₂ ho hi ε := by
  obtain ⟨hO, hI⟩ := monomialLocalOrdered_free U
  obtain ⟨hout, hleft, hright⟩ := monomialTripleLocalPoint_factors (μ := μ) (ν := ν) (lam := lam)
  exact hasMonomialDualSpecialization_of_free b p p₁ p₂ ho hi ε
    (monomialTripleLocalPoint_equivariant (μ := μ) (ν := ν) (lam := lam)) hout hleft hright

end
end UnionCorr.Isospectral
