import StanleyConj.UnionKernelUnion
import StanleyConj.UnionFixedKernelCharacter
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# Derived restriction of the union to a fixed fibre

The projective resolution of the affine union ring computes its derived
restriction by tensoring each term. Arbitrary scalar extension of the dual
Koszul complex agrees with constructing the complex from the specialized
ordered families. Thus even at a collision the higher derived fibres are
the homology of an explicit complex of the two ordered fibre algebras.
-/

open CategoryTheory MvPolynomial
open scoped TensorProduct ChangeOfRings
namespace UnionCorr.Isospectral
noncomputable section
set_option maxSynthPendingDepth 6

section TensorIdentification
open ModuleCat
variable {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (M : ModuleCat R)
variable [a : Algebra R T] (ha : ∀ r, algebraMap R T r = f r)

/-- The categorical extension of scalars along a ring map is the tensor
product for any algebra structure inducing that map. -/
private def extendedModuleEquivTensor : (extendScalars f).obj M ≃ₗ[T] T ⊗[R] M := by
  have he : a = ((algebraMap T T).comp f).toAlgebra := Algebra.algebra_ext _ _ ha
  subst a
  exact LinearEquiv.refl _ _

/-- The tensor identification preserves pure tensors, in particular the
images of generators used to compare differentials. -/
private theorem extendedModuleEquivTensor_tmul (s : T) (x : M) : extendedModuleEquivTensor f M ha (s ⊗ₜ[R,f] x) = s ⊗ₜ[R] x := by
  have he : a = ((algebraMap T T).comp f).toAlgebra := Algebra.algebra_ext _ _ ha
  subst a
  rfl

end TensorIdentification

/-- Extension of scalars preserves addition of module maps: on a pure
tensor this is additivity in the second factor. -/
instance extendScalars_additive {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) :
    (ModuleCat.extendScalars.{0,0,0} f).Additive where
  map_add := by
    intro X Y u v
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change (1 : T) ⊗ₜ[R,f] (u x + v x) = ((1 : T) ⊗ₜ[R,f] u x) + ((1 : T) ⊗ₜ[R,f] v x)
    let : Module R T := Module.compHom T f
    exact TensorProduct.tmul_add _ _ _

section BaseChange
variable {R T : Type} [CommRing R] [CommRing T] [Algebra ℂ R] [Algebra ℂ T]
variable [Algebra R T] [IsScalarTower ℂ R T]
variable {μ ν lam : YoungDiagram} {ι κ : Type} [Fintype ι] [Fintype κ]
variable (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
variable [Module.Free R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)]
variable [Module.Free R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)]
local notation "baseMap" => IsScalarTower.toAlgHom ℂ R T
local notation "L" => orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
local notation "L'" => orderedFibreDualKoszulComplex (ι := ι) (κ := κ) (AlgHom.comp baseMap p)
  (AlgHom.comp baseMap p₁) (AlgHom.comp baseMap p₂)
local notation "F" => ModuleCat.extendScalars (algebraMap R T)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On free ordered charts, tensoring the affine dual kernel along any map
of complex algebras gives the dual kernel of the specialized families.
This is an isomorphism of complexes, including their differentials. -/
def orderedDualKernelBaseChangeIso :
    ((F).mapHomologicalComplex (ComplexShape.down ℕ)).obj L ≅ L' := by
  let h (n : ℕ) := isBaseChange_orderedDualCochainSpecialize (ι := ι) (κ := κ) (S := T) p p₁ p₂ n
  let t (n : ℕ) := extendedModuleEquivTensor (algebraMap R T) ((L).X n) (fun _ => rfl)
  refine HomologicalComplex.Hom.isoOfComponents (fun n => ((t n).trans (h n).equiv).toModuleIso) ?_
  intro i j hij
  obtain rfl : j + 1 = i := hij
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change ((L').d (j+1) j).hom ((h (j+1)).equiv ((t (j+1)) ((1 : T) ⊗ₜ[R,algebraMap R T] x))) =
    (h j).equiv ((t j) ((1 : T) ⊗ₜ[R,algebraMap R T] ((L).d (j+1) j).hom x))
  rw [extendedModuleEquivTensor_tmul, extendedModuleEquivTensor_tmul,
    (h (j+1)).equiv_tmul, (h j).equiv_tmul, one_smul, one_smul]
  simp only [orderedFibreDualKoszulComplex, dualModuleCochainComplex, ChainComplex.of_d,
    orderedFibreInvariantKoszulComplex, CochainComplex.of_d, ModuleCat.hom_ofHom]
  exact (orderedDualCochainSpecialize_boundary (ι := ι) (κ := κ) (S := T) p p₁ p₂ j x).symm

end BaseChange

section DerivedFibre
variable {μ ν lam : YoungDiagram} {S : Type} [CommRing S] [Algebra ℂ S]
local notation "A" => TripleChartRing μ ν lam
variable [Algebra (TripleChartRing μ ν lam) S] [IsScalarTower ℂ (TripleChartRing μ ν lam) S]
local notation "chartMap" => IsScalarTower.toAlgHom ℂ (TripleChartRing μ ν lam) S
local notation "p₁" => AlgHom.comp chartMap (tripleChartFirst μ ν lam)
local notation "p₂" => AlgHom.comp chartMap (tripleChartSecond μ ν lam)
local notation "p₃" => AlgHom.comp chartMap (tripleChartOutput μ ν lam)
local notation "J" => Ideal.map (AlgHom.toRingHom (AlgHom.comp chartMap (tripleChartCoordinateMap μ ν lam))) (unionIdeal μ ν lam)
variable (s : TripleChartRing μ ν lam) [hS : IsLocalization.Away s S] [Algebra.FiniteType ℂ S] [IsRegularRing S]
variable [Module.Free S (MvPolynomial ((Cell μ ⊕ Cell ν) × Fin 2) S ⧸ orderedSpectrumFibreIdeal lam (Cell μ ⊕ Cell ν)
  ((IsScalarTower.toAlgHom ℂ (TripleChartRing μ ν lam) S).comp (tripleChartOutput μ ν lam)))]
variable [Module.Free S (MvPolynomial ((Cell μ ⊕ Cell ν) × Fin 2) S ⧸ orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν)
  ((IsScalarTower.toAlgHom ℂ (TripleChartRing μ ν lam) S).comp (tripleChartFirst μ ν lam))
  ((IsScalarTower.toAlgHom ℂ (TripleChartRing μ ν lam) S).comp (tripleChartSecond μ ν lam)))]

variable {T : Type} [CommRing T] [Algebra ℂ T] [Algebra S T] [IsScalarTower ℂ S T]
local notation "specialize" => IsScalarTower.toAlgHom ℂ S T

/-- All left-derived scalar extensions of the union ring are computed by
the affine dual complex of the specialized ordered families. In particular
this computes the higher Tor groups at any complex point of the regular
principal free open, including points where the inputs share support. -/
def unionLeftDerivedBaseChangeIso (e : Cell lam ≃ Cell μ ⊕ Cell ν) (i : Cell μ) (j : Cell ν) (n : ℕ) :
    ((ModuleCat.extendScalars.{0,0,0} (algebraMap S T)).leftDerived n).obj (ModuleCat.of S (S ⧸ J)) ≅
      (orderedFibreDualKoszulComplex (ι := Cell μ) (κ := Cell ν)
        (AlgHom.comp specialize p₃) (AlgHom.comp specialize p₁) (AlgHom.comp specialize p₂)).homology n :=
  (orderedDualKernelUnionResolution (S := S) s e i j).isoLeftDerivedObj
      (ModuleCat.extendScalars (algebraMap S T)) n ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat T) (ComplexShape.down ℕ) n).mapIso
      (orderedDualKernelBaseChangeIso (ι := Cell μ) (κ := Cell ν) (T := T) p₃ p₁ p₂)

local notation "originEval" => tripleChartEvaluation (monomialChartPoint lam)
  (monomialChartPoint μ) (monomialChartPoint ν)

/-- Evaluation at the triple of monomial ideals on a principal chart where
the defining denominator is nonzero at that triple. -/
def monomialPointOnPrincipalOpen (hs : originEval s ≠ 0) : S →ₐ[ℂ] ℂ :=
  IsLocalization.Away.liftAlgHom s (f := originEval) (isUnit_iff_ne_zero.mpr hs)

/-- At the actual monomial fixed point on a regular principal free open,
the higher scalar extensions of the union ring are the homology groups of
the complex with its three monomial fibres. This is the underlying
vector-space identification used to transport the fixed-complex action. -/
def unionMonomialFibreIso (e : Cell lam ≃ Cell μ ⊕ Cell ν) (i : Cell μ) (j : Cell ν)
    (hs : originEval s ≠ 0) (n : ℕ) :
    ((ModuleCat.extendScalars (monomialPointOnPrincipalOpen (S := S) s hs).toRingHom).leftDerived n).obj
      (ModuleCat.of S (S ⧸ J)) ≅
      (orderedFibreDualKoszulComplex (ι := Cell μ) (κ := Cell ν) (monomialChartPoint lam)
        (monomialChartPoint μ) (monomialChartPoint ν)).homology n := by
  let q := monomialPointOnPrincipalOpen (S := S) s hs
  let : Algebra S ℂ := q.toRingHom.toAlgebra
  let : IsScalarTower ℂ S ℂ := IsScalarTower.of_algebraMap_eq' q.comp_algebraMap.symm
  have hq : (IsScalarTower.toAlgHom ℂ S ℂ).comp chartMap = originEval := by
    apply AlgHom.ext
    intro b
    exact IsLocalization.Away.lift_eq s (S := S) (isUnit_iff_ne_zero.mpr hs) b
  obtain ⟨h₁,h₂,h₃⟩ := tripleChartEvaluation_factors (monomialChartPoint lam)
    (monomialChartPoint μ) (monomialChartPoint ν)
  let v := unionLeftDerivedBaseChangeIso (S := S) (T := ℂ) s e i j n
  have hr : algebraMap S ℂ = (monomialPointOnPrincipalOpen (S := S) s hs).toRingHom := rfl
  simpa only [← AlgHom.comp_assoc, hq, h₁, h₂, h₃, hr] using v

/-- The fixed-complex torus action transported to the actual derived fibre
of the affine union ring. Agreement with the torus action obtained from
equivariant localization is a further geometric comparison. -/
def unionMonomialFibreTorus (e : Cell lam ≃ Cell μ ⊕ Cell ν) (i : Cell μ) (j : Cell ν)
    (hs : originEval s ≠ 0) (n : ℕ) : Representation ℂ PlaneTorus
      (((ModuleCat.extendScalars (monomialPointOnPrincipalOpen (S := S) s hs).toRingHom).leftDerived n).obj
        (ModuleCat.of S (S ⧸ J))) :=
  (unionMonomialFibreIso (S := S) s e i j hs n).toLinearEquiv.symm.conjRingEquiv.toMonoidHom.comp
    (fixedDualHomologyTorus (ι := Cell μ) (κ := Cell ν) μ ν lam n)

/-- In every degree the transported action on Tor has exactly the trace of
the fixed complex, so its alternating trace is the same finite block average. -/
theorem unionMonomialFibreTorus_trace (e : Cell lam ≃ Cell μ ⊕ Cell ν) (i : Cell μ) (j : Cell ν)
    (hs : originEval s ≠ 0) (n : ℕ) (t : PlaneTorus) :
    LinearMap.trace ℂ _ (unionMonomialFibreTorus (S := S) s e i j hs n t) =
      LinearMap.trace ℂ _ (fixedDualHomologyTorus (ι := Cell μ) (κ := Cell ν) μ ν lam n t) :=
  LinearMap.trace_conj' _ (unionMonomialFibreIso (S := S) s e i j hs n).toLinearEquiv.symm

end DerivedFibre
end
end UnionCorr.Isospectral
