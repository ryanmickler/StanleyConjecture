import StanleyConj.UnionFilteredResolution
import StanleyConj.UnionFilteredAugmentation
import StanleyConj.UnionRelativeTorusBaseChange
import Mathlib.RingTheory.LocalRing.Module

/-!
# Jet traces on the ordered resolution over a local base

Work over a Noetherian local complex algebra. At a point with free ordered
algebras the dual invariant terms are finite free. Equivariant specialization
determines their jet characters. If the augmented complex is exact, the
coordinate differences compare the resolved module with the ambient ring.
-/

open CategoryTheory MvPolynomial Filter
namespace UnionCorr.Isospectral
open FilteredTrace
noncomputable section
set_option maxSynthPendingDepth 6
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {μ ν lam : YoungDiagram} {ι κ : Type} [Fintype ι] [Fintype κ]
variable {R : Type} [CommRing R] [Algebra ℂ R]
local notation "T" => (TBasis → ℂˣ)
variable (b : T →* (R →ₐ[ℂ] R))
variable (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
variable (ho : StableOrderedIdeal b (ι ⊕ κ) (orderedSpectrumFibreIdeal lam (ι ⊕ κ) p))
variable (hi : StableOrderedIdeal b (ι ⊕ κ) (orderedSpectrumFibreProductIdeal ι κ p₁ p₂))
local notation "forms" => orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂
local notation "δ" => orderedFibreInvariantDifferential (ι := ι) (κ := κ) p p₁ p₂
local notation "K" => orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
local notation "t" => orderedFamilyDualTorus b p p₁ p₂ ho hi
local notation "pt" => monomialChartPoint
local notation "F" => fixedDualKernelTorus (ι := ι) (κ := κ) μ ν lam
variable {σ : Type} {x : σ → R} {w : σ → ℂ}

/-- Exactness of the dual complex at a positive degree identifies the
incoming range with the outgoing kernel for the actual dual maps. -/
theorem orderedDual_exact_range (i : ℕ) (he : (K).ExactAt (i+1)) :
    (δ (i+1)).dualMap.range = (δ i).dualMap.ker := by
  have h : ((K).d (i+1+1) (i+1)).hom.range = ((K).d (i+1) i).hom.ker :=
    positive_exact_range K i he
  simpa only [orderedFibreDualKoszulComplex, dualModuleCochainComplex, ChainComplex.of_d,
    orderedFibreInvariantKoszulComplex, CochainComplex.of_d, ModuleCat.hom_ofHom] using h

/-- Multiplication by a coordinate on a dual term has the same character
as on the base, by semilinearity of the geometric action. -/
theorem orderedDual_scales (τ : T) (hb : Scales x w (b τ).toLinearMap) (i : ℕ) :
    Scales x w (t i τ) := by
  intro v y
  have hx : b τ (x v) = w v • x v := by
    simpa only [AlgHom.toLinearMap_apply, smul_eq_mul, mul_one, map_one] using hb v 1
  rw [orderedFamilyDualTorus_smul, hx, smul_assoc]

variable [IsNoetherianRing R] [IsLocalRing R]
variable [Module.Free R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)]
variable [Module.Free R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)]
variable (ε : R →ₐ[ℂ] ℂ) (hx : Ideal.span (Set.range x) = RingHom.ker ε)
variable (z : PlaneTorus) (hb : Scales x w (b (planeTorusParameter z)).toLinearMap)

/-- For every jet order, an equivariant specialization to the monomial
triple computes the trace of the corresponding dual term as the fixed
term trace times the base jet trace. Both ordered algebras are assumed
free over the local base. -/
theorem orderedDual_jetTraces (hsp : HasMonomialDualSpecialization b p p₁ p₂ ho hi ε) (i k : ℕ) :
    jetTraces hx (orderedDual_scales b p p₁ p₂ ho hi _ hb i) k =
      LinearMap.trace ℂ _ ((F z).f i).hom * jetTraces hx hb k := by
  have h := orderedDualKoszulTerm_finite_projective (ι := ι) (κ := κ) p p₁ p₂ i
  let : Module.Finite R (Module.Dual R (forms i)) := h.1
  let : Module.Projective R (Module.Dual R (forms i)) := h.2
  let : Module.Free R (Module.Dual R (forms i)) := Module.free_of_flat_of_isLocalRing
  let := ε.toRingHom.toAlgebra
  obtain ⟨sp,hbase,_,_,hact⟩ := hsp
  let V := Module.Dual ℂ (orderedFibreInvariantCochains (ι := ι) (κ := κ) (pt lam) (pt μ) (pt ν) i)
  let op : V →ₗ[ℂ] V := ((F z).f i).hom
  exact jetTraces_free (M := Module.Dual R (forms i)) ε rfl hx hb
    (orderedDual_scales b p p₁ p₂ ho hi _ hb i)
    (orderedFamilyDualTorus_smul b p p₁ p₂ ho hi i (planeTorusParameter z)) rfl op (sp i)
    (hbase i) (hact i z) k

/-- Suppose the ordered dual complex resolves a module over the local
base equivariantly, with both ordered algebras free. After applying the
coordinate differences, its high jet traces equal those of the base
times the alternating trace on the terms of the monomial specialization. -/
theorem difference_orderedDual_jetTraces [Fintype σ]
    (hw : ∀ v, w v ≠ 0) (hsp : HasMonomialDualSpecialization b p p₁ p₂ ho hi ε)
    (hex : ∀ i, (K).ExactAt (i+1))
    {C : Type} [AddCommGroup C] [Module R C] [Module ℂ C] [IsScalarTower ℂ R C]
    {u : C →ₗ[ℂ] C} (hu : Scales x w u)
    (q : Module.Dual R (forms 0) →ₗ[R] C) (he₀ : (δ 0).dualMap.range = q.ker)
    (hs : Function.Surjective q) (hq : ∀ y, u (q y) = q (t 0 (planeTorusParameter z) y))
    (N : ℕ) (hN : 2 * (Fintype.card ι + Fintype.card κ) ≤ N) :
    ∀ᶠ n in atTop, difference w Finset.univ (jetTraces hx hu) n =
      (∑ i ∈ Finset.range (N+1), (-1 : ℂ)^i * LinearMap.trace ℂ _ ((F z).f i).hom) *
        difference w Finset.univ (jetTraces hx hb) n := by
  let P := fun i => Module.Dual R (forms i)
  let d := fun i => (δ i).dualMap
  let τ := planeTorusParameter z
  let : ∀ i, Module.Finite R (P i) := fun i =>
    (orderedDualKoszulTerm_finite_projective (ι := ι) (κ := κ) p p₁ p₂ i).1
  have htop : Limits.IsZero ((K).X (N+1)) :=
    isZero_orderedDualKoszulTerm_above_dimension p p₁ p₂ _ (Nat.lt_succ_of_le hN)
  have hz : d N = 0 := by
    let : Subsingleton (P (N+1)) := ModuleCat.isZero_iff_subsingleton.mp htop
    apply LinearMap.ext
    intro v
    rw [Subsingleton.elim v 0, map_zero, map_zero]
  exact difference_jetTraces_euler P d q (fun i => t i τ) ε rfl hx hw
    (orderedDual_scales b p p₁ p₂ ho hi τ hb) hu
    (orderedFamilyDualTorus_boundary b p p₁ p₂ ho hi τ) hq
    (fun i => orderedDual_exact_range p p₁ p₂ i (hex i)) he₀ hs N hz
    (fun i => LinearMap.trace ℂ _ ((F z).f i).hom) (jetTraces hx hb)
    (orderedDual_jetTraces b p p₁ p₂ ho hi ε hx z hb hsp)

end
end UnionCorr.Isospectral
