import StanleyConj.UnionKoszulContraction
import StanleyConj.UnionKernelCycleEquations
import Mathlib.Algebra.Homology.ShortComplex.Linear

/-!
# Scheme-theoretic support of all affine kernel homology

The two polynomial actions on coordinate cochains are homotopic. The Reynolds
projection splits the block-invariant complex, and termwise duality carries
the resulting homotopy to the affine kernel. Consequently every cycle-addition
equation kills homology in every degree, including over nonreduced bases.
-/

open CategoryTheory MvPolynomial

namespace UnionCorr.Isospectral
noncomputable section

/-- A null-homotopy for scalar multiplication on cochains dualizes to a
null-homotopy for the same scalar on the dual chain complex. The argument
uses only precomposition. It requires no exactness of linear duality. -/
def dualModuleCochainScalarHomotopy {R : Type*} [CommRing R] {K : CochainComplex (ModuleCat R) ℕ}
    (c : R) (u : Homotopy (c • 𝟙 K) 0) : Homotopy (c • 𝟙 (dualModuleCochainComplex K)) 0 := by
  let L := dualModuleCochainComplex K
  let h (i j : ℕ) : L.X i ⟶ L.X j := ModuleCat.ofHom (u.hom j i).hom.dualMap
  have hd (k : ℕ) : L.d (k+1) k = ModuleCat.ofHom (K.d k (k+1)).hom.dualMap := by
    simp [L, dualModuleCochainComplex]
  refine { hom := h, zero := ?_, comm := ?_ }
  · intro i j hij
    dsimp [h]
    rw [u.zero j i (fun e => hij e)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro ℓ
    apply LinearMap.ext
    exact fun _ => ℓ.map_zero
  · intro n
    have hu := u.comm n
    cases n with
    | zero =>
      rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex, add_zero,
        HomologicalComplex.zero_f_apply, add_zero] at hu
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add,
        HomologicalComplex.zero_f_apply, add_zero, hd]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro ℓ
      apply LinearMap.ext
      intro x
      let b : Module.Dual R (K.X 0) := ℓ
      have he := congrArg (fun a : K.X 0 ⟶ K.X 0 => b (a.hom x)) hu
      change c • b x = b ((u.hom 1 0).hom ((K.d 0 1).hom x))
      change b (c • x) = b ((u.hom 1 0).hom ((K.d 0 1).hom x)) at he
      simpa only [map_smul] using he
    | succ n =>
      rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex,
        HomologicalComplex.zero_f_apply, add_zero] at hu
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
        HomologicalComplex.zero_f_apply, add_zero, hd, hd]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro ℓ
      apply LinearMap.ext
      intro x
      let a : Module.Dual R (K.X (n+1)) := ℓ
      have he := congrArg (fun f : K.X (n+1) ⟶ K.X (n+1) => a (f.hom x)) hu
      change c • a x = a ((K.d n (n+1)).hom ((u.hom (n+1) n).hom x)) +
        a ((u.hom (n+2) (n+1)).hom ((K.d (n+1) (n+2)).hom x))
      rw [add_comm (a ((K.d n (n+1)).hom ((u.hom (n+1) n).hom x)))]
      change a (c • x) = a ((u.hom (n+2) (n+1)).hom ((K.d (n+1) (n+2)).hom x) +
        (K.d n (n+1)).hom ((u.hom (n+1) n).hom x)) at he
      simpa only [map_smul, map_add] using he

/-- A null-homotopic scalar on a complex of modules belongs to the annihilator
of every homology module. Scalar multiplication commutes with the homology
functor, and chain-homotopic endomorphisms induce the same map. -/
theorem mem_annihilator_homology_of_scalar_nullhomotopic {R : Type*} [CommRing R] {ι : Type*}
    {s : ComplexShape ι} (K : HomologicalComplex (ModuleCat R) s) (c : R)
    (h : Homotopy (c • 𝟙 K) 0) (n : ι) : c ∈ Module.annihilator R (K.homology n) := by
  have he := h.homologyMap_eq n
  rw [HomologicalComplex.homologyMap_zero] at he
  have hlin : HomologicalComplex.homologyMap (c • 𝟙 K) n = c • 𝟙 (K.homology n) := by
    let F := HomologicalComplex.shortComplexFunctor (ModuleCat R) s n
    change ShortComplex.homologyMap (F.map (c • 𝟙 K)) = _
    have hF : F.map (c • 𝟙 K) = c • 𝟙 (F.obj K) := rfl
    rw [hF, ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
    rfl
  rw [hlin] at he
  exact Module.mem_annihilator.mpr (fun x => congrArg (fun f : K.homology n ⟶ K.homology n => f.hom x) he)

variable {μ ν lam : YoungDiagram} {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommRing R] [Algebra ℂ R]
variable (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
local notation "A" => MvPolynomial ((ι ⊕ κ) × Fin 2) R
local notation "I" => orderedSpectrumFibreIdeal lam (ι ⊕ κ) p
local notation "J" => orderedSpectrumFibreProductIdeal ι κ p₁ p₂
local notation "M" => (A ⧸ I)
local notation "N" => (A ⧸ J)
local notation "K" => orderedFibreInvariantKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
local notation "L" => orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
local notation "F" => coordinateKoszulComplex (σ := (ι ⊕ κ) × Fin 2) (R := R) M N

/-- The degreewise Reynolds projection splits the invariant complex as a
cochain complex. In particular every scalar contraction of the full coordinate
complex restricts, after averaging, to the invariant complex. -/
private theorem orderedInvariantComplex_retract : ∃ (i : K ⟶ F) (a : F ⟶ K), i ≫ a = 𝟙 K := by
  let i : K ⟶ F := CochainComplex.ofHom (fun n => ModuleCat.ofHom
    (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n).subtype) fun n => by
      apply ModuleCat.hom_ext
      simp only [orderedFibreInvariantKoszulComplex, coordinateKoszulComplex, CochainComplex.of_d]
      rfl
  let a : F ⟶ K := CochainComplex.ofHom (fun n => ModuleCat.ofHom
    (orderedCochainAverage (ι := ι) (κ := κ) p p₁ p₂ n)) fun n => by
      apply ModuleCat.hom_ext
      simp only [orderedFibreInvariantKoszulComplex, coordinateKoszulComplex, CochainComplex.of_d]
      exact LinearMap.ext fun x => (orderedCochainAverage_differential p p₁ p₂ n x).symm
  refine ⟨i, a, ?_⟩
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact fun x => orderedCochainAverage_leftInverse p p₁ p₂ n x

/-- Every base function in the sum of the ordered output and input ideals acts
null-homotopically on the affine dual invariant kernel. The contraction survives
both averaging and dualization over the original base ring. -/
theorem orderedDualKernel_scalar_nullhomotopic (c : R) (hc : C c ∈ I ⊔ J) :
    Nonempty (Homotopy (c • 𝟙 L) 0) := by
  obtain ⟨H⟩ := coordinateKoszul_scalar_nullhomotopic (I) (J) c hc
  obtain ⟨i, a, hi⟩ := orderedInvariantComplex_retract (ι := ι) (κ := κ) p p₁ p₂
  have h := (H.compLeft i).compRight a
  have he : (i ≫ (c • 𝟙 F)) ≫ a = c • 𝟙 K := by rw [Linear.comp_smul, Category.comp_id, Linear.smul_comp, hi]
  have hz : (i ≫ (0 : F ⟶ F)) ≫ a = 0 := by simp
  exact ⟨dualModuleCochainScalarHomotopy c (he ▸ hz ▸ h)⟩

/-- Every homology module of the affine dual kernel is a module over the
cycle-addition locus. Indeed, each pulled-back trace equation acts by a map
homotopic to zero. This proves the support inclusion in Theorem F.1, Step 2
over any affine complex base, including families with coincident inputs. -/
theorem map_cycleAdditionIdeal_le_orderedDualKernel_annihilator (n : ℕ) :
    (cycleAdditionIdeal μ ν lam).map (aeval (tripleFamilyCoordinates p p₁ p₂)).toRingHom ≤
      Module.annihilator R ((L).homology n) := by
  intro c hc
  obtain ⟨h⟩ := orderedDualKernel_scalar_nullhomotopic (ι := ι) (κ := κ) p p₁ p₂ c
    (map_cycleAdditionIdeal_le_comap_orderedFibre_sup p p₁ p₂ hc)
  exact mem_annihilator_homology_of_scalar_nullhomotopic L c h n

/-- If the ordered output and input product have empty intersection over
an affine base, the identity on the dual kernel is null-homotopic.
This gives a contraction of the whole complex over that base. -/
theorem orderedDualKernel_contractible_of_sup_eq_top (h : I ⊔ J = ⊤) :
    Nonempty (Homotopy (𝟙 L) 0) := by
  simpa only [one_smul] using orderedDualKernel_scalar_nullhomotopic (ι := ι) (κ := κ) p p₁ p₂ 1
    (show C 1 ∈ I ⊔ J from h ▸ (Submodule.mem_top : C 1 ∈ (⊤ : Ideal A)))

/-- At a complex Hilbert triple whose output support cycle differs from the
sum of the input cycles, the affine dual kernel is exact in every degree.
The contraction applies also when either input has repeated points. -/
theorem orderedDualKernel_exactAt_of_cycle_ne (p : ChartRing lam →ₐ[ℂ] ℂ)
    (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ)
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν))
    (hc : chartSupportCycle p ≠ chartSupportCycle p₁ + chartSupportCycle p₂) (n : ℕ) :
    (orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂).ExactAt n := by
  have ht := not_ne_iff.mp (fun h => hc ((orderedFibre_sup_ne_top_iff_cycle_add p p₁ p₂ hι hκ).mp h))
  obtain ⟨H⟩ := orderedDualKernel_contractible_of_sup_eq_top (ι := ι) (κ := κ) p p₁ p₂ ht
  have h := H.homologyMap_eq n
  rw [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] at h
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (Limits.IsZero.iff_id_eq_zero _).mpr h

end
end UnionCorr.Isospectral
