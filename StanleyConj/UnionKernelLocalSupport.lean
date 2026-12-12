import StanleyConj.UnionKernelHomotopy
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Spectrum.Prime.Module

/-!
# Local support and acyclicity of the affine dual kernel

The cycle equations constrain the support in every degree. Over a Noetherian
base the homology modules are finite, so after localizing at a minimal point
of their combined positive support they have finite length. The local
acyclicity lemma then applies as soon as the ambient depth bound is available.
The closed-point criterion used here is
[Stacks Project, Lemma 10.62.3](https://stacks.math.columbia.edu/tag/00L5).
-/

open CategoryTheory IsLocalRing RingTheory.Sequence MvPolynomial

namespace UnionCorr.Isospectral
noncomputable section

/-- If the maximal ideal of a Noetherian local ring is minimal over an ideal
annihilating a finite module, the module has finite length. The quotient by
that ideal is Artinian and the action on the module factors through it. -/
theorem finiteLength_of_annihilatingIdeal_minimal {R M : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (I : Ideal R) (hI : I ≤ Module.annihilator R M) (hm : maximalIdeal R ∈ I.minimalPrimes) :
    IsFiniteLength R M := by
  have h : Module.IsTorsionBySet R M I := (Module.isTorsionBySet_iff_subset_annihilator R M).mpr hI
  let := h.module
  let : IsScalarTower R (R ⧸ I) M := h.isScalarTower
  let := Module.Finite.of_restrictScalars_finite R (R ⧸ I) M
  let := quotient_artinian_of_mem_minimalPrimes_of_isLocalRing I hm
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance, isArtinian_of_surjective_algebraMap (Ideal.Quotient.mk_surjective (I := I))⟩

/-- A finite module over a Noetherian local ring has finite length if its
support is contained in the closed point. This version includes the zero
module, so it applies simultaneously to all positive homology groups at a
minimal point of their union of supports.
[Stacks Project, Lemma 10.62.3](https://stacks.math.columbia.edu/tag/00L5). -/
theorem finiteLength_of_support_subset_closedPoint {R M : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hs : Module.support R M ⊆ {closedPoint R}) : IsFiniteLength R M := by
  cases subsingleton_or_nontrivial M with
  | inl _ => exact .of_subsingleton
  | inr _ =>
    apply finiteLength_of_annihilatingIdeal_minimal (Module.annihilator R M) le_rfl
    refine ⟨⟨inferInstance, Module.annihilator_le_of_mem_support (closedPoint_mem_support R M)⟩, ?_⟩
    intro q hq _
    have he : (⟨q, hq.1⟩ : PrimeSpectrum R) = closedPoint R :=
      hs (Module.mem_support_iff_of_finite.mpr hq.2)
    exact (congrArg PrimeSpectrum.asIdeal he).ge

/-- A finite module has finite length after localization at a prime with no
strictly smaller prime in its support. The localization may be zero, as happens
for individual degrees at a minimal point of the combined homology support.
[Stacks Project, Lemma 10.62.3](https://stacks.math.columbia.edu/tag/00L5). -/
theorem finiteLength_localizedModule_of_minimal_support {R M : Type*} [CommRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] (p : PrimeSpectrum R)
    (hmin : ∀ q ∈ Module.support R M, q ≤ p → p ≤ q) :
    IsFiniteLength (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl M) := by
  by_cases hp : p ∈ Module.support R M
  · let T := Localization.AtPrime p.asIdeal
    let I := Module.annihilator R M
    have h : p.asIdeal ∈ I.minimalPrimes := by
      refine ⟨⟨p.isPrime, Module.annihilator_le_of_mem_support hp⟩, ?_⟩
      exact fun q hq hle => hmin ⟨q, hq.1⟩ (Module.mem_support_iff_of_finite.mpr hq.2) hle
    apply finiteLength_of_annihilatingIdeal_minimal (I.map (algebraMap R T))
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      apply Module.mem_annihilator.mpr
      apply LocalizedModule.induction_on
      intro m s
      rw [algebraMap_smul, LocalizedModule.smul'_mk, Module.mem_annihilator.mp ha m, LocalizedModule.zero_mk]
    · rwa [IsLocalization.minimalPrimes_map p.asIdeal.primeCompl T I, Set.mem_preimage,
        Localization.AtPrime.under_maximalIdeal]
  · have := Module.notMem_support_iff.mp hp
    exact .of_subsingleton

section Families
variable {μ ν lam : YoungDiagram} {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommRing R] [Algebra ℂ R]
variable (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
local notation "L" => orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂

/-- The prime support of each homology module of the affine dual kernel lies
in the inverse image of the cycle-addition locus. This applies over every
affine complex base and at nonclosed primes as well as at complex points. -/
theorem support_orderedDualKernel_subset_cycle (n : ℕ) :
    Module.support R ((L).homology n) ⊆ PrimeSpectrum.zeroLocus
      ((cycleAdditionIdeal μ ν lam).map (aeval (tripleFamilyCoordinates p p₁ p₂)).toRingHom) := by
  intro q hq
  exact (map_cycleAdditionIdeal_le_orderedDualKernel_annihilator p p₁ p₂ n).trans
    (Module.annihilator_le_of_mem_support hq)

/-- Every homology module of the affine dual kernel is finite over a Noetherian
base. Each embeds in the quotient of its term by incoming boundaries, and the
term is the dual of a finite invariant cochain module. This supplies finiteness
at nonclosed support points without assuming either ordered algebra is free. -/
theorem finite_orderedDualKernel_homology [IsNoetherianRing R] (n : ℕ) :
    Module.Finite R ((L).homology n) := by
  let := finite_orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n
  let : Module.Finite R ((L).X n) :=
    inferInstanceAs (Module.Finite R (Module.Dual R (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n)))
  let : Module.Finite R ((L).opcycles n) := Module.Finite.of_surjective ((L).pOpcycles n).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  exact Module.Finite.of_injective ((L).homologyι n).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)

/-- At a minimal prime of the union of positive homology supports on a
Noetherian chart, every positive homology module has finite length after
localization. The minimality hypothesis allows a degree to vanish at that
prime. This supplies the finite-length input for local acyclicity. -/
theorem finiteLength_orderedDualKernel_at_minimal_positive_support [IsNoetherianRing R]
    (q : PrimeSpectrum R)
    (hq : Minimal (fun x => ∃ i, 0 < i ∧ x ∈ Module.support R ((L).homology i)) q)
    (n : ℕ) (hn : 0 < n) :
    IsFiniteLength (Localization.AtPrime q.asIdeal)
      (LocalizedModule q.asIdeal.primeCompl ((L).homology n)) := by
  let := finite_orderedDualKernel_homology (ι := ι) (κ := κ) p p₁ p₂ n
  exact finiteLength_localizedModule_of_minimal_support q fun x hx hle => hq.2 ⟨n, hn, hx⟩ hle
end Families

section Acyclicity
variable {μ ν lam : YoungDiagram} {ι κ R : Type} [Fintype ι] [Fintype κ]
variable [CommRing R] [Algebra ℂ R] [IsLocalRing R] [IsNoetherianRing R]
variable (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
local notation "L" => orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
variable [Module.Free R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)]
variable [Module.Free R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)]

/-- On a local free chart where positive homology is supported at the closed
point, an ambient regular sequence of length at least twice the total label
count forces exactness in all positive degrees. This is the local argument
at a minimal point of the positive support in Theorem F.1, Step 3.
[Peskine–Szpiro, I, Lemma 1.8](https://numdam.org/articles/10.1007/BF02685877/). -/
theorem orderedDualKernel_exact_of_support_subset_closedPoint
    (hs : ∀ n, 0 < n → Module.support R ((L).homology n) ⊆ {closedPoint R})
    (rs : List R) (hm : ∀ r ∈ rs, r ∈ maximalIdeal R) (hr : IsWeaklyRegular R rs)
    (hn : 2 * (Fintype.card ι + Fintype.card κ) ≤ rs.length) :
    ∀ n, 0 < n → (L).ExactAt n := by
  apply (orderedDualKernel_local_acyclicity p p₁ p₂ rs hm hr hn ?_).1
  intro n hpos
  let := finite_orderedDualKernel_homology (ι := ι) (κ := κ) p p₁ p₂ n
  exact finiteLength_of_support_subset_closedPoint (hs n hpos)

/-- At a local free chart whose closed point is minimal over the cycle-addition
ideal, the depth bound alone gives positive-degree exactness. Minimality and
the all-degree annihilator calculation leave only the closed point in the
support of each homology module. -/
theorem orderedDualKernel_exact_of_minimal_cycle
    (hmin : maximalIdeal R ∈ ((cycleAdditionIdeal μ ν lam).map
      (aeval (tripleFamilyCoordinates p p₁ p₂)).toRingHom).minimalPrimes)
    (rs : List R) (hm : ∀ r ∈ rs, r ∈ maximalIdeal R) (hr : IsWeaklyRegular R rs)
    (hn : 2 * (Fintype.card ι + Fintype.card κ) ≤ rs.length) :
    ∀ n, 0 < n → (L).ExactAt n := by
  apply (orderedDualKernel_local_acyclicity p p₁ p₂ rs hm hr hn ?_).1
  intro n _
  let := finite_orderedDualKernel_homology (ι := ι) (κ := κ) p p₁ p₂ n
  exact finiteLength_of_annihilatingIdeal_minimal _
    (map_cycleAdditionIdeal_le_orderedDualKernel_annihilator p p₁ p₂ n) hmin

end Acyclicity
end
end UnionCorr.Isospectral
