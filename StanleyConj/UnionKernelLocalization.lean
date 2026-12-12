import StanleyConj.UnionKernelLocalSupport
import Mathlib.Algebra.Category.ModuleCat.Localization
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localization of the affine restriction kernel

On a chart where the two ordered coefficient algebras are free, specialization
of the dual invariant cochains identifies the entire localized complex with
the kernel built from the localized families. Exactness of localization then
identifies their homology in every degree.
[Stacks Project, Proposition 10.9.12](https://stacks.math.columbia.edu/tag/00CS).
-/

open CategoryTheory IsLocalRing RingTheory.Sequence MvPolynomial
open scoped TensorProduct

namespace UnionCorr.Isospectral
noncomputable section

section Localization
/-- The canonical comparison of two scalar extensions sends the image of each
original vector in the first module to its image in the second. -/
private theorem baseChangeComparison_apply {T A M N P : Type*} [CommRing T] [CommRing A] [Algebra T A]
    [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N] [Module A N] [IsScalarTower T A N]
    [AddCommGroup P] [Module T P] [Module A P] [IsScalarTower T A P]
    {f : M →ₗ[T] N} {k : M →ₗ[T] P} (h : IsBaseChange A f) (h' : IsBaseChange A k) (x : M) :
    (h.equiv.symm.trans h'.equiv) (f x) = k x := by
  change h'.equiv (h.equiv.symm (f x)) = k x
  rw [h.equiv_symm_apply, h'.equiv_tmul, one_smul]

variable {μ ν lam : YoungDiagram} {ι κ R : Type*} [Fintype ι] [Fintype κ]
variable [CommRing R] [Algebra ℂ R]
variable (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
variable [Module.Free R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)]
variable [Module.Free R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)]
variable (U : Submonoid R)
local notation "Rₗ" => Localization U
local notation "g" => IsScalarTower.toAlgHom ℂ R Rₗ
local notation "L" => orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
local notation "Lₛ" => orderedFibreDualKoszulComplex (ι := ι) (κ := κ) (AlgHom.comp g p) (AlgHom.comp g p₁) (AlgHom.comp g p₂)
local notation "F" => ModuleCat.localizedModuleFunctor U

/-- In each degree the localized dual invariant term is the dual invariant
term of the localized families. Both modules realize scalar extension of the
original term, with the comparison determined by specialization on generators. -/
private def localizedDualTermEquiv (n : ℕ) :
    ((L).X n).localizedModule U ≃ₗ[Rₗ] (Lₛ).X n :=
  (IsLocalizedModule.isBaseChange U Rₗ (((L).X n).localizedModuleMkLinearMap U)).equiv.symm.trans
    (isBaseChange_orderedDualCochainSpecialize (ι := ι) (κ := κ) (S := Rₗ) p p₁ p₂ n).equiv

/-- On a cochain with denominator one, the term comparison is the dual
specialization map. This identifies the two boundary maps on generators. -/
private theorem localizedDualTermEquiv_mk (n : ℕ) (x : (L).X n) :
    localizedDualTermEquiv p p₁ p₂ U n (((L).X n).localizedModuleMkLinearMap U x) =
      orderedDualCochainSpecialize (ι := ι) (κ := κ) (S := Rₗ) p p₁ p₂ n x := by
  exact baseChangeComparison_apply (IsLocalizedModule.isBaseChange U Rₗ (((L).X n).localizedModuleMkLinearMap U))
    (isBaseChange_orderedDualCochainSpecialize (ι := ι) (κ := κ) (S := Rₗ) p p₁ p₂ n) x

/-- Localization of the affine dual kernel agrees as a chain complex with the
kernel of the localized triple. The isomorphism uses the free ordered algebras
on the source chart and commutes with every Koszul boundary. -/
def orderedDualKernelLocalizationIso :
    ((F).mapHomologicalComplex (ComplexShape.down ℕ)).obj L ≅ Lₛ := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n => (localizedDualTermEquiv p p₁ p₂ U n).toModuleIso) ?_
  intro i j hij
  obtain rfl : j + 1 = i := hij
  apply ModuleCat.hom_ext
  apply (IsLocalizedModule.isBaseChange U Rₗ (((L).X (j+1)).localizedModuleMkLinearMap U)).algHom_ext
  intro x
  change ((Lₛ).d (j+1) j).hom (localizedDualTermEquiv p p₁ p₂ U (j+1) _) =
    localizedDualTermEquiv p p₁ p₂ U j (((F).map ((L).d (j+1) j)).hom _)
  rw [localizedDualTermEquiv_mk]
  have hmap : ((F).map ((L).d (j+1) j)).hom (((L).X (j+1)).localizedModuleMkLinearMap U x) =
      ((L).X j).localizedModuleMkLinearMap U (((L).d (j+1) j).hom x) := by
    exact IsLocalizedModule.map_apply U (((L).X (j+1)).localizedModuleMkLinearMap U)
      (((L).X j).localizedModuleMkLinearMap U) ((L).d (j+1) j).hom x
  rw [hmap, localizedDualTermEquiv_mk]
  simp only [orderedFibreDualKoszulComplex, dualModuleCochainComplex, ChainComplex.of_d,
    orderedFibreInvariantKoszulComplex, CochainComplex.of_d, ModuleCat.hom_ofHom]
  exact (orderedDualCochainSpecialize_boundary (ι := ι) (κ := κ) (S := Rₗ) p p₁ p₂ j x).symm

/-- In every degree the module localization of chart homology is the homology
of the affine kernel of the localized triple. This identifies the modules in
the minimal-support finite-length argument with those in local acyclicity.
[Stacks Project, Proposition 10.9.12](https://stacks.math.columbia.edu/tag/00CS). -/
def orderedDualKernelHomologyLocalization (n : ℕ) :
    LocalizedModule U ((L).homology n) ≃ₗ[Rₗ] (Lₛ).homology n := by
  let e := orderedDualKernelLocalizationIso (ι := ι) (κ := κ) p p₁ p₂ U
  let h : (F).obj ((L).homology n) ≅ (((F).mapHomologicalComplex _).obj L).homology n :=
    (((L).sc n).mapHomologyIso F).symm
  exact (Shrink.linearEquiv Rₗ (LocalizedModule U ((L).homology n))).symm.trans
    (h ≪≫ (HomologicalComplex.homologyFunctor _ _ n).mapIso e).toLinearEquiv

end Localization

section Acyclicity
variable {μ ν lam : YoungDiagram} {ι κ R : Type} [Fintype ι] [Fintype κ]
variable [CommRing R] [Algebra ℂ R] [IsNoetherianRing R]
variable (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
variable [Module.Free R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)]
variable [Module.Free R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)]
local notation "L" => orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂

/-- A prime minimal in the combined positive support cannot have ambient depth
at least twice the total label count. Indeed the localized positive homology
has finite length, while acyclicity at that depth would make all of it zero.
This is the minimal-support contradiction in Theorem F.1, Step 3.
[Peskine–Szpiro, I, Lemma 1.8](https://stacks.math.columbia.edu/tag/00N0). -/
theorem orderedDualKernel_not_minimal_positive_support_of_depth (q : PrimeSpectrum R)
    (rs : List (Localization.AtPrime q.asIdeal))
    (hm : ∀ r ∈ rs, r ∈ maximalIdeal (Localization.AtPrime q.asIdeal))
    (hr : IsWeaklyRegular (Localization.AtPrime q.asIdeal) rs)
    (hn : 2 * (Fintype.card ι + Fintype.card κ) ≤ rs.length) :
    ¬ Minimal (fun x => ∃ n, 0 < n ∧ x ∈ Module.support R ((L).homology n)) q := by
  intro hq
  let T := Localization.AtPrime q.asIdeal
  let g := IsScalarTower.toAlgHom ℂ R T
  let L' := orderedFibreDualKoszulComplex (ι := ι) (κ := κ) (g.comp p) (g.comp p₁) (g.comp p₂)
  let hM := isBaseChange_polynomialQuotientSpecialize (map_orderedSpectrumFibreIdeal (ι := ι ⊕ κ) p g)
  let hN := isBaseChange_polynomialQuotientSpecialize (map_orderedSpectrumFibreProductIdeal (ι := ι) (κ := κ) p₁ p₂ g)
  let := hM.free
  let := hN.free
  let e (n : ℕ) := orderedDualKernelHomologyLocalization (ι := ι) (κ := κ) p p₁ p₂ q.asIdeal.primeCompl n
  have exactAt : ∀ n, 0 < n → L'.ExactAt n := by
    apply (orderedDualKernel_local_acyclicity (g.comp p) (g.comp p₁) (g.comp p₂) rs hm hr hn ?_).1
    intro n hn'
    exact (finiteLength_orderedDualKernel_at_minimal_positive_support p p₁ p₂ q hq n hn').of_surjective
      (f := (e n).toLinearMap) (e n).surjective
  obtain ⟨n, hn', hmem⟩ := hq.1
  have hz := (L'.exactAt_iff_isZero_homology n).mp (exactAt n hn')
  exact (Module.notMem_support_iff.mpr ((e n).toEquiv.subsingleton_congr.mpr
    (ModuleCat.isZero_iff_subsingleton.mp hz))) hmem

/-- On a Noetherian free chart, an ambient regular sequence of length at least
`2N` at every prime of the cycle-addition locus gives exactness of the affine
dual kernel in every positive degree. Here `N` is the total number of labels.
If positive homology survived, a prime of least height in its combined support
would contradict local acyclicity. The geometric codimension estimate is the
remaining input to this criterion on the Hilbert charts. -/
theorem orderedDualKernel_exact_of_cycle_depth
    (depth : ∀ q ∈ PrimeSpectrum.zeroLocus (R := R)
        ((cycleAdditionIdeal μ ν lam).map (aeval (tripleFamilyCoordinates p p₁ p₂)).toRingHom),
      ∃ rs : List (Localization.AtPrime q.asIdeal),
        (∀ r ∈ rs, r ∈ maximalIdeal (Localization.AtPrime q.asIdeal)) ∧
        IsWeaklyRegular (Localization.AtPrime q.asIdeal) rs ∧
        2 * (Fintype.card ι + Fintype.card κ) ≤ rs.length) (n : ℕ) (hn : 0 < n) :
    (L).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]
  by_contra! h
  let P (q : PrimeSpectrum R) := ∃ i, 0 < i ∧ q ∈ Module.support R ((L).homology i)
  obtain ⟨x, hx⟩ := (Module.nonempty_support_iff (R := R)).mpr h
  have hnemp : ∃ q, P q := ⟨x, n, hn, hx⟩
  obtain ⟨q, hq⟩ := exists_minimalFor_of_wellFoundedLT P (fun q => q.asIdeal.height) hnemp
  have hmin : Minimal P q := hq.minimal_of_strictMonoOn
    (fun a _ b _ hab => Ideal.height_strict_mono_of_isPrime_of_isPrime (show a.asIdeal < b.asIdeal from hab))
  obtain ⟨j, _, hj⟩ := hmin.1
  obtain ⟨rs, hm, hr, hlen⟩ := depth q (support_orderedDualKernel_subset_cycle p p₁ p₂ j hj)
  exact orderedDualKernel_not_minimal_positive_support_of_depth p p₁ p₂ q rs hm hr hlen hmin

end Acyclicity
end
end UnionCorr.Isospectral
