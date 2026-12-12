import StanleyConj.UnionKernelLocalization
import StanleyConj.WGARegularLocal
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization

/-!
# Prime heights and exactness of the restriction kernel

At a regular local ring a minimal generating set of the maximal ideal is a
regular sequence. Applied to the affine dual kernel, this turns a lower bound
on the heights of cycle-addition primes into the depth bound for acyclicity.
-/

open IsLocalRing RingTheory.Sequence MvPolynomial
namespace UnionCorr.Isospectral
noncomputable section

/-- A regular local ring admits a weakly regular sequence in its maximal
ideal of length equal to its Krull dimension. The sequence consists of a
minimal set of generators of the maximal ideal, as in
[Stacks Project, Lemma 10.106.3](https://stacks.math.columbia.edu/tag/00NQ). -/
theorem exists_regularParameters (R : Type) [CommRing R] [IsRegularLocalRing R] :
    ∃ rs : List R, (∀ r ∈ rs, r ∈ maximalIdeal R) ∧ IsWeaklyRegular R rs ∧
      (rs.length : WithBot ℕ∞) = ringKrullDim R := by
  classical
  obtain ⟨s, hc, hs⟩ := (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  let d := s.card
  let e : Fin d ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let x : Fin d → R := fun i => (e i).val
  have hx : Set.range x = (s : Set R) := by
    ext r
    exact ⟨fun ⟨i,h⟩ => h ▸ (e i).property, fun h => ⟨e.symm ⟨r,h⟩, by simp [x]⟩⟩
  have hspan : Ideal.span (Set.range x) = maximalIdeal R := hx ▸ hs
  have hdim : (d : WithBot ℕ∞) = ringKrullDim R := by
    simpa only [d, hc] using IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  refine ⟨List.ofFn x, ?_, ⟨?_⟩, by simpa only [List.length_ofFn] using hdim⟩
  · intro r hr
    rw [← hspan]
    exact Ideal.subset_span (List.mem_ofFn.mp hr)
  · intro i hi
    have hid : i < d := by simpa only [List.length_ofFn] using hi
    let j : Fin d := ⟨i,hid⟩
    have hprefix : {r | r ∈ (List.ofFn x).take i} = x '' {k | k < j} := by
      ext r
      simp only [Set.mem_ofPred_eq, List.mem_take_iff_getElem, List.length_ofFn,
        List.getElem_ofFn, Set.mem_image, lt_min_iff]
      constructor
      · rintro ⟨k,h,rfl⟩
        exact ⟨⟨k,h.2⟩,h.1,rfl⟩
      · rintro ⟨k,h,rfl⟩
        exact ⟨k,⟨h,k.isLt⟩,rfl⟩
    rw [Ideal.smul_eq_mul, Ideal.mul_top, isSMulRegular_quotient_iff_mem_of_smul_mem,
      Ideal.ofList, hprefix, List.getElem_ofFn]
    exact (WGA.Stacks00NQProof.stacks00NQ_proved R d x hspan hdim.symm).1 j

/-- On a Noetherian chart with free ordered algebras, the affine dual kernel
is exact in every positive degree if the local ring is regular and the prime
has height at least twice the total label count everywhere on cycle addition.
The regular parameters at each such prime supply the local depth bound. -/
theorem orderedDualKernel_exact_of_cycle_height {μ ν lam : YoungDiagram} {ι κ R : Type}
    [Fintype ι] [Fintype κ] [CommRing R] [Algebra ℂ R] [IsNoetherianRing R]
    (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
    [Module.Free R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)]
    [Module.Free R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)]
    (h : ∀ q ∈ PrimeSpectrum.zeroLocus (R := R)
        ((cycleAdditionIdeal μ ν lam).map (aeval (tripleFamilyCoordinates p p₁ p₂)).toRingHom),
      IsRegularLocalRing (Localization.AtPrime q.asIdeal) ∧
        (2 * (Fintype.card ι + Fintype.card κ) : ℕ) ≤ q.asIdeal.height)
    (n : ℕ) (hn : 0 < n) :
    (orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂).ExactAt n := by
  apply orderedDualKernel_exact_of_cycle_depth p p₁ p₂ _ n hn
  intro q hq
  obtain ⟨hreg, hht⟩ := h q hq
  obtain ⟨rs, hm, hr, hd⟩ := exists_regularParameters (Localization.AtPrime q.asIdeal)
  refine ⟨rs, hm, hr, ?_⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal] at hd
  have hle := (WithBot.coe_le_coe.mpr hht).trans hd.ge
  exact_mod_cast hle

/-- At an associated prime of zeroth homology on a free chart, a regular
ambient local ring has height at most twice the label count once the affine
kernel is exact in positive degrees. Above that height, local acyclicity
gives a regular element of the maximal ideal on zeroth homology, whereas
every element of an associated prime is a zero divisor. -/
theorem height_le_of_associatedPrime_orderedDualH0 {μ ν lam : YoungDiagram} {ι κ R : Type}
    [Fintype ι] [Fintype κ] [CommRing R] [Algebra ℂ R] [IsNoetherianRing R]
    (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
    [Module.Free R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)]
    [Module.Free R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)]
    (q : PrimeSpectrum R) [IsRegularLocalRing (Localization.AtPrime q.asIdeal)]
    (ha : q.asIdeal ∈ associatedPrimes R ((orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂).homology 0))
    (he : ∀ i, 0 < i → (orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂).ExactAt i) :
    q.asIdeal.height ≤ (2 * (Fintype.card ι + Fintype.card κ) : ℕ) := by
  let T := Localization.AtPrime q.asIdeal
  let g := IsScalarTower.toAlgHom ℂ R T
  let K := orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂
  let L := orderedFibreDualKoszulComplex (ι := ι) (κ := κ) (g.comp p) (g.comp p₁) (g.comp p₂)
  have hM := isBaseChange_polynomialQuotientSpecialize (map_orderedSpectrumFibreIdeal (ι := ι ⊕ κ) p g)
  have hN := isBaseChange_polynomialQuotientSpecialize (map_orderedSpectrumFibreProductIdeal (ι := ι) (κ := κ) p₁ p₂ g)
  let := hM.free
  let := hN.free
  let e (i : ℕ) := orderedDualKernelHomologyLocalization (ι := ι) (κ := κ) p p₁ p₂ q.asIdeal.primeCompl i
  have hf (i : ℕ) (hi : 0 < i) : IsFiniteLength T (L.homology i) := by
    have : Subsingleton (K.homology i) := ModuleCat.isZero_iff_subsingleton.mp
      ((K.exactAt_iff_isZero_homology i).mp (he i hi))
    have : Subsingleton (L.homology i) := (e i).toEquiv.subsingleton_congr.mp inferInstance
    exact .of_subsingleton
  have hmax : maximalIdeal T ∈ associatedPrimes T (L.homology 0) :=
    (Module.associatedPrimes.mem_associatedPrimes_atPrime_of_mem_associatedPrimes ha).map_of_injective
      (e 0).toLinearMap (e 0).injective
  have hnz : Nontrivial (L.homology 0) := by
    rcases subsingleton_or_nontrivial (L.homology 0) with h | h
    · exact False.elim (not_isAssociatedPrime_of_subsingleton hmax)
    · exact h
  obtain ⟨rs,hm,hr,hd⟩ := exists_regularParameters T
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal] at hd
  by_contra! hlt
  have hlen : 2 * (Fintype.card ι + Fintype.card κ) < rs.length := by
    have h := (WithBot.coe_lt_coe.mpr hlt).trans_eq hd.symm
    exact_mod_cast h
  obtain ⟨s, hs, hmem, hreg⟩ :=
    (orderedDualKernel_local_acyclicity (g.comp p) (g.comp p₁) (g.comp p₂) rs hm hr hlen.le hf).2 hnz
  cases s with
  | nil => simp only [List.length_nil] at hs; omega
  | cons r tail =>
    have hbad : r ∈ ⋃ I ∈ associatedPrimes T (L.homology 0), (I : Set T) :=
      Set.mem_iUnion₂.mpr ⟨_,hmax,hmem r (List.mem_cons_self ..)⟩
    rw [biUnion_associatedPrimes_eq_compl_regular] at hbad
    exact hbad ((isWeaklyRegular_cons_iff (L.homology 0) r tail).mp hreg.toIsWeaklyRegular).1

end
end UnionCorr.Isospectral
