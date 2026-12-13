import StanleyConj.UnionTripleChartRegularity
import StanleyConj.WGAFlatStacks
import StanleyConj.WGAFlatReg41
import StacksFrontier.RingTheory.Smooth.RegularLocalRing.LocalDimensionCriterion
import StacksFrontier.RingTheory.Smooth.RegularRing

/-!
# Regularity on the whole triple Hilbert chart

The closed-point tangent computation gives smooth principal neighborhoods by
Stacks Project, Lemma 10.140.2 (00TS). Smoothness over the field then
gives regularity at all primes, including those used by the restriction
kernel. We use the Axiom Math proofs of [00TT](https://stacks.math.columbia.edu/tag/00TT)
and [07NF](https://stacks.math.columbia.edu/tag/07NF).
-/

open scoped TensorProduct
open IsLocalRing
namespace UnionCorr.Isospectral
noncomputable section
set_option maxSynthPendingDepth 6

/-- On an étale algebra over a Noetherian regular ring, the local ring at
each prime is regular. Étale maps are smooth, so regularity ascends by
Stacks Project, Lemma 10.163.10 (07NF). -/
theorem regularLocalRing_etale_atPrime (R S : Type) [CommRing R] [CommRing S]
    [IsRegularRing R] [Algebra R S] [Algebra.Etale R S] (q : Ideal S) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) := by
  have := Algebra.isRegularRing_of_smooth R S
  infer_instance

/-- A finite type algebra over a field has a regular local ring at every
smooth prime. This is the final assertion of Stacks Project, Lemma
10.140.3 (00TT), which also applies over imperfect fields. -/
theorem regularLocalRing_of_smoothAt (k B : Type) [Field k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] (p : Ideal B) [p.IsPrime] [Algebra.IsSmoothAt k p] :
    IsRegularLocalRing (Localization.AtPrime p) := by
  exact (Algebra.isSmoothAt_tfae_localKrullDim_and_isRegularLocalRing
    (k := k) (⟨p, inferInstance⟩ : PrimeSpectrum B) (Localization.AtPrime p)).2 inferInstance

/-- The triple Hilbert chart is smooth over the complex numbers. Through
a maximal ideal containing the given prime, choose a smooth principal
neighborhood using the closed-point tangent computation and Stacks Project,
Lemma 10.140.2, implication (1) to (4), Tag 00TS. -/
theorem smooth_tripleChart (μ ν lam : YoungDiagram) :
    Algebra.Smooth ℂ (TripleChartRing μ ν lam) := by
  let A := TripleChartRing μ ν lam
  let := tripleChartRing_finiteType μ ν lam
  let : Algebra.FinitePresentation ℂ A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr fun p => ?_), inferInstance⟩
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  have reg := regular_tripleChart_atMaximal (μ := μ) (ν := ν) (lam := lam) m
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  let : IsNoetherianRing (Localization.AtPrime m) := IsLocalization.isNoetherianRing m.primeCompl _ ‹IsNoetherianRing A›
  obtain ⟨x, hx⟩ := WGA.exists_span_finrank (Localization.AtPrime m)
  obtain ⟨f, hf, hs⟩ := WGA.stacks_00ts_lem_part_1_imp_4_smooth_principal_open_of_regular_local_holds
    ℂ A m _ x hx ((IsRegularLocalRing.iff_finrank_cotangentSpace (Localization.AtPrime m)).mp reg).symm
  exact (Algebra.basicOpen_subset_smoothLocus_iff_smooth.mpr hs) (fun h => hf (hpm h))

/-- All prime localizations of the triple Hilbert chart are regular,
including the generic points of the collision strata. This supplies the
ambient depth input to the ordered restriction kernel in every length. -/
theorem regular_tripleChart (μ ν lam : YoungDiagram) : IsRegularRing (TripleChartRing μ ν lam) := by
  have := smooth_tripleChart μ ν lam
  exact Algebra.isRegularRing_of_smooth ℂ (TripleChartRing μ ν lam)

/-- Every localization of a triple Hilbert chart is a regular ring. In
particular this supplies regularity on any principal open chosen to
trivialize the two ordered algebras. -/
theorem regular_tripleChart_localization {μ ν lam : YoungDiagram} {S : Type} [CommRing S]
    [Algebra (TripleChartRing μ ν lam) S] (U : Submonoid (TripleChartRing μ ν lam))
    [IsLocalization U S] : IsRegularRing S := by
  let A := TripleChartRing μ ν lam
  let := regular_tripleChart μ ν lam
  let : IsNoetherianRing S := IsLocalization.isNoetherianRing U S inferInstance
  refine isRegularRing_iff.mpr fun q _ => ?_
  let p := q.under A
  let : IsLocalization.AtPrime (Localization.AtPrime q) p :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization U _ q
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (Localization.AtPrime q)).toRingEquiv

end
end UnionCorr.Isospectral
