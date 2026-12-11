import StanleyConj.UnionTripleChartRegularity
import StanleyConj.WGAFlatStacks
import StanleyConj.WGAFlatReg41
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.LocalRing

/-!
# Regularity on the whole triple Hilbert chart

The closed-point tangent computation gives smooth principal neighborhoods by
Stacks, Tag 00TS. A smooth algebra admits étale coordinates near each prime.
Unramifiedness carries generators of the maximal ideal up from affine space,
and flatness supplies the reverse height bound. This proves regularity at
the nonclosed primes used by the restriction-kernel resolution.
-/

open scoped TensorProduct
open IsLocalRing
namespace UnionCorr.Isospectral
noncomputable section
set_option maxSynthPendingDepth 6

/-- On an étale algebra over a Noetherian regular ring, the local ring at
each prime is regular. The maximal ideal extends from the local base by
unramifiedness (Stacks Project, Lemma 41.11.2). Going down for flat maps
bounds the dimension of the base local ring by that of the target. -/
theorem regularLocalRing_etale_atPrime (R S : Type) [CommRing R] [CommRing S]
    [IsRegularRing R] [Algebra R S] [Algebra.Etale R S] (q : Ideal S) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) := by
  let p := q.under R
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  have hmax : (maximalIdeal (Localization.AtPrime p)).map
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) =
      maximalIdeal (Localization.AtPrime q) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    exact ((Algebra.isUnramifiedAt_iff_map_eq R p q).mp inferInstance).2
  have hht : p.height ≤ q.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p q]
    exact le_self_add
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  calc
    _ ≤ ((maximalIdeal (Localization.AtPrime p)).spanFinrank : WithBot ℕ∞) := by
      rw [← hmax]
      exact_mod_cast Ideal.spanFinrank_map_le_of_fg _ (maximalIdeal (Localization.AtPrime p)).fg_of_isNoetherianRing
    _ = ringKrullDim (Localization.AtPrime p) := IsRegularLocalRing.spanFinrank_maximalIdeal
    _ ≤ _ := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height p, IsLocalization.AtPrime.ringKrullDim_eq_height q]
      exact WithBot.coe_le_coe.mpr hht

/-- A finite type algebra over a field has a regular local ring at every
smooth prime. Standard étale coordinates reduce the assertion to a
localization of affine space. Compare Stacks Project, Lemma 10.140.3. -/
theorem regularLocalRing_of_smoothAt (k B : Type) [Field k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] (p : Ideal B) [p.IsPrime] [Algebra.IsSmoothAt k p] :
    IsRegularLocalRing (Localization.AtPrime p) := by
  let : Algebra.FinitePresentation k B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f, hf, n, a, tower, et⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p)
  let S := Localization.Away f
  let q := p.map (algebraMap B S)
  have hd := (Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hf
  have : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers f) S p inferInstance hd
  have : IsLocalization.AtPrime (Localization.AtPrime q) p := by
    have he := IsLocalization.under_map_of_isPrime_disjoint (.powers f) S (I := p) inferInstance hd
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (.powers f) (Localization.AtPrime q) q using 1
    exact he.symm
  let := regularLocalRing_etale_atPrime (MvPolynomial (Fin n) k) S q
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime q) (Localization.AtPrime p)).toRingEquiv

/-- The triple Hilbert chart is smooth over the complex numbers. Through
a maximal ideal containing the given prime, choose a smooth principal
neighborhood using the closed-point tangent computation and Stacks Project,
Lemma 10.140.2, implication (1) to (4), Tag 00TS. -/
theorem smooth_tripleChart (μ ν lam : YoungDiagram) :
    Algebra.Smooth ℂ (TripleChartRing μ ν lam) := by
  let A := TripleChartRing μ ν lam
  let : Algebra.FiniteType ℂ (PairChartRing μ ν) :=
    Algebra.FiniteType.trans (S := ChartRing μ) inferInstance inferInstance
  let : Algebra.FiniteType ℂ A := Algebra.FiniteType.trans (S := PairChartRing μ ν) inferInstance inferInstance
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
  let A := TripleChartRing μ ν lam
  let := smooth_tripleChart μ ν lam
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  exact isRegularRing_iff.mpr fun p _ => regularLocalRing_of_smoothAt ℂ A p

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
