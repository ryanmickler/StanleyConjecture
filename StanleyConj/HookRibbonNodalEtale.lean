import StanleyConj.HookRibbonNodalCotangent
import StanleyConj.HookRibbonNodalLocalization
import Mathlib.RingTheory.Etale.Locus

/-!
# Étaleness of a split parametrization on a principal open

In §2 of Codex, `bdd_hook_germ.md` at `52e4bc7`, the differential at the
monomial point is computed using numerators. We use the unit denominator
to identify their differentials with those of the fractions in the
cotangent fibre, and pass to the étale locus of the chart map.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open MvPolynomial UnionCorr UnionCorr.WGA UnionCorr.StairTC
open IsLocalRing KaehlerDifferential TensorProduct

variable {σ τ : Type} {J : Ideal (Pol σ)} (E : LinearChart J τ)

/-- Localization of polynomial coordinates, or any formally étale
extension, has the coordinate differentials as an absolute basis. -/
def differentialBasis (τ : Type) (B : Type) [CommRing B] [Algebra ℂ B]
    [Algebra (Pol τ) B] [IsScalarTower ℂ (Pol τ) B] [Algebra.FormallyEtale (Pol τ) B] :
    Module.Basis τ B Ω[B⁄ℂ] :=
  ((mvPolynomialBasis ℂ τ).baseChange B).map
    (tensorKaehlerEquivOfFormallyEtale ℂ (Pol τ) B)

/-- The basis vector is the differential of the corresponding coordinate. -/
theorem differentialBasis_apply (τ : Type) (B : Type) [CommRing B] [Algebra ℂ B]
    [Algebra (Pol τ) B] [IsScalarTower ℂ (Pol τ) B] [Algebra.FormallyEtale (Pol τ) B]
    (j : τ) :
    differentialBasis τ B j = D ℂ B (algebraMap (Pol τ) B (X j)) := by
  rw [differentialBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    mvPolynomialBasis_apply, tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul,
    one_smul, map_D]

namespace LinearChart

/-- In a local parameter algebra the numerator and its fraction agree
modulo the square of the maximal ideal if the denominator is one at
the point and the numerator has zero constant term. -/
theorem fraction_error {B : Type} [CommRing B] [Algebra ℂ B] [IsLocalRing B]
    (l : Pol τ →ₐ[ℂ] B) (hl : ∀ f ∈ WGA.ptIdeal (0 : τ → ℂ), l f ∈ maximalIdeal B)
    {d : Pol τ} (hu : IsUnit (l d)) (hd : constantCoeff d = 1)
    {i : σ} {g : Pol τ} (hg : g - E.L (X i) ∈ degGe 2)
    {y : B} (hy : l d * y = l g) : y - l (E.L (X i)) ∈ maximalIdeal B ^ 2 := by
  have he := mul_mem_degGe (mem_degGe_one (show constantCoeff (d-1) = 0 by simp [hd]))
    (mem_degGe_of_isHomogeneous (E.linear i))
  have h : g - d * E.L (X i) ∈ degGe 2 := by
    rw [show g - d * E.L (X i) = g - E.L (X i) - (d-1) * E.L (X i) by ring]
    exact Ideal.sub_mem _ hg he
  have hm : (WGA.ptIdeal (0 : τ → ℂ)).map l ≤ maximalIdeal B :=
    Ideal.map_le_iff_le_comap.mpr fun _ hf => hl _ hf
  have hh := Ideal.mem_map_of_mem l (Cor44Init.degGe_le_ptIdeal_pow 2 h)
  rw [Ideal.map_pow] at hh
  rw [← Ideal.unit_mul_mem_iff_mem _ hu, mul_sub, hy, ← map_mul, ← map_sub]
  exact Ideal.pow_right_mono hm _ hh

variable [Fintype σ] [DecidableEq σ] [Fintype τ]
variable {A S : Type} [CommRing A] [CommRing S] [Algebra ℂ A] [Algebra ℂ S]
    [Algebra (Pol τ) S] [IsScalarTower ℂ (Pol τ) S] [Algebra.FormallyEtale (Pol τ) S]
    [Algebra A S] [IsScalarTower ℂ A S] [Algebra.FiniteType ℂ A] [IsNoetherianRing S]

/-- A chart parametrization by fractions with the given split differential
is étale at any prime over the origin on its parameter open. -/
theorem isEtaleAt (q : Pol σ →ₐ[ℂ] A) (hq : Function.Surjective q)
    (hJ : ∀ g ∈ J, q g = 0) (N : σ → Pol τ) (d : Pol τ)
    (hd : constantCoeff d = 1) (hu : IsUnit (algebraMap (Pol τ) S d))
    (hN : ∀ i, N i - E.L (X i) ∈ degGe 2)
    (hF : ∀ i, algebraMap (Pol τ) S d * algebraMap A S (q (X i)) =
      algebraMap (Pol τ) S (N i))
    (P : Ideal S) [P.IsPrime] (hp : P.under (Pol τ) = WGA.ptIdeal 0) :
    Algebra.IsEtaleAt A P := by
  let B := Localization.AtPrime P
  let l := IsScalarTower.toAlgHom ℂ (Pol τ) B
  have hPB : Algebra.FormallyEtale S B :=
    Algebra.FormallyEtale.of_isLocalization P.primeCompl
  have hLB : Algebra.FormallyEtale (Pol τ) B := Algebra.FormallyEtale.comp _ S _
  have hB : Algebra.FormallySmooth ℂ B := Algebra.FormallySmooth.comp _ (Pol τ) _
  have hl : ∀ f ∈ WGA.ptIdeal (0 : τ → ℂ), l f ∈ maximalIdeal B := by
    intro f hf
    rw [← hp] at hf
    change algebraMap (Pol τ) B f ∈ maximalIdeal B
    rw [IsScalarTower.algebraMap_apply (Pol τ) S B]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff B P _).mpr hf
  have hlu : IsUnit (l d) := by
    change IsUnit (algebraMap (Pol τ) B d)
    rw [IsScalarTower.algebraMap_apply (Pol τ) S B]
    exact hu.map _
  apply E.formallyEtale q hq hJ l hl (differentialBasis τ B) (differentialBasis_apply τ B)
  intro i
  apply E.fraction_error l hl hlu hd (hN i)
  change algebraMap (Pol τ) B d * algebraMap A B (q (X i)) =
    algebraMap (Pol τ) B (N i)
  rw [IsScalarTower.algebraMap_apply (Pol τ) S B, IsScalarTower.algebraMap_apply A S B,
    ← map_mul, hF, IsScalarTower.algebraMap_apply (Pol τ) S B]

end LinearChart

/-- Evaluation at the parameter origin on the principal open. -/
def originEval (d : Pol τ) (hd : constantCoeff d = 1) : Localization.Away d →+* ℂ :=
  IsLocalization.Away.lift d (g := eval 0) (by
    rw [eval_zero, hd]
    exact isUnit_one)

/-- The kernel of evaluation on the open is prime since the residue
field is the field of complex numbers. -/
instance originEval_prime (d : Pol τ) (hd : constantCoeff d = 1) :
    (RingHom.ker (originEval d hd)).IsPrime := RingHom.ker_isPrime _

/-- The prime of the parameter origin lies over the polynomial origin. -/
theorem originEval_under (d : Pol τ) (hd : constantCoeff d = 1) :
    (RingHom.ker (originEval d hd)).under (Pol τ) = WGA.ptIdeal 0 := by
  ext f
  change originEval d hd (algebraMap _ _ f) = 0 ↔ eval 0 f = 0
  rw [originEval, IsLocalization.Away.lift_eq]

/-- The map on chart coordinate rings when the fractions satisfy the
chart equations scheme-theoretically. -/
def chartPull (J : Ideal (Pol σ)) (N : σ → Pol τ) (d : Pol τ)
    (hJ : ∀ g ∈ J, fractions N d g = 0) :
    (Pol σ ⧸ J) →ₐ[ℂ] Localization.Away d :=
  Ideal.Quotient.liftₐ J (fractions N d) hJ

namespace LinearChart

variable [Fintype σ] [DecidableEq σ] [Fintype τ]

/-- The map of affine charts is étale at the origin on the principal
open of the denominator. -/
theorem fractions_isEtaleAt (N : σ → Pol τ) (d : Pol τ) (hd : constantCoeff d = 1)
    (hN : ∀ i, N i - E.L (X i) ∈ degGe 2)
    (hJ : ∀ g ∈ J, fractions N d g = 0) :
    let := (chartPull J N d hJ).toRingHom.toAlgebra
    Algebra.IsEtaleAt (Pol σ ⧸ J) (RingHom.ker (originEval d hd)) := by
  let := (chartPull J N d hJ).toRingHom.toAlgebra
  have : IsScalarTower ℂ (Pol σ ⧸ J) (Localization.Away d) :=
    IsScalarTower.of_algHom (chartPull J N d hJ)
  have : Algebra.FormallyEtale (Pol τ) (Localization.Away d) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers d)
  exact E.isEtaleAt (Ideal.Quotient.mkₐ ℂ J) Ideal.Quotient.mk_surjective
    (fun _ hg => Ideal.Quotient.eq_zero_iff_mem.mpr hg) N d hd
    (IsLocalization.Away.algebraMap_isUnit d) hN (fractions_X N d)
    (RingHom.ker (originEval d hd)) (originEval_under d hd)

/-- After shrinking once more by a function nonzero at the origin, the
chart map is étale over the full base chart. -/
theorem fractions_etale_open (N : σ → Pol τ) (d : Pol τ) (hd : constantCoeff d = 1)
    (hN : ∀ i, N i - E.L (X i) ∈ degGe 2)
    (hJ : ∀ g ∈ J, fractions N d g = 0) :
    let := (chartPull J N d hJ).toRingHom.toAlgebra
    ∃ t : Localization.Away d, originEval d hd t ≠ 0 ∧
      Algebra.Etale (Pol σ ⧸ J) (Localization.Away t) := by
  let := (chartPull J N d hJ).toRingHom.toAlgebra
  have : IsScalarTower ℂ (Pol σ ⧸ J) (Localization.Away d) :=
    IsScalarTower.of_algHom (chartPull J N d hJ)
  have : Algebra.FinitePresentation (Pol τ) (Localization.Away d) :=
    Algebra.FinitePresentation.of_isLocalizationAway d
  have : Algebra.FinitePresentation ℂ (Localization.Away d) :=
    Algebra.FinitePresentation.trans _ (Pol τ) _
  have : Algebra.FinitePresentation (Pol σ ⧸ J) (Localization.Away d) :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation ℂ _ _
  have : Algebra.IsEtaleAt (Pol σ ⧸ J) (RingHom.ker (originEval d hd)) :=
    E.fractions_isEtaleAt N d hd hN hJ
  exact Algebra.exists_etale_of_isEtaleAt (R := Pol σ ⧸ J) (RingHom.ker (originEval d hd))

end LinearChart
end SymFun.HookRibbon.Nodal
