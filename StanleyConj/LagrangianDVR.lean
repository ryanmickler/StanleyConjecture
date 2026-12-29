import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# A discrete valuation ring at a minimal prime of a principal ideal

Let `A` be a domain that is a finitely generated algebra over a field `k` of characteristic zero,
and let `q` be a minimal prime over `(t)` for some `t ≠ 0` in `A`. We construct an injective
homomorphism from `A` to a discrete valuation ring `O` for which `q` is the preimage of the maximal
ideal (`exists_dvr_of_mem_minimalPrimes`).

The integral closure `C` of `A` in its field of fractions is Noetherian, by Noether normalization
and the finiteness of integral closures in separable extensions. A prime `Q` of `C` over `q` is a
minimal prime over `t C`, so it has height one by Krull's principal ideal theorem. We take `O` to
be the localization of `C` at `Q`.
-/

open IsLocalRing

namespace UnionCorr.Lagrangian

variable (k : Type) [Field k] [CharZero k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

include k in
/-- The integral closure of a finitely generated domain over a field of characteristic zero in its
field of fractions is a Noetherian ring. -/
theorem isNoetherianRing_integralClosure :
    IsNoetherianRing (integralClosure A (FractionRing A)) := by
  obtain ⟨s, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let P := MvPolynomial (Fin s) k
  algebraize [g.toRingHom]
  have : Module.Finite P A := hfin
  have hinj : Function.Injective (algebraMap P A) := hg
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).2 hinj
  have : Module.IsTorsionFree P A := inferInstance
  let K := FractionRing P
  let L := FractionRing A
  have : FaithfulSMul P L := (faithfulSMul_iff_algebraMap_injective P L).2 (by
    rw [IsScalarTower.algebraMap_eq P A L]
    exact (IsFractionRing.injective A L).comp hinj)
  let : Algebra K L := FractionRing.liftAlgebra P L
  have : IsScalarTower P K L := FractionRing.isScalarTower_liftAlgebra P L
  have : FiniteDimensional K L := inferInstance
  have : CharZero P := inferInstance
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective P K)
  have : IsIntegralClosure (integralClosure A L) P L :=
    { algebraMap_injective := Subtype.coe_injective
      isIntegral_iff := fun {x} => by
        constructor
        · exact fun hx => ⟨⟨x, hx.tower_top⟩, rfl⟩
        · rintro ⟨y, rfl⟩
          exact isIntegral_trans (R := P) (A := A) _ y.2 }
  exact IsIntegralClosure.isNoetherianRing P K L (integralClosure A L)

/-- **A discrete valuation ring at a minimal prime of a principal ideal.** Let `A` be a domain that
is finitely generated over a field `k` of characteristic zero, let `t ≠ 0`, and let `q` be a minimal
prime over `(t)`. There is a discrete valuation ring `O` that is a `k`-algebra, with an injective
homomorphism `A → O` of `k`-algebras for which `q` is the preimage of the maximal ideal. -/
theorem exists_dvr_of_mem_minimalPrimes {t : A} (ht : t ≠ 0) {q : Ideal A}
    (hq : q ∈ (Ideal.span {t}).minimalPrimes) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O)
      (_ : Algebra k O) (φ : A →ₐ[k] O),
      Function.Injective φ ∧ (maximalIdeal O).comap φ = q := by
  let L := FractionRing A
  let C := integralClosure A L
  have hnoeth : IsNoetherianRing C := isNoetherianRing_integralClosure k A
  have hic : IsIntegrallyClosed C := integralClosure.isIntegrallyClosedOfFiniteExtension L
  have hinj : Function.Injective (algebraMap A C) := fun a b hab =>
    IsFractionRing.injective A L (congrArg Subtype.val hab)
  have hqp : q.IsPrime := hq.isPrime
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := C) q (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]
    exact bot_le)
  have htC : algebraMap A C t ≠ 0 := fun h => ht (hinj (h.trans (map_zero _).symm))
  have htQ : algebraMap A C t ∈ Q := by
    have : t ∈ Q.comap (algebraMap A C) := hQq ▸ hq.le (Ideal.mem_span_singleton_self t)
    exact this
  -- `Q` is a minimal prime over `t C`.
  have hmin : Q ∈ (Ideal.span {algebraMap A C t}).minimalPrimes := by
    refine ⟨⟨hQ, (Ideal.span_singleton_le_iff_mem _).2 htQ⟩, ?_⟩
    rintro J ⟨hJ, hJt⟩ hJQ
    by_contra hne
    obtain ⟨x, hxQ, hxJ⟩ := Set.not_subset.1 hne
    have hlt : J.comap (algebraMap A C) < Q.comap (algebraMap A C) :=
      Ideal.comap_lt_comap_of_integral_mem_sdiff hJQ ⟨hxQ, hxJ⟩ (Algebra.IsIntegral.isIntegral x)
    have hle : q ≤ J.comap (algebraMap A C) := hq.2 ⟨hJ.comap _,
      (Ideal.span_singleton_le_iff_mem _).2 ((Ideal.span_singleton_le_iff_mem J).1 hJt)⟩
        (hQq ▸ hlt.le)
    exact absurd (hQq ▸ hlt) (not_lt_of_ge hle)
  have hheight : Q.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q hmin
  let O := Localization.AtPrime Q
  have hOinj : Function.Injective (algebraMap C O) :=
    IsLocalization.injective O Q.primeCompl_le_nonZeroDivisors
  have hcomap : (maximalIdeal O).comap (algebraMap C O) = Q :=
    Localization.AtPrime.under_maximalIdeal
  have hOic : IsIntegrallyClosed O :=
    isIntegrallyClosed_of_isLocalization O Q.primeCompl Q.primeCompl_le_nonZeroDivisors
  have hne : maximalIdeal O ≠ ⊥ := by
    intro h
    have h1 : algebraMap C O (algebraMap A C t) ∈ maximalIdeal O := by
      rw [← Ideal.mem_comap, hcomap]
      exact htQ
    rw [h, Ideal.mem_bot] at h1
    exact htC (hOinj (h1.trans (map_zero _).symm))
  have hfield : ¬IsField O := fun h => hne (isField_iff_maximalIdeal_eq.1 h)
  have huniq : ∃! P : Ideal O, P ≠ ⊥ ∧ P.IsPrime := by
    refine ⟨maximalIdeal O, ⟨hne, inferInstance⟩, ?_⟩
    rintro P ⟨hP0, hP⟩
    have hPQ : P.comap (algebraMap C O) ≤ Q :=
      (Ideal.comap_mono (IsLocalRing.le_maximalIdeal hP.ne_top)).trans hcomap.le
    have hPp : (P.comap (algebraMap C O)).IsPrime := hP.comap _
    have hPm : P = (P.comap (algebraMap C O)).map (algebraMap C O) :=
      (IsLocalization.map_under Q.primeCompl O P).symm
    rcases hPQ.eq_or_lt with h | h
    · rw [hPm, h.trans hcomap.symm]
      exact IsLocalization.map_under Q.primeCompl O _
    · exfalso
      have h1 := (Ideal.height_add_one_le_of_lt_of_isPrime h).trans hheight
      have h2 : (P.comap (algebraMap C O)).height = 0 := by
        by_contra h0
        have h3 : (1 : ℕ∞) ≤ (P.comap (algebraMap C O)).height := Order.one_le_iff_ne_zero.2 h0
        have h4 : (1 : ℕ∞) + 1 ≤ 1 := (add_le_add_left h3 1).trans h1
        exact absurd h4 (by decide)
      rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot] at h2
      exact hP0 (by rw [hPm, h2, Ideal.map_bot])
  have hiff : IsDiscreteValuationRing O ↔
      IsIntegrallyClosed O ∧ ∃! P : Ideal O, P ≠ ⊥ ∧ P.IsPrime :=
    (IsDiscreteValuationRing.TFAE O hfield).out 1 4
  have hdvr : IsDiscreteValuationRing O := hiff.2 ⟨hOic, huniq⟩
  refine ⟨O, inferInstance, inferInstance, hdvr, inferInstance,
    (IsScalarTower.toAlgHom k C O).comp (IsScalarTower.toAlgHom k A C), hOinj.comp hinj, ?_⟩
  change (maximalIdeal O).comap ((algebraMap C O).comp (algebraMap A C)) = q
  rw [← Ideal.comap_comap, hcomap, hQq]

end UnionCorr.Lagrangian
