import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Reduction along an étale map

For an étale algebra over a Noetherian base, extending a radical ideal gives
a radical ideal. This is the affine form of the preservation of reducedness
by étale morphisms (Stacks Project, Section 59.26, tag `03PA`, and Lemma 66.12.3,
tag `03IQ`). It will be applied to ideals of total isospectral charts before
specialization to a fibre.
-/

open scoped TensorProduct

namespace UnionCorr.Isospectral

noncomputable section

/-- An étale algebra over a reduced Noetherian ring is reduced. -/
private theorem isReduced_of_etale (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [IsReduced R] [Algebra.Etale R S] : IsReduced S := by
  classical
  let P := minimalPrimes R
  let := (minimalPrimes.finite_of_isNoetherianRing (R := R)).fintype
  let (p : P) : (p.1 : Ideal R).IsPrime := p.2.isPrime
  let F (p : P) := (p.1 : Ideal R).ResidueField
  let (p : P) : Field (F p) := inferInstanceAs (Field (p.1 : Ideal R).ResidueField)
  let (p : P) : Algebra R (F p) := inferInstanceAs (Algebra R (p.1 : Ideal R).ResidueField)
  let f : R →ₐ[R] (∀ p : P, F p) := Algebra.ofId R _
  have hf : Function.Injective f := by
    apply (RingHom.injective_iff_ker_eq_bot f.toRingHom).mpr
    apply le_antisymm _ bot_le
    intro x hx
    have he (p : P) : algebraMap R (F p) x = 0 := congrFun (RingHom.mem_ker.mp hx) p
    have hm : x ∈ sInf (minimalPrimes R) := Ideal.mem_sInf.mpr fun p hp => by
      let : p.IsPrime := hp.isPrime
      exact Ideal.algebraMap_residueField_eq_zero.mp (he ⟨p, hp⟩)
    rwa [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced] at hm
  let g := Algebra.TensorProduct.map (AlgHom.id R S) f
  have hg : Function.Injective g := Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf
  let (p : P) : IsReduced (S ⊗[R] F p) := by
    have h := Algebra.FormallyUnramified.isReduced_of_field (F p) (F p ⊗[R] S)
    exact isReduced_of_injective (Algebra.TensorProduct.comm R S (F p)).toRingHom
      (Algebra.TensorProduct.comm R S (F p)).injective
  let e := Algebra.TensorProduct.piRight R R S F
  let : IsReduced (S ⊗[R] (∀ p : P, F p)) :=
    isReduced_of_injective e.toRingHom e.injective
  let r := (Algebra.TensorProduct.rid R R S).symm
  exact isReduced_of_injective (g.comp r.toAlgHom) (hg.comp r.injective)

/-- Extending an ideal along an étale map of Noetherian affine charts commutes
with taking its radical. -/
theorem map_radical_eq_of_etale {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [Algebra.Etale R S] (I : Ideal R) :
    I.radical.map (algebraMap R S) = (I.map (algebraMap R S)).radical := by
  let J := I.radical
  let : IsReduced (R ⧸ J) := (Ideal.isRadical_iff_quotient_reduced J).mp (Ideal.radical_isRadical I)
  let : IsReduced ((R ⧸ J) ⊗[R] S) := isReduced_of_etale (R ⧸ J) ((R ⧸ J) ⊗[R] S)
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor S J
  have h : (J.map (algebraMap R S)).IsRadical := (Ideal.isRadical_iff_quotient_reduced _).mpr
    (isReduced_of_injective e.toRingHom e.injective)
  exact (Ideal.map_radical_le _).antisymm (h.radical_le_iff.mpr (Ideal.map_mono Ideal.le_radical))

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- Adjoining the same ordered coordinates to the source and target of an étale
chart map is étale, by polynomial base change. -/
theorem mvPolynomial_etale (R S σ : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] : Algebra.Etale (MvPolynomial σ R) (MvPolynomial σ S) := by
  let f := MvPolynomial.algebraTensorAlgEquiv (σ := σ) R S
  let e : MvPolynomial σ R ⊗[R] S ≃ₐ[MvPolynomial σ R] MvPolynomial σ S :=
    { ((Algebra.TensorProduct.comm R (MvPolynomial σ R) S).trans
        (f.restrictScalars R)).toRingEquiv with
      commutes' := fun p => by
        change f (1 ⊗ₜ[R] p) = MvPolynomial.map (algebraMap R S) p
        rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul] }
  exact Algebra.Etale.of_equiv e

end

end UnionCorr.Isospectral
