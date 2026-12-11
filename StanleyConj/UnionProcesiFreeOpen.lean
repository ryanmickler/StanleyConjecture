import StanleyConj.UnionKernelDerivedFibre
import StanleyConj.UnionHilbertChow
import StanleyConj.UnionTripleChartSmooth
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# A common free neighborhood for the ordered restriction kernel

Haiman's finite flatness theorem for the isospectral projection applies
to the universal ordered algebra on each Hilbert chart. The two inputs
give a tensor product after pullback to the triple chart. Around every
prime we can therefore choose one principal neighborhood on which both
modules in the kernel construction are free.
-/

open MvPolynomial
open scoped TensorProduct
namespace UnionCorr.Isospectral
noncomputable section
set_option maxSynthPendingDepth 6

/-- **Cited theorem.** For a positive number of labels equal to the colength,
the universal ordered algebra is flat over its Hilbert chart.

**Source.** Mark Haiman, *Hilbert schemes, polygraphs and the Macdonald
positivity conjecture* (2001), arXiv:math/0010246v2, Theorem 1 and
its finite-flat conclusion in §5.1, p. 57, immediately before Theorem 6. There the isospectral
projection is a flat family of degree `n!`.
https://arxiv.org/pdf/math/0010246v2#page=57

**Translation.** The monomial-basis chart represents the Hilbert functor
on its basis open by `chartFamilyEquiv`. The ordered space is the reduced
Hilbert–Chow fibre product of Definition 3.2.4, as in
`comap_chartChowFibreIdeal_radical`. A bijection of the labels just permutes
the plane factors. We use only flatness over the chart here. Finiteness is
proved separately in `orderedSpectrumFibre_finite`.

**Check.** On 11 December 2026 we compared Definition 3.2.4 and the
deduction of flatness from Theorem 1 in §5.1 of the arXiv PDF with
the reduced total chart. This input concerns the projection to
the Hilbert chart. It imposes no reducedness on individual fibres. -/
theorem haiman2001_theorem_1_orderedChart_flat (μ : YoungDiagram) (ι : Type)
    [Fintype ι] [Nonempty ι] (hc : Fintype.card ι = μ.size) :
    Module.Flat (ChartRing μ) (MvPolynomial (ι × Fin 2) (ChartRing μ) ⧸
      orderedSpectrumFibreIdeal μ ι (AlgHom.id ℂ (ChartRing μ))) := by
  sorry

/-- Pulling the universal flat ordered algebra back along any affine
chart family preserves flatness, including over nonreduced bases.
The radical in the ordered ideal is taken before this pullback. -/
theorem orderedSpectrumFibre_flat {μ : YoungDiagram} {ι R : Type} [Fintype ι] [Nonempty ι]
    [CommRing R] [Algebra ℂ R] (p : ChartRing μ →ₐ[ℂ] R) (hc : Fintype.card ι = μ.size) :
    Module.Flat R (MvPolynomial (ι × Fin 2) R ⧸ orderedSpectrumFibreIdeal μ ι p) := by
  let : Algebra (ChartRing μ) R := p.toRingHom.toAlgebra
  let : IsScalarTower ℂ (ChartRing μ) R := IsScalarTower.of_algebraMap_eq' p.comp_algebraMap.symm
  let a := AlgHom.id ℂ (ChartRing μ)
  let := haiman2001_theorem_1_orderedChart_flat μ ι hc
  have h := map_orderedSpectrumFibreIdeal (ι := ι) a p
  exact Module.Flat.of_linearEquiv (polynomialQuotientBaseChange (R := ChartRing μ) (S := R) h).symm.toLinearEquiv

/-- The ordered input product is flat over the common base when its two
nonempty blocks have the prescribed cardinalities. Its algebra is the
tensor product of the two independently pulled-back Procesi algebras. -/
theorem orderedSpectrumFibreProduct_flat {μ ν : YoungDiagram} {ι κ R : Type}
    [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] [CommRing R] [Algebra ℂ R]
    (p : ChartRing μ →ₐ[ℂ] R) (q : ChartRing ν →ₐ[ℂ] R)
    (hι : Fintype.card ι = μ.size) (hκ : Fintype.card κ = ν.size) :
    Module.Flat R (MvPolynomial ((ι ⊕ κ) × Fin 2) R ⧸ orderedSpectrumFibreProductIdeal ι κ p q) := by
  let := orderedSpectrumFibre_flat p hι
  let := orderedSpectrumFibre_flat q hκ
  exact Module.Flat.of_linearEquiv (orderedSpectrumFibreProductQuotientEquiv p q).toLinearEquiv

/-- A finite flat module over a Noetherian ring has a principal neighborhood
of each prime on which it is free. The same basis extends to every algebra
in which the chosen denominator is a unit. -/
private theorem exists_free_baseChange_near (R M : Type) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M] (p : Ideal R) [p.IsPrime] :
    ∃ f ∉ p, ∀ (T : Type) [CommRing T] [Algebra R T], IsUnit (algebraMap R T f) →
      Module.Free T (T ⊗[R] M) := by
  let := Module.finitePresentation_of_finite R M
  let Rp := Localization.AtPrime p
  let Mp := LocalizedModule.AtPrime p M
  let : Module.Free Rp Mp := Module.free_of_flat_of_isLocalRing
  obtain ⟨f, hf, hb, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M) Rp
  refine ⟨f, hf, ?_⟩
  intro T _ _ hu
  let A := Localization.Away f
  let : Algebra A T := (IsLocalization.Away.lift (S := A) f hu).toAlgebra
  let : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq fun r =>
    (IsLocalization.Away.lift_eq (S := A) f hu r).symm
  let : Module.Free A (A ⊗[R] M) := Module.Free.of_equiv (LocalizedModule.equivTensorProduct (.powers f) M)
  exact Module.Free.of_equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange R A T T M)

variable {μ ν lam : YoungDiagram}
local notation "A" => TripleChartRing μ ν lam
local notation "g" f => IsScalarTower.toAlgHom ℂ A (Localization.Away f)
local notation "out" => tripleChartOutput μ ν lam
local notation "left" => tripleChartFirst μ ν lam
local notation "right" => tripleChartSecond μ ν lam
local notation "Iμ" => Cell μ
local notation "Iν" => Cell ν

set_option maxHeartbeats 1200000 in
/-- At every prime of the triple Hilbert chart, a principal open inside the prescribed open `D(d)`
simultaneously trivializes the ordered output and the two-block ordered
input. The two inputs are nonempty and their lengths add to the output
length. The open may meet the collision boundary. -/
theorem exists_ordered_free_open_inside (p : Ideal A) [p.IsPrime] (d : A) (hd : d ∉ p)
    (e : Cell lam ≃ Iμ ⊕ Iν) (i : Iμ) (j : Iν) :
    ∃ f ∉ p, IsUnit (algebraMap A (Localization.Away f) d) ∧
      Module.Free (Localization.Away f) (MvPolynomial ((Iμ ⊕ Iν) × Fin 2) (Localization.Away f) ⧸
        orderedSpectrumFibreIdeal lam (Iμ ⊕ Iν) ((g f).comp out)) ∧
      Module.Free (Localization.Away f) (MvPolynomial ((Iμ ⊕ Iν) × Fin 2) (Localization.Away f) ⧸
        orderedSpectrumFibreProductIdeal Iμ Iν ((g f).comp left) ((g f).comp right)) := by
  let : Nonempty Iμ := ⟨i⟩
  let : Nonempty Iν := ⟨j⟩
  let : Algebra.FiniteType ℂ (PairChartRing μ ν) := Algebra.FiniteType.trans (S := ChartRing μ) inferInstance inferInstance
  let : Algebra.FiniteType ℂ A := Algebra.FiniteType.trans (S := PairChartRing μ ν) inferInstance inferInstance
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  let M := MvPolynomial ((Iμ ⊕ Iν) × Fin 2) A ⧸ orderedSpectrumFibreIdeal lam (Iμ ⊕ Iν) out
  let N := MvPolynomial ((Iμ ⊕ Iν) × Fin 2) A ⧸ orderedSpectrumFibreProductIdeal Iμ Iν left right
  let := orderedSpectrumFibre_finite (ι := Iμ ⊕ Iν) out
  let := orderedSpectrumFibreProduct_finite (ι := Iμ) (κ := Iν) left right
  let := orderedSpectrumFibre_flat (ι := Iμ ⊕ Iν) out
    ((Fintype.card_congr e).symm.trans (by simp [Cell, YoungDiagram.size]))
  let := orderedSpectrumFibreProduct_flat (ι := Iμ) (κ := Iν) left right
    (by simp [Cell, YoungDiagram.size]) (by simp [Cell, YoungDiagram.size])
  obtain ⟨a, ha, hM⟩ := exists_free_baseChange_near A M p
  obtain ⟨b, hb, hN⟩ := exists_free_baseChange_near A N p
  refine ⟨(a * b) * d, fun h => (‹p.IsPrime›.mem_or_mem h).elim
    (fun hab => (‹p.IsPrime›.mem_or_mem hab).elim ha hb) hd, ?_⟩
  let T := Localization.Away ((a * b) * d)
  have hu := IsLocalization.Away.algebraMap_isUnit (S := T) ((a * b) * d)
  simp only [map_mul, IsUnit.mul_iff] at hu
  let := hM T hu.1.1
  let := hN T hu.1.2
  exact ⟨hu.2, Module.Free.of_equiv (polynomialQuotientBaseChange
    (map_orderedSpectrumFibreIdeal out (g ((a * b) * d)))).toLinearEquiv,
    Module.Free.of_equiv (polynomialQuotientBaseChange
    (map_orderedSpectrumFibreProductIdeal left right (g ((a * b) * d)))).toLinearEquiv⟩

/-- At every prime of the triple Hilbert chart, one principal open
simultaneously trivializes the ordered output and the two-block ordered
input. The two inputs are nonempty and their lengths add to the output
length. The open may meet the collision boundary. -/
theorem exists_ordered_free_open (p : Ideal A) [p.IsPrime]
    (e : Cell lam ≃ Iμ ⊕ Iν) (i : Iμ) (j : Iν) :
    ∃ f ∉ p,
      Module.Free (Localization.Away f) (MvPolynomial ((Iμ ⊕ Iν) × Fin 2) (Localization.Away f) ⧸
        orderedSpectrumFibreIdeal lam (Iμ ⊕ Iν) ((g f).comp out)) ∧
      Module.Free (Localization.Away f) (MvPolynomial ((Iμ ⊕ Iν) × Fin 2) (Localization.Away f) ⧸
        orderedSpectrumFibreProductIdeal Iμ Iν ((g f).comp left) ((g f).comp right)) := by
  obtain ⟨f, hf, _, ho, hi⟩ := exists_ordered_free_open_inside p 1
    p.primeCompl.one_mem e i j
  exact ⟨f, hf, ho, hi⟩

end
end UnionCorr.Isospectral
