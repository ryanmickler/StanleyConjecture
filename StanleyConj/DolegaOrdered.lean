import StanleyConj.DolegaHaiman
import StanleyConj.DolegaAllocations
import StanleyConj.UnionFKTwoBoxCharacter
import StanleyConj.WeightZero

/-!
# Reduction to resolutions of the multiplicity spaces

This file reduces Dołęga's conjecture to a statement without Macdonald functions, following §§1–6 of
`notes/macdonald_cumulants/schur_positivity.md`. The statement asks for graded resolutions of the
Schur multiplicities of explicit traces, which sum over the allocations of the labels. The other
hypothesis is Haiman's theorem on the fibres at monomial ideals with at least three boxes. The
smaller fibres have direct proofs in the library. No formula for LLT polynomials is used.
-/

namespace Dolega
noncomputable section
open Classical Finset SymFun UnionCorr UnionCorr.Isospectral MacCongruence

/-- The hypothesis that the Frobenius characteristic of the fibre at the monomial ideal of μ is the
modified Macdonald function of μ, for diagrams with at least three boxes. This is Haiman, *Hilbert
schemes, polygraphs, and the Macdonald positivity conjecture*, arXiv:math/0010246v2, §3.9, (55)–(56)
and Theorem 2, pp. 22–23, https://arxiv.org/pdf/math/0010246v2#page=22.
`Dolega.haimanLargeFibre_of_cited` deduces it from the library's admitted form of the theorem. -/
def HaimanLargeFibre (φ : QQt →+* ℂ) : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ⁻¹ macT⁻¹ P →
    ∀ μ : YoungDiagram, 3 ≤ μ.size →
      fibreFrobenius μ (plane φ) (Fin μ.size) =
        MvPolynomial.map (φ.comp invertQ) (haimanModifiedK P μ)

/-- The fibres with at most two boxes have direct proofs, so the hypothesis for at least three boxes
gives all fibres. -/
theorem haimanFibre_of_large {φ : QQt →+* ℂ} (h : HaimanLargeFibre φ) : HaimanFibre φ := by
  intro P hP
  apply (monomialFibreMacdonaldCharacter_iff_size_ge_three _ hP).mpr
  rw [dualPlane_invertQ]
  exact h P hP

variable {P : YoungDiagram → SymFun QQt}

/-- The modified Macdonald function of a diagram is homogeneous of degree its size. -/
theorem modified_homogeneous (hP : IsMacdonaldP macQ macT⁻¹ P) (lam : YoungDiagram) :
    SymFun.IsHomogeneous (modified P lam) lam.size := by
  apply isHomogeneous_smul
  intro ρ h
  apply isHomogeneous_macJ hP lam
  intro hz
  apply h
  change MvPolynomial.coeff ρ
    (scaleHom (fun k => (1 - macT⁻¹ ^ (k : ℕ))⁻¹) (macJ macQ macT⁻¹ P lam)) = 0
  rw [coeff_scaleHom, hz, mul_zero]

variable {ι : Type} [Fintype ι] (shapes : ι → YoungDiagram)

/-- The product of modified Macdonald functions for a set partition is homogeneous of degree the
total size of the inputs. -/
theorem endpoint_homogeneous (hP : IsMacdonaldP macQ macT⁻¹ P) (π : Setoid ι) :
    SymFun.IsHomogeneous (endpoint P shapes π) (∑ i, (shapes i).size) := by
  rw [← sum_size_blocks shapes π]
  exact MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun B _ =>
    modified_homogeneous hP (rowSum shapes (block π B))

/-- The Schur coefficient of the cumulant at a diagram of a different size is zero. -/
theorem kostka_eq_zero_of_size_ne (hP : IsMacdonaldP macQ macT⁻¹ P) (μ : YoungDiagram)
    (hμ : μ.size ≠ ∑ i, (shapes i).size) : kostka P shapes μ = 0 := by
  rw [kostka_eq_sum, sum_eq_zero, mul_zero]
  intro π _
  rw [hallForm, diagForm_eq_zero_of_isHomogeneous _ (endpoint_homogeneous shapes hP π)
    (isHomogeneous_schur μ) hμ.symm, mul_zero]

variable (φ : QQt →+* ℂ)

/-- The trace of a torus element and a permutation on the fibre at the origin of the algebra (3) for
π, as a sum over allocations. -/
def originTrace (π : Setoid ι) :
    Equiv.Perm (Fin (∑ i, (shapes i).size)) → ℂ :=
  allocationTrace (fun B : Quotient π => rowSum shapes (block π B)) (plane φ)

/-- The Frobenius characteristic of this trace is the product of the characteristics of the fibres
of the blocks, as in (4). -/
theorem frobenius_originTrace (π : Setoid ι) :
    frobenius (originTrace shapes φ π) = fibreProduct φ shapes π := by
  exact frobenius_allocationTrace _ _ (by rw [Fintype.card_fin, sum_size_blocks])

/-- The coefficients F μ π are the Schur coefficients of the characteristic of the fibre at the
origin, for all μ. They are polynomials with integer coefficients, not assumed nonnegative. -/
def OriginDecomposition (F : YoungDiagram → Setoid ι → MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ π, frobenius (originTrace shapes φ π) =
    ∑ μ ∈ sizeEq (∑ i, (shapes i).size),
      MvPolynomial.aeval ![φ macQ, φ macT] (F μ π) • schur μ

/-- The Schur coefficients of the fibre at the origin are obtained from the decomposition by
orthonormality of the Schur functions. -/
theorem orderedEndpointCharacter_of_origin
    {F : YoungDiagram → Setoid ι → MvPolynomial (Fin 2) ℤ}
    (hF : OriginDecomposition shapes φ F) {μ : YoungDiagram}
    (hμ : μ.size = ∑ i, (shapes i).size) :
    OrderedEndpointCharacter φ shapes μ (F μ) := by
  intro π
  rw [← frobenius_originTrace, hF π, hallForm, diagForm_sum_smul_left]
  have h (ν : YoungDiagram) : diagForm (fun ρ => (ρ.zee : ℂ)) (schur ν) (schur μ) =
      if ν = μ then 1 else 0 := schur_orthonormal ν μ
  simp only [h, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_sizeEq.mpr hμ, ite_true]

/-- The hypothesis that every tuple of shapes has a decomposition of the fibres at the origin and,
for each Schur label of the right size, a relative resolution with these coefficients as endpoint
numerators. -/
def OrderedResolutions (φ : QQt →+* ℂ) : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ shapes : Fin r → YoungDiagram,
    ∃ F, OriginDecomposition shapes φ F ∧
      ∀ μ : YoungDiagram, μ.size = ∑ i, (shapes i).size → Nonempty (RelativeResolution (F μ))

/-- Dołęga, *Macdonald cumulants, G-inversion polynomials and G-parking functions*,
arXiv:1707.02656v2, Conjecture 1.2, p. 4, follows from Haiman's theorem on the fibres and from the
resolutions of `OrderedResolutions`, for one embedding of the parameter field in ℂ.
https://arxiv.org/pdf/1707.02656v2#page=4 -/
theorem dolega_1707_02656v2_conj_1_2_macdonald_positivity_of_ordered
    (hH : HaimanLargeFibre φ) (hR : OrderedResolutions φ) :
    dolega_1707_02656v2_conj_1_2_macdonald_positivity := by
  intro P hP r hr shapes μ
  by_cases hμ : μ.size = ∑ i, (shapes i).size
  · let : NeZero r := ⟨hr.ne'⟩
    obtain ⟨F, hF, hres⟩ := hR r hr shapes
    have hf := (endpointCharacter_iff_ordered φ shapes (haimanFibre_of_large hH) hP μ (F μ)).mpr
      (orderedEndpointCharacter_of_origin shapes φ hF hμ)
    obtain ⟨R⟩ := hres μ hμ
    obtain ⟨p, _, hp⟩ := kostka_eq_top P shapes μ hf R
    exact ⟨p, hp⟩
  · exact ⟨0, by rw [map_zero, kostka_eq_zero_of_size_ne shapes hP μ hμ]⟩

end
end Dolega
