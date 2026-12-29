import StanleyConj.DolegaOrdered
import Mathlib.RepresentationTheory.Character

/-!
# Schur coefficients as dimensions of spaces of equivariant maps

The bigraded pieces of the fibre at the origin in §3 of
`notes/macdonald_cumulants/schur_positivity.md` are representations of the symmetric group. This
file computes a Schur coefficient of their Frobenius characteristic as the dimension of a space of
equivariant maps from the representation with that Schur character. The existence of a
representation with a given Schur character is a hypothesis in this file. It is proved in
`StanleyConj.DolegaEndpointsSchur`.
-/

namespace Dolega
noncomputable section
open Classical CategoryTheory Equiv Finset Module SymFun UnionCorr.Isospectral

variable {L : Type} [Fintype L]

/-- The representation V has the Schur character of μ, in the convention that takes the character at
the inverse permutation. A permutation and its inverse have the same cycle type. Compare Haiman,
*Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*, arXiv:math/0010246v2, §3.9,
(53)–(54), p. 22, https://arxiv.org/pdf/math/0010246v2#page=22. -/
def IsSchurCharacter (μ : YoungDiagram) (V : FDRep ℂ (Perm L)) : Prop :=
  ∀ g : Perm L, V.character g⁻¹ = hallForm (pMon (permutationPowerType g)) (schur μ)

/-- A finite list of nonnegative bidegrees with a representation of the symmetric group in each.
Representations outside the list are ignored. -/
structure FibreGrading (L : Type) where
  /-- Bidegrees including every nonzero graded piece. -/
  degrees : Finset Bidegree
  /-- The ordinary finite-dimensional representations in these bidegrees. -/
  piece : Bidegree → FDRep ℂ (Perm L)

namespace FibreGrading
variable (A : FibreGrading L)

/-- Joint trace of a plane scaling and a permutation, with q horizontal. -/
def trace (x : Fin 2 → ℂ) (g : Perm L) : ℂ :=
  ∑ b ∈ A.degrees, (b.prod fun i n => x i ^ n) * (A.piece b).character g

/-- The numerator polynomial records dimensions of ordinary equivariant
maps from V to each graded piece. -/
def numerator (V : FDRep ℂ (Perm L)) : MvPolynomial (Fin 2) ℤ :=
  ∑ b ∈ A.degrees, MvPolynomial.monomial b (finrank ℂ (V ⟶ A.piece b) : ℤ)

/-- The Schur coefficient of the characteristic of the graded trace is the polynomial of the
dimensions of the spaces of equivariant maps from V. The proof averages characters over the group in
each bidegree. -/
theorem numerator_eq_coefficient {μ : YoungDiagram} {V : FDRep ℂ (Perm L)}
    (hV : IsSchurCharacter μ V) (x : Fin 2 → ℂ) :
    MvPolynomial.aeval x (A.numerator V) = hallForm (frobenius (A.trace x)) (schur μ) := by
  let _ : Invertible (Nat.card (Perm L) : ℂ) :=
    invertibleOfNonzero (by rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos.ne')
  rw [numerator, map_sum, frobenius, hallForm, diagForm_comm, diagForm_smul_right,
    diagForm_comm, diagForm_sum_smul_left]
  unfold IsSchurCharacter hallForm at hV
  simp_rw [← hV, trace, sum_mul]
  rw [sum_comm (s := univ), mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have hm := FDRep.scalar_product_char_eq_finrank_equivariant V (A.piece b)
  rw [Nat.card_eq_fintype_card] at hm
  rw [MvPolynomial.aeval_monomial, map_natCast, ← hm]
  simp only [mul_assoc, ← mul_sum]
  ring

end FibreGrading

variable {ι : Type} [Fintype ι] (shapes : ι → YoungDiagram) (φ : QQt →+* ℂ)

/-- If the graded representations have the traces of the fibres at the origin, their multiplicity
polynomials are the endpoint coefficients. -/
theorem orderedEndpointCharacter_of_trace {μ : YoungDiagram}
    {V : FDRep ℂ (Perm (Fin (∑ i, (shapes i).size)))} (hV : IsSchurCharacter μ V)
    (A : Setoid ι → FibreGrading (Fin (∑ i, (shapes i).size)))
    (hA : ∀ π, (A π).trace ![φ macQ, φ macT] = originTrace shapes φ π) :
    OrderedEndpointCharacter φ shapes μ (fun π => (A π).numerator V) := by
  intro π
  rw [FibreGrading.numerator_eq_coefficient _ hV, hA π, frobenius_originTrace]

/-- The generating function of the last cokernel is the Schur coefficient of the cumulant, deduced
from the traces on the fibres at the origin. -/
theorem kostka_eq_top_of_trace [Nonempty ι] {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT⁻¹ P) (hH : HaimanLargeFibre φ)
    {μ : YoungDiagram} {V : FDRep ℂ (Perm (Fin (∑ i, (shapes i).size)))} (hV : IsSchurCharacter μ V)
    (A : Setoid ι → FibreGrading (Fin (∑ i, (shapes i).size)))
    (hA : ∀ π, (A π).trace ![φ macQ, φ macT] = originTrace shapes φ π)
    (R : RelativeResolution (fun π => (A π).numerator V)) :
    ∃ p : MvPolynomial (Fin 2) ℕ, (∀ b, MvPolynomial.coeff b p = R.top b) ∧
      MvPolynomial.aeval ![macQ, macT] p = kostka P shapes μ :=
  kostka_eq_top P shapes μ
    ((endpointCharacter_iff_ordered φ shapes (haimanFibre_of_large hH) hP μ _).mpr
      (orderedEndpointCharacter_of_trace shapes φ hV A hA)) R

/-- The hypothesis that every tuple of shapes has graded representations with the traces of the
fibres at the origin and, for each Schur label of the right size, a relative resolution with their
multiplicities as endpoint numerators. -/
def GradedResolutions (φ : QQt →+* ℂ) : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ shapes : Fin r → YoungDiagram,
    ∃ A : Setoid (Fin r) → FibreGrading (Fin (∑ i, (shapes i).size)),
      (∀ π, (A π).trace ![φ macQ, φ macT] = originTrace shapes φ π) ∧
      ∀ μ : YoungDiagram, μ.size = ∑ i, (shapes i).size →
        ∃ V, IsSchurCharacter μ V ∧ Nonempty (RelativeResolution (fun π => (A π).numerator V))

/-- Dołęga, *Macdonald cumulants, G-inversion polynomials and G-parking functions*,
arXiv:1707.02656v2, Conjecture 1.2, p. 4, follows from Haiman's theorem on the fibres and from the
resolutions of `GradedResolutions`. https://arxiv.org/pdf/1707.02656v2#page=4 -/
theorem dolega_1707_02656v2_conj_1_2_macdonald_positivity_of_graded
    (hH : HaimanLargeFibre φ) (hR : GradedResolutions φ) :
    dolega_1707_02656v2_conj_1_2_macdonald_positivity := by
  intro P hP r hr shapes μ
  by_cases hμ : μ.size = ∑ i, (shapes i).size
  · let : NeZero r := ⟨hr.ne'⟩
    obtain ⟨A, hA, hres⟩ := hR r hr shapes
    obtain ⟨V, hV, ⟨R⟩⟩ := hres μ hμ
    obtain ⟨p, _, hp⟩ := kostka_eq_top_of_trace shapes φ hP hH hV A hA R
    exact ⟨p, hp⟩
  · exact ⟨0, by rw [map_zero, kostka_eq_zero_of_size_ne shapes hP μ hμ]⟩

end
end Dolega
