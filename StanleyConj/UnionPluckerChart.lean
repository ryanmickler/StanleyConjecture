import StanleyConj.UnionChartCover
import StanleyConj.UnionPluckerSection
import StanleyConj.UnionRelativeKernel

/-!
# A quotient whose kernel is an ideal is a point of a Hilbert chart

This is the second part of step 2 of the proof in `notes/grojnowski_union/grassmannian_section.md`.
Let `P` give a quotient of the output algebra of rank `a` over a local complex algebra, and suppose
that its kernel is an ideal. Then the quotient is a point of a monomial chart of the Hilbert scheme
of `a` points (`exists_matchesQuotient`). The diagram of the chart is chosen on the residue field.
Flatness and Nakayama's lemma lift its monomials to a basis over the local algebra. No result of
this module uses an admitted theorem.
-/

open MvPolynomial
open scoped TensorProduct

namespace UnionCorr.Plucker

section ResidueField

variable {S : Type*} [CommRing S] [IsLocalRing S]

/-- Let `I` define a finite flat quotient of `S[x, y]` over a local ring `S`. If the monomials of
`μ` form a basis of the quotient over the residue field, they form a basis over `S`. Flatness gives
linear independence and Nakayama's lemma gives spanning. -/
theorem monomialBasisOf_of_residueField {μ : YoungDiagram} (I : Ideal (MvPolynomial (Fin 2) S))
    [Module.Finite S (MvPolynomial (Fin 2) S ⧸ I)]
    [Module.Flat S (MvPolynomial (Fin 2) S ⧸ I)]
    (h : MonomialBasisOf μ (I.map (MvPolynomial.map (algebraMap S (IsLocalRing.ResidueField S))))) :
    MonomialBasisOf μ I := by
  let k := IsLocalRing.ResidueField S
  let J := I.map (MvPolynomial.map (algebraMap S k))
  let A := MvPolynomial (Fin 2) S ⧸ I
  let e := Isospectral.polynomialQuotientBaseChange
    (show I.map (MvPolynomial.map (algebraMap S k)) = J from rfl)
  let b := h.basis.map e.symm.toLinearEquiv
  let v (c : Cell μ) : A := Ideal.Quotient.mk I (cellMono c.1)
  have hb (c : Cell μ) : (1 : k) ⊗ₜ[S] v c = b c := by
    apply e.injective
    rw [show b c = e.symm (h.basis c) from Module.Basis.map_apply _ _ _, e.apply_symm_apply]
    rw [show h.basis c = Ideal.Quotient.mk J (cellMono c.1) from Module.Basis.mk_apply _ _ _]
    unfold e
    rw [Isospectral.polynomialQuotientBaseChange_tmul, one_smul]
    change Ideal.Quotient.mk J (MvPolynomial.map (algebraMap S k) (cellMono c.1)) = _
    simp [cellMono]
  refine ⟨Module.IsLocalRing.linearIndependent_of_flat v ?_,
    IsLocalRing.span_eq_top_of_tmul_eq_basis v b hb⟩
  rw [show TensorProduct.mk S k A 1 ∘ v = ⇑b from funext hb]
  exact b.linearIndependent

/-- Every finite flat quotient of `S[x, y]` over a local ring `S` has a basis given by the monomials
of some diagram. The ring may have nilpotent elements. -/
theorem exists_monomialBasisOf_local (I : Ideal (MvPolynomial (Fin 2) S))
    [Module.Finite S (MvPolynomial (Fin 2) S ⧸ I)]
    [Module.Flat S (MvPolynomial (Fin 2) S ⧸ I)] :
    ∃ μ, MonomialBasisOf μ I := by
  let k := IsLocalRing.ResidueField S
  let J := I.map (MvPolynomial.map (algebraMap S k))
  let e := Isospectral.polynomialQuotientBaseChange
    (show I.map (MvPolynomial.map (algebraMap S k)) = J from rfl)
  let : Module.Finite k (MvPolynomial (Fin 2) k ⧸ J) := Module.Finite.equiv e.toLinearEquiv
  obtain ⟨μ, hμ⟩ := exists_monomialBasisOf J
  exact ⟨μ, monomialBasisOf_of_residueField I hμ⟩

end ResidueField

/-- Let `P` have a right inverse, and suppose that the kernel of the quotient it gives is an ideal
of the output algebra. Then a chart point of length `a` represents this quotient. The ideal of the
chart point is the inverse image of the kernel in `S[x, y]`. -/
theorem exists_matchesQuotient {S : Type*} [CommRing S] [Algebra ℂ S] [IsLocalRing S]
    {lam : YoungDiagram} {a : ℕ}
    (p : ChartRing lam →ₐ[ℂ] S) (P : Matrix (Fin a) (Cell lam) S) (hP : IsSplitQuotient P)
    (hstable : ∀ (r x : ChartAlgebra p), x ∈ LinearMap.ker (quotientMap p P) →
      r * x ∈ LinearMap.ker (quotientMap p P)) :
    ∃ (μ : YoungDiagram) (q : ChartRing μ →ₐ[ℂ] S), μ.size = a ∧ MatchesQuotient p P q := by
  let π := Ideal.Quotient.mkₐ S (chartFamilyEquiv lam p).1
  let u := (quotientMap p P).comp π.toLinearMap
  have hu : Function.Surjective u :=
    (hP.surjective p).comp (show Function.Surjective π from Ideal.Quotient.mk_surjective)
  let I : Ideal (MvPolynomial (Fin 2) S) :=
    { toAddSubmonoid := u.ker.toAddSubmonoid
      smul_mem' := by
        intro f g hg
        change π (f * g) ∈ LinearMap.ker (quotientMap p P)
        rw [map_mul]
        exact hstable (π f) (π g) hg }
  let e : (MvPolynomial (Fin 2) S ⧸ I) ≃ₗ[S] (Fin a → S) := u.quotKerEquivOfSurjective hu
  let b := (Pi.basisFun S (Fin a)).map e.symm
  let := Module.Finite.of_basis b
  let := Module.Free.of_basis b
  obtain ⟨μ, hμ⟩ := exists_monomialBasisOf_local I
  refine ⟨μ, (chartFamilyEquiv μ).symm ⟨I, hμ⟩, ?_, ?_⟩
  · have h := e.finrank_eq
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hμ.1 hμ.2.ge),
      Fintype.card_coe, Module.finrank_fin_fun] at h
    exact h
  · intro g
    rw [Equiv.apply_symm_apply]
    rfl

end UnionCorr.Plucker
