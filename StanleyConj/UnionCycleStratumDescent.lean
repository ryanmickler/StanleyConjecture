import StanleyConj.UnionCycleStratumFamilies
import StanleyConj.UnionRelativeKernel
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Fields of definition of the triples on a cycle stratum

The coefficients of a point of a punctual parameter chart determine the
three Hilbert-chart points of the additive triple. To prove this, descend
the three plane ideals and then their specified monomial bases along the
extension of fields. This permits a dimension comparison at generic points.
-/

open MvPolynomial
open scoped TensorProduct

namespace UnionCorr.Isospectral
noncomputable section

variable {E F : Type*} [Field E] [Field F] [Algebra E F]

/-- A prescribed monomial basis of a plane quotient descends under extension
of fields. Linear independence descends by restriction of scalars. Faithful
flatness gives finiteness before extension, and scalar extension preserves
the dimension, so the descended monomials also span. -/
theorem monomialBasisOf_of_field_extension {μ : YoungDiagram}
    {I : Ideal (MvPolynomial (Fin 2) E)} {J : Ideal (MvPolynomial (Fin 2) F)}
    (hm : I.map (MvPolynomial.map (algebraMap E F)) = J) (hJ : MonomialBasisOf μ J) : MonomialBasisOf μ I := by
  let U := MvPolynomial (Fin 2) E ⧸ I
  let V := MvPolynomial (Fin 2) F ⧸ J
  let f := (polynomialQuotientSpecialize hm).toLinearMap
  let h := isBaseChange_polynomialQuotientSpecialize hm
  let : Module.Finite F V := Module.Finite.of_basis hJ.basis
  let : Module.Finite F (F ⊗[E] U) := Module.Finite.equiv (polynomialQuotientBaseChange hm).symm.toLinearEquiv
  let : Module.Finite E U := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat F
  let b := Module.finBasis E U
  have hd : Fintype.card (Cell μ) = Module.finrank E U := by
    rw [← Module.finrank_eq_card_basis hJ.basis, Module.finrank_eq_card_basis (h.basis b), Fintype.card_fin]
  let v (c : Cell μ) : U := Ideal.Quotient.mk I (cellMono c.val)
  have he : f ∘ v = fun c : Cell μ => Ideal.Quotient.mk J (cellMono c.val) := by
    funext c
    change Ideal.Quotient.mk J (MvPolynomial.map (algebraMap E F) (cellMono c.val)) = _
    simp [cellMono]
  have hli : LinearIndependent E v := by
    have hi := hJ.1.restrict_scalars' E
    rw [← he] at hi
    exact hi.of_comp
  exact ⟨hli, hli.span_eq_top_of_card_eq_finrank' hd⟩

variable [Algebra ℂ E] [Algebra ℂ F] [IsScalarTower ℂ E F]

/-- If the ideal of a Hilbert-chart point descends to a subfield, its chart
coordinates descend as well. The descended ideal has the same monomial
basis, so the representing equivalence recovers the unique chart point. -/
theorem exists_chartPoint_of_field_extension {μ : YoungDiagram}
    (p : ChartRing μ →ₐ[ℂ] F) (I : Ideal (MvPolynomial (Fin 2) E))
    (hI : I.map (MvPolynomial.map (algebraMap E F)) = (chartFamilyEquiv μ p).val) :
    ∃ q : ChartRing μ →ₐ[ℂ] E, (IsScalarTower.toAlgHom ℂ E F).comp q = p := by
  let t := IsScalarTower.toAlgHom ℂ E F
  let e := chartFamilyEquiv (R := E) μ
  let q := e.symm ⟨I, monomialBasisOf_of_field_extension hI (chartFamilyEquiv μ p).property⟩
  refine ⟨q, (chartFamilyEquiv μ).injective (Subtype.ext ?_)⟩
  rw [chartFamilyEquiv_comp t q]
  change (e (e.symm _)).val.map _ = _
  rw [e.apply_symm_apply]
  exact hI

/-- If the parameters of a stratum point are defined over a subfield,
all three Hilbert-chart points it produces are defined over that same
subfield. The assertion applies for any field extension, including points
over function fields, and preserves the original three chart shapes. -/
theorem exists_cycleChartPoints_of_field_extension {k : ℕ} (μ ν ρ : Fin k → YoungDiagram)
    (q : CycleStratumChartRing μ ν ρ →ₐ[ℂ] E) {α β γ : YoungDiagram}
    (p₁ : ChartRing α →ₐ[ℂ] F) (p₂ : ChartRing β →ₐ[ℂ] F) (p : ChartRing γ →ₐ[ℂ] F)
    (h : cycleStratumFamilyIdeals μ ν ρ ((IsScalarTower.toAlgHom ℂ E F).comp q) =
      ((chartFamilyEquiv α p₁).val, (chartFamilyEquiv β p₂).val, (chartFamilyEquiv γ p).val)) :
    ∃ (q₁ : ChartRing α →ₐ[ℂ] E) (q₂ : ChartRing β →ₐ[ℂ] E) (q₃ : ChartRing γ →ₐ[ℂ] E),
      (IsScalarTower.toAlgHom ℂ E F).comp q₁ = p₁ ∧ (IsScalarTower.toAlgHom ℂ E F).comp q₂ = p₂ ∧
      (IsScalarTower.toAlgHom ℂ E F).comp q₃ = p := by
  rw [cycleStratumFamilyIdeals_comp] at h
  obtain ⟨q₁,h₁⟩ := exists_chartPoint_of_field_extension p₁ _ (congrArg Prod.fst h)
  obtain ⟨q₂,h₂⟩ := exists_chartPoint_of_field_extension p₂ _ (congrArg (fun t => t.2.1) h)
  obtain ⟨q₃,h₃⟩ := exists_chartPoint_of_field_extension p _ (congrArg (fun t => t.2.2) h)
  exact ⟨q₁, q₂, q₃, h₁, h₂, h₃⟩

end
end UnionCorr.Isospectral
