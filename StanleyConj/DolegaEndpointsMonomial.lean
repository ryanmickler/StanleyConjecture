import StanleyConj.DolegaEndpointsDiagonal
import StanleyConj.DolegaEndpointsTransport
import StanleyConj.UnionRelativeKernel

/-!
# The component of a fixed allocation at the origin

At the origin the ordered cover of each block in (3) of
`notes/macdonald_cumulants/schur_positivity.md` becomes the ordered fibre over the monomial ideal of
the merged diagram. This file proves it for the equations of the moving diagrams, including blocks
without labels. The trace on the component of a fixed allocation is then the trace of the tensor
product of the actions on these fibres.
-/

namespace Dolega.Moving
noncomputable section
open Classical Equiv MvPolynomial Endpoints Refinement UnionCorr UnionCorr.Isospectral
open scoped TensorProduct

variable {d : ℕ}

/-- A proper ideal of the polynomial ring without variables is zero. -/
theorem empty_ideal {L : Type} [IsEmpty L] {I : Ideal (Plane ℂ L)} (h : I ≠ ⊤) : I = ⊥ := by
  apply bot_unique
  intro p hp
  obtain ⟨c, rfl⟩ := (isEmptyAlgEquiv ℂ (L × Fin 2)).symm.surjective p
  rw [isEmptyAlgEquiv_symm_apply] at hp ⊢
  by_cases hc : c = 0
  · simp [hc]
  · exact False.elim (h (Ideal.eq_top_of_isUnit_mem I hp ((isUnit_iff_ne_zero.mpr hc).map C)))

/-- If the point of a chart at the origin is the monomial ideal of its diagram, the ideal of the
ordered cover at the origin is that of the ordered fibre over the monomial ideal. -/
theorem specialize_chart {L : Type} [e : Fintype L] (A : Chart (Base d) L)
    (ha : (aeval (0 : Fin d → ℂ)).comp A.point = monomialChartPoint A.shape) :
    A.ideal.map (MvPolynomial.map (originMap (Fin d))) =
      orderedSpectrumFibreIdeal A.shape L (monomialChartPoint A.shape) := by
  rw [Chart.ideal, Subsingleton.elim (Fintype.ofFinite L) e]
  split
  · change (orderedSpectrumFibreIdeal A.shape L A.point).map
      (MvPolynomial.map (aeval (R := ℂ) (0 : Fin d → ℂ)).toRingHom) = _
    rw [map_orderedSpectrumFibreIdeal, ha]
  · next h =>
    have : IsEmpty L := not_nonempty_iff.mp h
    rw [Ideal.map_bot]
    symm
    apply empty_ideal
    apply orderedSpectrumFibreIdeal_ne_top_of_card
    exact (Nat.card_eq_fintype_card.symm.trans A.size).trans (Fintype.card_coe A.shape.cells).symm

variable (lam : Fin (d + 1) → YoungDiagram) (φ : QQt →+* ℂ)
    (π : Setoid (Fin (d + 1))) (a : Allocation (input lam) π)

/-- The ideals of the ordered fibres over the monomial ideals of the merged diagrams, on the labels
of each block. -/
abbrev originBlocks : Blocks ℂ a.val := fun B =>
  orderedSpectrumFibreIdeal (Rows.rowSum lam (members π B)) _
    (monomialChartPoint (Rows.rowSum lam (members π B)))

/-- At the origin the ideal of an allocation is the ideal of the tensor product of these fibres. -/
theorem chartIdeals_origin :
    (chartIdeals (families lam π) a).map (MvPolynomial.map (originMap (Fin d))) =
      tensorIdeal (originBlocks lam π a) := by
  unfold chartIdeals tensorIdeals
  rw [map_tensorIdeal]
  apply congrArg (tensorIdeal (b := a.val))
  funext B
  exact specialize_chart (families lam π a B) (Rows.chartMap_origin lam (members π B))

variable {k : Perm (Label lam)} (hk : Fixes a k)

/-- The joint action of the scaling and k on the fibre of one block. -/
def factorAction (B : Quotient π) :
    BlockRing (originBlocks lam π a) B ≃ₐ[ℂ] BlockRing (originBlocks lam π a) B :=
  orderedMonomialFibreAction (Rows.rowSum lam (members π B)) (plane φ) (hk.perm B)

/-- The trace of the diagonal part for a fixed allocation is the trace of the tensor product of the
actions on the fibres of the blocks. -/
theorem trace_block_eq_tensor (h : DisjointCharts lam) :
    LinearMap.trace ℂ _
      ((rowScaling lam φ).block (weights_injective φ) (presents lam h π) k a) =
      LinearMap.trace ℂ _
        (PiTensorProduct.map fun B => (factorAction lam φ π a hk B).toLinearMap) := by
  refine trace_as_tensor (originBlocks lam π a) (chartIdeals_origin lam π a) _
    ![φ macQ, φ macT] k hk
    ((rowScaling lam φ).block_fixed (weights_injective φ) (presents lam h π) hk)
    (factorAction lam φ π a hk) ?_
  rintro B ⟨l, j⟩
  have e : (plane φ j : ℂ) = ![φ macQ, φ macT] j := by fin_cases j <;> rfl
  change orderedMonomialFibreAction (Rows.rowSum lam (members π B)) (plane φ) (hk.perm B)
    (Ideal.Quotient.mk _ (X (l, j))) = _
  rw [orderedMonomialFibreAction_X, e]
  rfl

end
end Dolega.Moving
