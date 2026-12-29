import StanleyConj.DolegaEndpointsMonomial
import StanleyConj.DolegaEndpointsTensorTrace

/-!
# The trace on a fixed allocation as a product over the blocks

This file proves that the trace on the component of a fixed allocation of (3) in
`notes/macdonald_cumulants/schur_positivity.md` at the origin is the product of the characters of
the fibres of its blocks. The character of the whole fibre then follows from the count of
allocations.
-/

namespace Dolega.Moving
noncomputable section
open Classical Equiv Endpoints Refinement UnionCorr.Isospectral

/-- The trace of the diagonal part for a fixed allocation is the product of the characters of the
fibres of its blocks. -/
theorem blockComparison_holds (φ : QQt →+* ℂ) : BlockComparison φ := by
  intro d lam h π k a hk
  have hf (i) : FiniteDimensional ℂ (BlockRing (originBlocks lam π a) i) :=
    orderedSpectrumFibre_finite (monomialChartPoint (Rows.rowSum lam (members π i)))
  exact (trace_block_eq_tensor lam φ π a hk h).trans
    (trace_piTensorProduct (A := BlockRing (originBlocks lam π a))
      (fun i => (factorAction lam φ π a hk i).toLinearMap))

/-- The count of allocations gives the character of the fibre at the origin. -/
theorem originComparison_of_allocationCounting {φ : QQt →+* ℂ} (hc : AllocationCounting φ) :
    OriginComparison φ := by
  intro d lam h π
  exact funext fun g => (jointTrace_eq_fixedTrace lam φ h π g).trans
    (fixedComparison_of_blocks (blockComparison_holds φ) hc d lam h π g)

/-- The count of allocations gives the traces required by `ReferenceTraces`. -/
theorem referenceTraces_of_allocationCounting {φ : QQt →+* ℂ} (hc : AllocationCounting φ) :
    ReferenceTraces φ :=
  referenceTraces_of_originComparison (originComparison_of_allocationCounting hc)

end
end Dolega.Moving
