import StanleyConj.DolegaEndpointsRows
import StanleyConj.DolegaEndpointsEvaluation

/-!
# The sum over the allocations fixed by a permutation

This file defines the contribution of an allocation fixed by a permutation of the labels, which is
the product over the blocks of the characters of Haiman's fibres. It states that the sum of these
contributions is the average over bijections in `Dolega.originTrace`. The proof is in
`StanleyConj.DolegaEndpointsComparison`.
-/

namespace Dolega.Moving
noncomputable section
open Classical Equiv Endpoints Refinement UnionCorr.Isospectral

/-- The product over the blocks of the characters of the ordered fibres at the monomial ideals, for
an allocation fixed by k. -/
def fixedCharacter {d : ℕ} (lam : Fin (d + 1) → YoungDiagram) (φ : QQt →+* ℂ)
    (π : Setoid (Fin (d + 1))) {k : Perm (Label lam)}
    (a : Allocation (input lam) π) (hk : Fixes a k) : ℂ :=
  ∏ B : Quotient π, orderedMonomialFibreCharacter
    (Rows.rowSum lam (members π B)) (plane φ) (hk.perm B)

/-- The sum of these products over the allocations fixed by a permutation is `Dolega.originTrace`.
It is proved in `StanleyConj.DolegaEndpointsComparison`. -/
def AllocationCounting (φ : QQt →+* ℂ) : Prop :=
  ∀ (d : ℕ) (lam : Fin (d + 1) → YoungDiagram) (π : Setoid (Fin (d + 1)))
    (g : Perm (Fin (∑ i, (lam i).size))),
    let _ : Fintype (Allocation (input lam) π) := Fintype.ofFinite _
    let k := (labelEquiv lam).permCongr g
    (∑ a : Allocation (input lam) π, if hk : Fixes a k then fixedCharacter lam φ π a hk
      else 0) = originTrace lam φ π g

end
end Dolega.Moving
