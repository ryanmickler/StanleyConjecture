import StanleyConj.DolegaEndpoints
import StanleyConj.DolegaEndpointsTensor
import StanleyConj.DolegaRowsWeights

/-!
# The scaling of the ordered covers of the moving diagrams

This file constructs the scaling of the reference product for the moving diagrams (2) of
`notes/macdonald_cumulants/schur_positivity.md`. The equations of the ordered cover of each input
are preserved when the shifts and the coordinates x are multiplied by q and the coordinates y by t.
The resulting maps of the ordered covers combine to a map of their tensor product. The file also
states `Dolega.Moving.OriginComparison`, the character of the fibres at the origin, which
`StanleyConj.DolegaEndpointsComparison` proves.
-/

namespace Dolega.Moving
noncomputable section
open Classical MvPolynomial Refinement Endpoints UnionCorr UnionCorr.Isospectral
  UnionCorr.Window.AidealAux

variable {d : ℕ} (lam : Fin (d + 1) → YoungDiagram) (φ : QQt →+* ℂ)

/-- The scaling of the ring of shifts, which multiplies each shift by q. -/
def baseScale (d : ℕ) : Base d →ₐ[ℂ] Base d :=
  chartWeightScale (fun _ => dirWt .x) (planeTorusParameter (plane φ))

/-- The value of the scaling at a shift. -/
theorem baseScale_X (i : Fin d) : baseScale φ d (X i) = C (φ macQ) * X i := by
  simp [baseScale, chartWeightScale, chiU, dirWt, planeTorusParameter, plane]

/-- The weights of the coordinates x and y are q and t. -/
theorem plane_weight {L : Type} (v : L × Fin 2) :
    (chiU (orderedPlaneWeight v) (planeTorusParameter (plane φ)) : ℂ) =
      ![φ macQ, φ macT] v.2 := by
  obtain ⟨l, j⟩ := v
  fin_cases j <;> simp [orderedPlaneWeight, chiU, dirWt, planeTorusParameter, plane]

/-- The scaling preserves the equations of the ordered cover of one input. For an empty input the
ideal is zero. -/
theorem block_stable (i : Fin (d + 1)) :
    (reference lam i).ideal ≤ (reference lam i).ideal.comap
      (orderedFamilyScale _ (baseScale φ d) (planeTorusParameter (plane φ))) := by
  let := Fintype.ofFinite {l // input lam l = i}
  rw [Chart.ideal]
  split
  · exact orderedFamilyScale_preserves _ _ _ _ _
      (Rows.scale_chartMap lam {i} (planeTorusParameter (plane φ)))
  · exact bot_le

/-- The scaling of the ordered cover of one input. -/
def blockScale (i : Fin (d + 1)) :
    (Plane (Base d) {l // input lam l = i} ⧸ (reference lam i).ideal) →+*
      (Plane (Base d) {l // input lam l = i} ⧸ (reference lam i).ideal) :=
  (Ideal.quotientMapₐ _ (orderedFamilyScale _ (baseScale φ d)
    (planeTorusParameter (plane φ))) (block_stable lam φ i)).toRingHom

/-- On the coefficients it is the scaling of the ring of shifts. -/
theorem blockScale_C (i : Fin (d + 1)) (r : Base d) :
    blockScale lam φ i (Ideal.Quotient.mk _ (C r)) =
      Ideal.Quotient.mk _ (C (baseScale φ d r)) := by
  change Ideal.Quotient.mk _ (orderedFamilyScale _ (baseScale φ d)
    (planeTorusParameter (plane φ)) (C r)) = _
  rw [orderedFamilyScale_C]

/-- It multiplies the coordinates x by q and y by t. -/
theorem blockScale_X (i : Fin (d + 1)) (v : {l // input lam l = i} × Fin 2) :
    blockScale lam φ i (Ideal.Quotient.mk _ (X v)) =
      Ideal.Quotient.mk _ (C (C (![φ macQ, φ macT] v.2)) * X v) := by
  change Ideal.Quotient.mk _ (orderedFamilyScale _ (baseScale φ d)
    (planeTorusParameter (plane φ)) (X v)) = _
  rw [orderedFamilyScale_X, plane_weight, Algebra.smul_def]
  rfl

/-- The reference product of the moving diagrams has a scaling, for all shapes and every embedding
φ. Inputs may be empty. -/
theorem referenceScaling_nonempty : Nonempty (ReferenceScaling lam φ) :=
  reference_of_blocks (chartBlocks (reference lam)) ![φ macQ, φ macT] (baseScale φ d)
    (baseScale_X φ) (blockScale lam φ) (blockScale_C lam φ) (blockScale_X lam φ)

/-- A scaling of the reference product. -/
def rowScaling : ReferenceScaling lam φ := (referenceScaling_nonempty lam φ).some

open scoped Dolega.Slices Dolega.Endpoints

/-- The character of the fibres of (3) at the origin. For the scaling of the moving diagrams, the
joint trace with every permutation is `Dolega.originTrace`. It is proved in
`StanleyConj.DolegaEndpointsComparison`. -/
def OriginComparison : Prop :=
  ∀ (d : ℕ) (lam : Fin (d + 1) → YoungDiagram) (h : DisjointCharts lam) π,
    ((endpointActions lam φ h (rowScaling lam φ)).family π).jointTrace = originTrace lam φ π

/-- The character of the fibres at the origin gives the traces required by `ReferenceTraces`. -/
theorem referenceTraces_of_originComparison {φ : QQt →+* ℂ} (h : OriginComparison φ) :
    ReferenceTraces φ :=
  fun d lam hd => ⟨rowScaling lam φ, h d lam hd⟩

end
end Dolega.Moving
