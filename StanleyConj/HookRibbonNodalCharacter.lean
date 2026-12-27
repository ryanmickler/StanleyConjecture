import StanleyConj.HookRibbonNodalWindow
import StanleyConj.HookRibbonConeIntrinsic

/-!
# Physical restriction of the union cone for hooks

We evaluate the all-rank chart comparison of `HookRibbonNodalWindow`
in the conventions of `HookRibbonGeometricCharacter` and
`HookRibbonEquivariantCoefficient`. The comparison is made for the
scheme tangent cone. It retains independent scalar degree. Only the
further replacement of its residual factor by the circular matrix
character requires a compatible chamber and the pivot fibre equality.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open Geo UnionCorr UnionCorr.Window UnionCorr.StairTC MvPolynomial Characters Circular

variable {ν lam : YoungDiagram} {r l a b : ℕ}
  {A : TangentCoordinates ν (hookShape r l) lam} {L σ : Type} [Fintype σ]

/-- Counting all weights in the chart comparison determines the number
of normal equations. The formula also holds with an empty residual
rank on either side. -/
theorem normal_card (A : TangentCoordinates ν (hookShape r l) lam)
    (hle : ν ≤ lam) (hs : lam.size = ν.size + (hookShape r l).size)
    (hh : r = a + skewHEdges ν lam) (hv : l = b + skewVEdges ν lam)
    (hsq : NoSquare ν lam) :
    ((hookNormalWts r l ν lam).map addDeg).card + ((a+b+1)^2+1) = 2*lam.size := by
  obtain ⟨⟨src⟩, ⟨tgt⟩⟩ := endpoint_orders hle hs hh hv hsq
  have hF : ∃ F : Fin (2 * ν.size + (hookShape r l).size) → TBasis →₀ ℤ,
      (∑ j, UnionCorr.ex (F j)) = tanChar ν + (1 - (1 - UnionCorr.ex (wt2 1 0)) *
        (1 - UnionCorr.ex (wt2 0 1)) * qChar ν.cells) * conj (qChar (skewCells ν lam)) := by
    by_cases h0 : (0, 0) ∈ ν.cells
    · obtain ⟨F, _, _, _, hch, _⟩ := WGA.lowFormsA _ _ _ hle h0 hs
      exact ⟨F, hch⟩
    · have hem : ν = ⊥ := by
        apply YoungDiagram.ext
        rw [YoungDiagram.cells_bot, Finset.eq_empty_iff_forall_notMem]
        rintro ⟨i, j⟩ hc
        exact h0 (ν.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hc)
      subst ν
      obtain ⟨F, _, _, hch, _⟩ := WGA.Empty.windowGermTCwAt_empty _ _ hs
      exact ⟨F, hch⟩
  obtain ⟨F, hch⟩ := hF
  have he := weight_balance hle hh hv hsq src tgt F hch
  rw [← A.weights_eq_vtWts] at he
  have hc := congrArg Multiset.card he
  have hw := Fintype.card_congr (skewOrder hle hs)
  rw [Fintype.card_fin] at hw
  have hp := Nat.pow_le_pow_left (show a+b+1 ≤ r+l+1 by omega) 2
  simp only [refinedWeights, Multiset.card_add, Multiset.card_map, Finset.card_val,
    Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hw,
    ambient_card A hs, matrix_coord_card, size_hookShape, ← pow_two] at hc
  rw [size_hookShape] at hs
  rw [Multiset.card_map]
  omega

variable (D : ConeGrading A L) (hW : WGA.WindowGermTCwAt ν (hookShape r l) lam)
  (hle : ν ≤ lam) (hs : lam.size = ν.size + (hookShape r l).size)
  (hh : r = a + skewHEdges ν lam) (hv : l = b + skewVEdges ν lam)
  (hsq : NoSquare ν lam) (src : Fin (a + b + 1) ≃ SourceEnd ν lam)
  (tgt : Fin (a + b + 1) ≃ TargetEnd ν lam)

include hW hle hs in
/-- Restrict any given cone grading to the physical plane and scalar
dilation. This is an integral equality before Laurent evaluation.
It applies in particular to the canonical grading `A.planeGrading`. -/
theorem physical_kPush :
    kPush D.physical D.weight A.coneIdeal = altSumM ((hookNormalWts r l ν lam).map addDeg)
      (rankBlockData hh hv hsq src tgt).kResidual := by
  rw [← D.physical_kPoly]
  exact union_kPoly A hW hle hs hh hv hsq src tgt

variable (u : (TBasis →₀ ℤ) →+ (σ → ℤ))

include hW hle hs in
/-- The K-character of the union after any substitution in the two
physical directions and the cone dilation. Evaluation is allowed to
annihilate weights. The residual factor is still the tangent cone. -/
theorem restrictedCoefficient_eq :
    restrictedCoefficient D (u.comp D.physical) =
      (((hookNormalWts r l ν lam).map addDeg).map fun γ => 1 - laurent (u γ)).prod *
        evaluate u (rankBlockData hh hv hsq src tgt).kResidual := by
  have hw : (fun i => D.physical (D.weight i)) = A.weight := funext D.restrict_weight
  rw [restrictedCoefficient_regrade D D.physical u (by rw [hw]; exact isPositive_of_deg _ A.degree)
    hs, hw, union_kPoly A hW hle hs hh hv hsq src tgt, evaluate_altSumM _ _ _
      (rankBlockData hh hv hsq src tgt).finite]

include hW hle hs in
/-- The same comparison for the refined coefficient, including the
signed monomial in Claim K and an arbitrary map of its plane field. -/
theorem torusCoefficient_eq_residual (φ : QQt →+* Rat σ) :
    torusCoefficient D φ (u.comp D.physical) =
      φ (macClaimKFactor ν (hookShape r l) lam) *
        ((((hookNormalWts r l ν lam).map addDeg).map fun γ => 1 - laurent (u γ)).prod *
          evaluate u (rankBlockData hh hv hsq src tgt).kResidual) := by
  rw [torusCoefficient_eq, restrictedCoefficient_eq D hW hle hs hh hv hsq src tgt u]

include hW hle hs in
/-- In a compatible chamber one can replace the residual tangent
cone by the circular matrix character. The matching hypothesis tests
both pivots as well as all matrix entries. The pivot fibre equality
implies the other regularity input in this comparison. -/
theorem restrictedCoefficient_eq_matrixK (c : Chamber σ (a+b+1))
    (hc : ∀ i, laurent (u (addDeg ((rankBlockData hh hv hsq src tgt).residual i))) =
      matrixCharacter (c.values .q / c.values .t) (nodeXU c.values) (nodeYU c.values) (wY a b i))
    (hZ : PivotFibre a b) :
    restrictedCoefficient D (u.comp D.physical) =
      (((hookNormalWts r l ν lam).map addDeg).map fun γ => 1 - laurent (u γ)).prod *
        matrixK a b c := by
  let R := rankBlockData hh hv hsq src tgt
  rw [restrictedCoefficient_eq D hW hle hs hh hv hsq src tgt u]
  exact congrArg (_ * ·) (evaluate_tangentCone_Y_of_weights (refineW TBasis.deg R.residual) u c
    (isPositive_of_deg _ (refineW_deg _ R.residual_deg)) R.homogeneous hc
    (vRegular_of_pivotFibre hZ) hZ)

include hW hle hs in
/-- Refined positivity along physical restrictions with a compatible
chamber and oriented normals. A squarefree pivot initial ideal and
a facet interval partition are the remaining circular inputs. No
product presentation or dimension hypothesis is required. -/
theorem torusCoefficient_positive (ι : Fin 2 ↪ σ) (c : Chamber σ (a+b+1))
    (hc : ∀ i, laurent (u (addDeg ((rankBlockData hh hv hsq src tgt).residual i))) =
      matrixCharacter (c.values .q / c.values .t) (nodeXU c.values) (nodeYU c.values) (wY a b i))
    (ho : ∀ γ ∈ (hookNormalWts r l ν lam).map addDeg, Oriented (u γ))
    (hi : PivotSquarefreeInitial a b) (hp : FacetIntervals (circularFacets a b)) :
    PositiveNormalization lam.size (torusCoefficient D (Characters.planeMap ι) (u.comp D.physical)) := by
  obtain ⟨hZ, hI⟩ := pivotSquarefreeInitial_iff.mp hi
  apply PositiveNormalization.independent _ ι
  rw [restrictedCoefficient_eq_matrixK D hW hle hs hh hv hsq src tgt u c hc hZ]
  exact matrixK_positive_of_oriented u _ c hI hp ho (normal_card A hle hs hh hv hsq)

end SymFun.HookRibbon.Nodal
