import StanleyConj.HookRibbonEquivariantCoefficient
import StanleyConj.HookRibbonPivotInitial

/-!
# Positivity of the equivariant coefficient from the two-pivot initial ideal

For a cone with the graded matrix presentation, a squarefree initial
ideal of the scheme fibre and an interval partition suffice. The first
condition implies the scheme identity, both regularity assertions
and the usual initial ideal of the reduced circular complex.
The second condition requires no ordering of the intervals.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial Circular

variable {μ ν lam : YoungDiagram} {A : TangentCoordinates μ ν lam}
  {L G σ H E : Type} [Fintype σ] [Fintype H] [Fintype E] {a b : ℕ}

/-- **Refined equivariant Macdonald nonnegativity from intervals.**
Assume the graded matrix presentation, with the indicated linear
weights and count. The other two hypotheses are a squarefree initial
ideal for the contracted fibre and a partition of its faces into
Boolean intervals ending at facets. They are proved in all ranks as
`pivotSquarefreeInitial_holds` and `circularIntervals_holds`. The plane characters may be
any monomials given by a field map. The target includes the sign,
the smallest powers on all axes and the exact mixed difference order.
There is no extra hypothesis about regularity, reducedness,
the physical character formula or a shelling order. -/
theorem torusCoefficient_positive_of_intervals (D : ConeGrading A L)
    (π : (L →₀ ℤ) →+ (G →₀ ℤ)) (u : (G →₀ ℤ) →+ (σ → ℤ))
    (ρ : Wt (a+b+1) →+ (G →₀ ℤ)) (c : Chamber σ (a+b+1))
    (f : H → G →₀ ℤ) (v : E → G →₀ ℤ) (w : E → σ →₀ ℕ) (rev : E → Bool)
    (hπ : IsPositiveGrading (fun i => π (D.weight i)))
    (hf : IsPositiveGrading (Sum.elim (modelWeight a b ρ) f))
    (hp : GradedPresentation (fun i => π (D.weight i))
      (Sum.elim (Sum.elim (modelWeight a b ρ) f) v) A.coneIdeal
      (embeddedProduct H E (tangentConeIdeal (Yideal a b))))
    (hc : ∀ γ, laurent (u (ρ γ)) =
      matrixCharacter (c.values .q / c.values .t) (nodeXU c.values) (nodeYU c.values) γ)
    (hl : LinearWeights v u w rev) (hi : PivotSquarefreeInitial a b)
    (hF : FacetIntervals (circularFacets a b))
    (hw : ∀ i, w i ≠ 0) (hcard : Fintype.card E + ((a+b+1)^2+1) = 2*lam.size)
    (φ : QQt →+* Rat σ) (q t : σ → ℤ)
    (hq : φ macQ = laurent q) (ht : φ macT = laurent t) :
    PositiveNormalization lam.size (torusCoefficient D φ (u.comp π)) := by
  apply PositiveNormalization.torusCoefficient _ φ q t hq ht
  by_cases hs : lam.size = μ.size + ν.size
  · obtain ⟨hpiv, hz⟩ := pivotSquarefreeInitial_iff.mp hi
    rw [restrictedCoefficient_of_matrix_product D π u ρ c f v w rev hs hπ hf hp hc hl
      (vRegular_of_pivotFibre hpiv) hpiv]
    exact matrixK_linear_positive_of_intervals c hz hF w rev hw hcard
  · left
    simp [restrictedCoefficient, hs]

end SymFun.HookRibbon.Characters
