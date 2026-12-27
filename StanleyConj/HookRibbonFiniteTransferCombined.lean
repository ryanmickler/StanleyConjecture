import StanleyConj.HookRibbonFiniteTransferConcrete
import StanleyConj.HookRibbonCircularTransfer

/-!
# Combining the two actual orders on the contracted scheme fibre

We combine the prefix construction with the circular inputs. The
parameter tests follow in every rank and at every parameter cutoff. The
disjoint intervals then need two numerical inequalities, one for the
facet counts and one for the first moment of the prefix intervals.
`HookRibbonNonnegativity` obtains them from
`prefixFacets_card_eq_circularFacets` and `prefixFirstMoment`.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.FiniteTransfer

open Geo Finset MvPolynomial

/-- **Unconditional parameter tests.** A single circular Boolean
partition works at every cutoff. For each cutoff one matrix of
parameters gives both independence and spanning in the actual
two-pivot scheme quotient. The matrix may depend on the cutoff. -/
theorem scheme_parameterTests (a b : ℕ) :
    ∃ (m : ℕ) (F D : Fin m → Finset (Site (a+b+1))),
      univ.image F = circularFacets a b ∧ Shelling.BooleanIntervals D F ∧
      ∀ n, ∃ A : Matrix (Fin (facetSize a b)) (NCoord (a+b+1)) ℂ,
        ParameterTests (a := a) (b := b) (prefixFacets a b)
          (fun S => (prefixBottom a b S).card) D n
          (action (Ideal.Quotient.mkₐ ℂ (Pivot.fibreIdeal a b)) A)
          (fun i => Ideal.Quotient.mk (Pivot.fibreIdeal a b) (monomial (siteExponent (D i)) 1))
          (fun S => Ideal.Quotient.mk (Pivot.fibreIdeal a b)
            (monomial (Shelling.squarefreeExponent (prefixBottom a b S)) 1)) := by
  obtain ⟨m,F,D,hf,hp,hs,hb⟩ := circular_parameter_inputs a b
  exact ⟨m,F,D,hf,hp,fun n =>
    concrete_parameterTests (circular_leading a b) (hb (n + facetSize a b)) hs⟩

variable {a b : ℕ}

/-- **Disjoint circular intervals from the two numerical bounds.**
Each actual prefix facet receives a circular facet and a lower end
of size equal to the prefix bottom size. -/
theorem prefix_intervals
    (hn : (prefixFacets a b).card ≤ (circularFacets a b).card)
    (hd : (2*a*b+a+b) * (prefixFacets a b).card ≤
      2 * ∑ S ∈ prefixFacets a b, (prefixBottom a b S).card) :
    ∃ R H : Finset (NCoord (a+b+1)) → Finset (Site (a+b+1)),
      (∀ S ∈ prefixFacets a b, H S ∈ circularFacets a b) ∧
      (∀ S ∈ prefixFacets a b, R S ⊆ H S) ∧
      (∀ S ∈ prefixFacets a b, (R S).card = (prefixBottom a b S).card) ∧
      (∀ S ∈ prefixFacets a b, ∀ T ∈ prefixFacets a b, S ≠ T →
        ¬ (R S ⊆ H T ∧ R T ⊆ H S)) := by
  obtain ⟨m,F,D,hf,hp,_,hb⟩ := circular_parameter_inputs a b
  exact concrete_intervals hf hp (circular_leading a b)
    (hb (prefixCutoff a b + facetSize a b)) hn hd

/-- The two numerical bounds suffice for the prefix comparison in
every degree without further geometric or shelling hypotheses. -/
theorem prefixCountBound_of_count_moment
    (hn : (prefixFacets a b).card ≤ (circularFacets a b).card)
    (hd : (2*a*b+a+b) * (prefixFacets a b).card ≤
      2 * ∑ S ∈ prefixFacets a b, (prefixBottom a b S).card) :
    PrefixCountBound a b := by
  obtain ⟨R,H,hH,hR,hc,he⟩ := prefix_intervals hn hd
  exact prefixCountBound_of_intervals R H hH hR (fun i hi => (hc i hi).le) he

/-- **Fixed chain order from count and first moment.** This uses the
facet exclusion `excludeFacetPowers_holds` and the prefix Hilbert
criterion for the scheme fibre. The two inequalities are hypotheses.
`chainOrder_squarefreeInitial_holds` has none. -/
theorem chainOrder_squarefreeInitial_of_count_moment
    (hn : (prefixFacets a b).card ≤ (circularFacets a b).card)
    (hd : (2*a*b+a+b) * (prefixFacets a b).card ≤
      2 * ∑ S ∈ prefixFacets a b, (prefixBottom a b S).card) :
    SquarefreeInitial (chainOrder (a+b+1)) (Pivot.fibreIdeal a b) (matrixFaces a b) :=
  chainOrder_squarefreeInitial_iff_hilbert.mpr
    ⟨(prefixCountBound_of_count_moment hn hd).hilbert,excludeFacetPowers_holds a b⟩

/-- The chain order witnesses the scheme initial ideal assertion from
the same count and prefix first moment inequalities. -/
theorem pivotSquarefreeInitial_of_count_moment
    (hn : (prefixFacets a b).card ≤ (circularFacets a b).card)
    (hd : (2*a*b+a+b) * (prefixFacets a b).card ≤
      2 * ∑ S ∈ prefixFacets a b, (prefixBottom a b S).card) :
    PivotSquarefreeInitial a b :=
  ⟨chainOrder (a+b+1),chainOrder_squarefreeInitial_of_count_moment hn hd⟩

end SymFun.HookRibbon.Circular.FiniteTransfer
