import StanleyConj.HookRibbonFacetComparison
import StanleyConj.HookRibbonFiniteTransferCombined
import StanleyConj.HookRibbonPrefixMoment
import StanleyConj.HookRibbonRefinedHook

/-!
# Refined equivariant nonnegativity for every hook input

The proof has three steps.

1. Compare the ordinary circular and prefix intervals using the top
   count from `HookRibbonFacetComparison` and the two first moments.
   The parameter tests take place in one quotient of the polynomial ring.
2. Compare the filtered dimension with the standard monomials on the
   circular facets. This determines the initial ideal of the scheme
   fibre in all ranks.
3. Apply the interval formula to the K-polynomial and include the normal
   equations of the geometric chart. The resulting positivity is for
   the full equivariant Macdonald coefficient.

The count comparison follows *Exact prefix and circular counts*, §§1–7
(unpublished, `prefix_count.md` at `6ea539c`), with the finite parameter
argument of *Finite transfer for the circular initial ideal*, §§3 and 5
(unpublished, `hook-transfer/progress.md` at `b2dcc10`). The interval input is
`circularIntervals_holds` in `HookRibbonIntervalPartitions`. See
`HookRibbonRefinedHook` for the quantifiers on gradings and characters.
-/

namespace SymFun.HookRibbon.Circular

open Geo Finset FiniteTransfer

/-- **Filtered counts in every rank.** For each cutoff `n`, the sum of
`n.choose S.card` over prefix faces is bounded by the corresponding sum
over ordinary circular faces. A face contributes the number of monomials
of degree at most `n` with precisely that support.

The finite parameter argument matches each circular interval to a distinct
prefix interval with no larger lower endpoint size. The facet counts agree
by `prefixFacets_card_eq_circularFacets`. The identity `prefixFirstMoment`
and the circular upper bound therefore force equality of the two sizes
in every matched pair. -/
theorem prefixCountBound_holds (a b : ℕ) : PrefixCountBound a b :=
  prefixCountBound_of_count_moment
    (prefixFacets_card_eq_circularFacets a b).le (prefixFirstMoment a b).le

/-- **The chain initial ideal of the scheme fibre is squarefree.**
For every exponent vector, its monomial is standard exactly when its
support belongs to `matrixFaces a b`, the ordinary circular complex in
physical matrix coordinates. Facet power exclusion makes every monomial
on a face standard. The filtered dimension bound rules out any further
standard monomial, including one with repeated variables. -/
theorem chainOrder_squarefreeInitial_holds (a b : ℕ) :
    SquarefreeInitial (chainOrder (a+b+1)) (Pivot.fibreIdeal a b) (matrixFaces a b) :=
  chainOrder_squarefreeInitial_iff_hilbert.mpr
    ⟨(prefixCountBound_holds a b).hilbert,excludeFacetPowers_holds a b⟩

/-- The chain order witnesses the initial ideal required by the geometric
character formula. The ideal is the scheme fibre at both pivots zero.
The proof includes zero ranks, even though the character reduction uses
only the case of two positive ranks. -/
theorem pivotSquarefreeInitial_holds (a b : ℕ) : PivotSquarefreeInitial a b :=
  ⟨chainOrder _,chainOrder_squarefreeInitial_holds a b⟩

/-- **Equal filtered Hilbert functions.** For all `a,b,n`, the prefix
and ordinary circular faces count the same number of monomials through
degree `n`, including the constant monomial. The prefix computation and
the chain initial ideal compute the dimension of the same filtered
quotient. This compares counts without identifying the two face sets. -/
theorem prefix_circular_count_eq (a b n : ℕ) :
    ∑ S ∈ prefixFaces a b, n.choose S.card = ∑ S ∈ circularFaces a b, n.choose S.card := by
  rw [← filteredHilbert_fibreIdeal,filteredHilbert_matrixFaces
    (chainOrder_squarefreeInitial_holds a b),matrixFaces_sum]

end SymFun.HookRibbon.Circular

namespace SymFun.HookRibbon.Characters

open Circular Geo UnionCorr UnionCorr.StairTC

/-- **Refined equivariant nonnegativity for every hook input.** Take
`ν = (1+r,1^l)` and any diagrams `μ, lam`. Off Schur support the coefficient
is zero. At multiplicity one a smooth grading gives independent normal
equations. At higher multiplicity one grading realizes the matrix formula
in every chamber. In both supported cases the normal characters may be
oriented separately. After a common sign and Laurent monomial are removed,
the nonzero coefficient is mixed of order `2 * lam.size`.

The chain initial ideal and the ordinary interval partition discharge
both inputs of `refinedHookNonnegativity_of_initial`. The remaining
admitted dependencies are the Horn and Haiman inputs to the support and
smooth cases and nested-pair irreducibility in the geometric chart.
See `notes/hook_family/refined_equivariant.md` for the dependency list. -/
theorem refinedHookNonnegativity_holds (μ lam : YoungDiagram) (r l : ℕ) :
    RefinedHookNonnegativity μ lam r l :=
  refinedHookNonnegativity_of_initial (fun a b _ _ => pivotSquarefreeInitial_holds a b)
    (fun a b _ _ => circularIntervals_holds a b) μ lam r l

/-- **Independent weighted variables at multiplicity greater than one.**
The residual ranks subtract the skew edge counts from the arm and leg.
The same geometric grading works for every embedding of the variables
`q,s,u,Lᵢ,Wᵢ`, every pair of natural matrix degrees `kA,kB`, and every
list of oriented normal characters. The physical variables map to
`q` and `s * u^(kA+kB)`. The positive expansion uses differences in
these independent chamber variables.

This applies the matrix case directly. Its only admitted input is
nested-pair irreducibility in charts. -/
theorem weightedHookNonnegativity {μ lam : YoungDiagram} {r l a b : ℕ}
    (hc : 1 < _root_.lrCoeff μ (hookShape r l) lam)
    (ha : a = r - skewHEdges μ lam) (hb : b = l - skewVEdges μ lam) :
    ∃ (B : TangentCoordinates μ (hookShape r l) lam)
      (v : YCoord (a+b+1) → TBasis →₀ ℤ)
      (D : ConeGrading B (GermBasis (a+b+1) (NormalIndex μ lam r l))),
      GermGrading a b v (normalList μ lam r l) D ∧
      ∀ (σ : Type) [Fintype σ] (x : Dilation.Var (a+b+1) ↪ σ)
        (kA kB : ℕ) (w : NormalIndex μ lam r l → σ → ℤ),
        (∀ i, Oriented (w i)) →
          PositiveNormalization lam.size (torusCoefficient D (weightedPlaneMap x (kA+kB))
            ((weightedChamber x kA kB).germMap w)) := by
  obtain ⟨B,v,D,hg,hpos⟩ := matrixHookCharacters_of_initial hc ha hb
    (pivotSquarefreeInitial_holds a b) (circularIntervals_holds a b)
  refine ⟨B,v,D,hg,?_⟩
  intro σ _ x kA kB w hw
  exact (hpos σ (weightedChamber x kA kB) w).2 hw (weightedPlaneMap x (kA+kB))
    (axisExponent (x (some .q))) (axisExponent (x (some .t)) + (kA+kB) • axisExponent (x none))
    (by rw [weightedPlaneMap_q,laurent_axisExponent])
    (by rw [weightedPlaneMap_t,laurent_add,laurent_nsmul,laurent_axisExponent,laurent_axisExponent])

end SymFun.HookRibbon.Characters
