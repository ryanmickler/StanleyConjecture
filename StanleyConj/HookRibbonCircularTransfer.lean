import StanleyConj.HookRibbonCircularTransferBasis
import StanleyConj.HookRibbonFiniteTransferParameters
import StanleyConj.HookRibbonInitialCutoff
import StanleyConj.HookRibbonInitialRectangleDiagonal
import StanleyConj.HookRibbonIntervalPartitions

/-!
# Circular inputs to the parameter tests on the two-pivot fibre

We apply the transfer of Codex, *Finite transfer for the circular initial ideal*,
unpublished `hook-transfer/progress.md` at `b2dcc10`, §§3 and 5. The leading
inclusion uses the facet exclusion `excludeFacetPowers_holds` for the reduced
ideal and the inclusion of the scheme ideal in it. The special fibre basis uses
the ordinary circular shelling of GPT Astra 6.3, *Integral mixed differences for
every hook by a shelling of the circular complex*, unpublished
`mixed_hook_tours.md` at `6a9e64d`, §7, Theorem 8, proved in
`circularShelling_holds`.

Both orders use matrix coordinates. The Hall comparison measures
the restriction sizes in the original sites. The bijection
`siteEquiv` identifies the two sets of variables without changing
these sizes.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.FiniteTransfer

open Finset Geo MvPolynomial Shelling

variable {a b m : ℕ} {F : Fin m → Finset (Site (a+b+1))}

/-- In every rank the chain leading term of a nonzero relation in
the two-pivot scheme fibre has support outside the circular complex.
In particular the circular face monomials are standard in this order. -/
theorem circular_leading (a b : ℕ) (f) (hf : f ∈ Pivot.fibreIdeal a b) (h0 : f ≠ 0) :
    ((chainOrder (a+b+1)).degree f).support ∉ matrixFaces a b :=
  upper_of_excludeFacetPowers (excludeFacetPowers_holds a b) f (pivotFibre_le_Zideal a b hf) h0

/-- Each circular restriction has size at most the common facet size.
This bound converts a cutoff on parameter powers to a total degree cutoff. -/
theorem circular_restriction_le (hf : univ.image F = circularFacets a b) (i : Fin m) :
    (restriction F i).card ≤ facetSize a b :=
  (card_le_card (restriction_subset F i)).trans_eq (card_facet
    (show F i ∈ circularFacets a b from hf ▸ mem_image_of_mem _ (mem_univ i)))

/-- The circular special fibre basis in matrix coordinates for any
shelling of the ordinary circular facets. Its shifts are the sizes
of the restriction sets in the original site coordinates. -/
theorem circular_productBasis (K : Type) [Field K] [Infinite K]
    (hf : univ.image F = circularFacets a b) (hs : IsShelling F) (n : ℕ) :
    ProductBasis K (matrixFaces a b) (facetSize a b) n
      (fun i => siteExponent (restriction F i)) (fun i => (restriction F i).card) := by
  have hsize (i : Fin m) : ((F i).map siteEquiv.toEmbedding).card = facetSize a b := by
    rw [card_map]
    exact card_facet (show F i ∈ circularFacets a b from hf ▸ mem_image_of_mem _ (mem_univ i))
  have h := ProductBasis.of_shelling K (hs.map siteEquiv.toEmbedding) hsize n
  simp only [faces_map_equiv,faces_eq_circularFaces hf,restriction_map,card_map] at h
  exact h

/-- **All ranks, all total degree cutoffs.** One Boolean partition
realized by the circular shelling supplies the size and basis inputs
to the parameter tests. For a parameter cutoff `n`, specialize the last
conclusion at `n + facetSize a b` and use `circular_leading` for the
order test. -/
theorem circular_parameter_inputs (a b : ℕ) :
    ∃ (m : ℕ) (F D : Fin m → Finset (Site (a+b+1))),
      univ.image F = circularFacets a b ∧ BooleanIntervals D F ∧
      (∀ i, (D i).card ≤ facetSize a b) ∧
      ∀ N, ProductBasis ℂ (matrixFaces a b) (facetSize a b) N
        (fun i => siteExponent (D i)) (fun i => (D i).card) := by
  obtain ⟨m,F,hf,hs⟩ := circularShelling_holds a b
  exact ⟨m,F,restriction F,hf,hs.intervals,circular_restriction_le hf,
    circular_productBasis ℂ hf hs⟩

/-- The circular linear independence test in the actual scheme quotient.
At parameter cutoff `n` we apply the basis through degree `n + facetSize a b`.
The conclusion is generic in the parameter matrix, so a further generic
condition on the same matrix may be imposed. -/
theorem circular_independent (hf : univ.image F = circularFacets a b)
    (hs : IsShelling F) (n : ℕ) :
    Generically (fun A : Matrix (Fin (facetSize a b)) (NCoord (a+b+1)) ℂ =>
      LinearIndependent ℂ (fun z : Fin m × ↥(fullPowers (facetSize a b) n) =>
        action (Ideal.Quotient.mkₐ ℂ (Pivot.fibreIdeal a b)) A z.2.val
          (Ideal.Quotient.mk (Pivot.fibreIdeal a b)
            (monomial (siteExponent (restriction F z.1)) 1)))) := by
  refine (circular_productBasis ℂ hf hs (n + facetSize a b)).independent
    (Ideal.Quotient.mkₐ ℂ (Pivot.fibreIdeal a b)) (chainOrder_degreeFirst _)
    (fun i => (siteExponent_degree _).le) (circular_restriction_le hf) ?_
    (fullPowers (facetSize a b) n) (fun _ hz => (mem_exactSupportBall.mp hz).1)
  exact fun f h h0 _ => circular_leading a b f (Ideal.Quotient.eq_zero_iff_mem.mp h) h0

end SymFun.HookRibbon.Circular.FiniteTransfer
