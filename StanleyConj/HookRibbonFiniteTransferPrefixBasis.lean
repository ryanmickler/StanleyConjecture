import StanleyConj.HookRibbonFiniteTransferPrefixShelling
import StanleyConj.HookRibbonFiniteTransferParameters
import StanleyConj.HookRibbonCircularTransferBasis
import StanleyConj.HookRibbonInitialPrefixCount

/-!
# Prefix inputs to the finite transfer for every rank split

We apply the pure shelling parameter basis via
`ProductBasis.of_shelling` to the actual intervals of Codex,
`bdd_circular_heights.md` at `52e4bc7`, §4, (8)–(9). The leading
inclusion uses prefix straightening for the scheme ideal, with no
reducedness input.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.FiniteTransfer

open Geo Finset MvPolynomial Shelling

/-- **Prefix special fibre basis for all ranks.** At every cutoff the
products are indexed by the actual facet subtype, with the squarefree
prefix bottom monomial and its cardinality as the prescribed shift. -/
theorem prefix_productBasis (K : Type) [Field K] [Infinite K] (a b n : ℕ) :
    ProductBasis K (prefixFaces a b) (facetSize a b) n
      (fun j : prefixFacets a b => squarefreeExponent (prefixBottom a b j.val))
      (fun j : prefixFacets a b => (prefixBottom a b j.val).card) := by
  have h := (ProductBasis.of_shelling K (prefixList_shelling a b) prefixList_card n).reindex
    (prefixNumbering a b).symm
  simpa only [faces_prefixList,restriction_prefixList,Function.comp_def,prefixList,
    Equiv.apply_symm_apply] using h

/-- The prefix order with a fixed final tie order on the matrix coordinates. -/
def prefixOrder (p : ℕ) : MonomialOrder.{0,0} (NCoord p) :=
  prefixOrderWith (KrullAux.someMonomialOrder (NCoord p))

/-- The chosen prefix order respects the ordinary filtration. -/
theorem prefix_degreeFirst (p : ℕ) : DegreeFirst (prefixOrder p) :=
  prefixOrder_degreeFirst _

/-- **Prefix leading inclusion for the contracted fibre.** Every monomial
outside the prefix complex is the leading monomial of a nonzero relation
in the actual scheme ideal, for all ranks and all multiplicities. -/
theorem prefix_leading (a b : ℕ) (z : NCoord (a+b+1) →₀ ℕ)
    (hz : z.support ∉ prefixFaces a b) :
    ∃ f ∈ Pivot.fibreIdeal a b, f ≠ 0 ∧ (prefixOrder (a+b+1)).degree f = z :=
  exists_degree_of_not_prefixFace_fibre (KrullAux.someMonomialOrder _) hz

end SymFun.HookRibbon.Circular.FiniteTransfer
