import StanleyConj.HookRibbonInitialPrefixHeight
import StanleyConj.HookRibbonInitialPrefixMixed
import StanleyConj.HookRibbonInitialHilbert

/-!
# An ordinary Hilbert bound from prefix straightening

Codex, `bdd_circular_heights.md` §§1–3 at 52e4bc7. We prove the upper
bound by every support satisfying (2), for the contracted scheme fibre
and in all ordinary degrees. This direction needs neither the
multigraded character (5) nor the reducedness of the fibre.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial

variable {a b : ℕ} {t : Bool} {d : NCoord (a+b+1) →₀ ℕ}

/-- Exceeding either full-square rank produces the prescribed leading
exponent of a nonzero polynomial in the fibre ideal. -/
theorem prefix_rank_violation (m : MonomialOrder.{0,0} (NCoord (a+b+1)))
    (h : lineRank a b true t < blockHeight t d.support (a+b+1) (a+b+1)) :
    ∃ f ∈ Pivot.fibreIdeal a b, f ≠ 0 ∧ (prefixOrderWith m).degree f = d := by
  obtain ⟨s,r,hs,hr,_,_,he⟩ := blockHeight_chain t d.support (a+b+1) (a+b+1)
  have hdiag := prefixMinor_diagonal m t hs hr
  exact exists_degree_of_le (prefixOrderWith m) (rankMinor_mem_fibre true t s r h)
    hdiag.2.ne_zero (hdiag.1.le.trans (entryExponent_le hs he))

/-- The outgoing source prefix and the incoming target prefix give
the same middle-index condition. This treats both row and column
bounds on U and V, including chains with arbitrary overlap. -/
theorem prefix_pair_violation (m : MonomialOrder.{0,0} (NCoord (a+b+1))) {n : ℕ}
    (h : n < blockHeight t d.support n (a+b+1) + blockHeight (!t) d.support (a+b+1) n) :
    ∃ f ∈ Pivot.fibreIdeal a b, f ≠ 0 ∧ (prefixOrderWith m).degree f = d := by
  obtain ⟨s,r,hs,hr,hsn,_,he⟩ := blockHeight_chain t d.support n (a+b+1)
  obtain ⟨u,v,hu,hv,_,hvn,hf⟩ := blockHeight_chain (!t) d.support (a+b+1) n
  obtain ⟨f,hf',hm,hd⟩ := prefix_mixed_initial_fibre m t hs hr hu hv hsn hvn h
  have hdiv := opposite_entryExponent_le (entryExponent_le hs he) (entryExponent_le hu hf)
  exact exists_degree_of_le (prefixOrderWith m) hf' hm.ne_zero (hd.le.trans hdiv)

/-- **All forbidden prefix supports lead in the fibre.** Every
monomial failing any inequality of (2) leads a nonzero fibre relation,
with arbitrary multiplicities and arbitrary final tie order. -/
theorem exists_degree_of_not_prefixFace_fibre (m : MonomialOrder.{0,0} (NCoord (a+b+1)))
    (h : d.support ∉ prefixFaces a b) :
    ∃ f ∈ Pivot.fibreIdeal a b, f ≠ 0 ∧ (prefixOrderWith m).degree f = d := by
  by_contra hn
  apply h
  apply mem_prefixFaces.mpr
  refine ⟨le_of_not_gt (fun hh => hn (prefix_rank_violation (t := false) m hh)),
    le_of_not_gt (fun hh => hn (prefix_rank_violation (t := true) m hh)),?_,?_⟩
  · intro n _ _
    rw [add_comm]
    exact le_of_not_gt fun hh => hn (prefix_pair_violation (t := true) m hh)
  · intro n _ _
    exact le_of_not_gt fun hh => hn (prefix_pair_violation (t := false) m hh)

/-- **Uniform filtered Hilbert bound.** For every rank split and
every cutoff, the scheme quotient has dimension at most the binomial
transform of the prefix supports. This includes all positive ranks. -/
theorem filteredHilbert_le_prefix (a b n : ℕ) :
    filteredHilbert ((Pivot.fibreIdeal a b).restrictScalars ℂ) n ≤
      ∑ S ∈ prefixFaces a b, n.choose S.card := by
  let m := KrullAux.someMonomialOrder (NCoord (a+b+1))
  rw [(prefixOrder_degreeFirst m).filteredHilbert_eq, ← card_faceBall]
  exact card_le_card (standardBall_subset_faceBall
    (fun _ hd => exists_degree_of_not_prefixFace_fibre m hd) n)

/-- The combinatorial comparison in the prefix argument: the cumulative
prefix count is bounded by the circular count. This concerns the two
support families and has no scheme hypotheses. Proved in all ranks as
`prefixCountBound_holds` in `HookRibbonNonnegativity`. -/
def PrefixCountBound (a b : ℕ) : Prop :=
  ∀ n : ℕ, ∑ S ∈ prefixFaces a b, n.choose S.card ≤
    ∑ S ∈ circularFaces a b, n.choose S.card

/-- A comparison valid in all degrees yields the Hilbert bound used
for the joint nonfaces in the chain order. -/
theorem PrefixCountBound.hilbert (h : PrefixCountBound a b) : FibreHilbertBound a b :=
  (filteredHilbert_le_prefix a b _).trans (h _)

/-- A direct consequence for the two-pivot ideal, with facet exclusion in
the chain order as a second hypothesis (`excludeFacetPowers_holds`). -/
theorem pivotSquarefreeInitial_of_prefixCount (h : PrefixCountBound a b)
    (hu : ExcludeFacetPowers a b) : PivotSquarefreeInitial a b :=
  pivotSquarefreeInitial_of_hilbert_bound h.hilbert hu

end SymFun.HookRibbon.Circular
