import StanleyConj.HookRibbonInitialCutoff

/-!
# Hilbert and degree tests for the two-pivot initial ideal

Codex, `bdd_circular_facets.md` §5 and `bdd_circular_chains.md` §6 (10),
at 52e4bc7. We use a lower bound on the cumulative Hilbert function of
the reduced complex instead of constructing lifts for powers of
individual facet products. The comparison at one finite cutoff takes
place inside the smaller fibre ideal.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial

variable {a b : ℕ}

/-- Degree input on the reduced complex. Along arbitrarily large
cutoffs its cumulative Hilbert function is at least the number of
facets times the dimension-`p²-1` binomial, with a fixed shift. -/
def CircularDegreeBound (a b : ℕ) : Prop :=
  FacetGrowth (filteredHilbert ((Zideal a b).restrictScalars ℂ))
    ((a+b+1)^2-1) (circularFacets a b).card

/-- Once the joint lower bound is known, the ordinary degree bound
rules out *every* forbidden facet power at once. A single such power
would remove a shifted top-dimensional family of standard monomials. -/
theorem CircularDegreeBound.exclude (hg : CircularDegreeBound a b)
    (hl : JointMinimalNonfaces a b) : ExcludeFacetPowers a b := by
  unfold CircularDegreeBound at hg
  rw [← matrixFaces_top_card] at hg
  intro S hS n hn f hf hf0 he
  have htop : S.map siteEquiv.toEmbedding ∈ matrixFaces a b :=
    mem_image.mpr ⟨S,mem_biUnion.mpr ⟨S,hS,mem_powerset.mpr (Subset.refl _)⟩,rfl⟩
  have hs : ((chainOrder (a+b+1)).degree f).support ⊆ S.map siteEquiv.toEmbedding := by
    rw [he, Finsupp.support_smul_eq hn.ne', siteExponent_support]
  refine hg.excludes (chainOrder_degreeFirst _) matrixFaces_card_le ?_ hs htop
    ((card_map _).trans (card_facet hS)) ?_
  · intro e he
    obtain ⟨g,hg,hg0,hd⟩ := lower_of_jointMinimalNonfaces hl e he
    exact ⟨g,pivotFibre_le_Zideal a b hg,hg0,hd⟩
  · intro e hle
    exact exists_degree_of_le (chainOrder _) hf hf0 hle

/-- The combination of a finite comparison and the degree input
implies the initial ideal assertion for the contracted fibre. -/
theorem pivotSquarefreeInitial_of_cutoff_degree (hc : FibreCutoff a b)
    (hg : CircularDegreeBound a b) : PivotSquarefreeInitial a b :=
  pivotSquarefreeInitial_of_line_bounds hc.joint (hg.exclude hc.joint)

/-- With the proposed initial ideal, the ordinary filtration counts
all monomials of each face support, including the constant monomial. -/
theorem filteredHilbert_matrixFaces {I : Ideal (MvPolynomial (NCoord (a+b+1)) ℂ)}
    (h : SquarefreeInitial (chainOrder (a+b+1)) I (matrixFaces a b)) (n : ℕ) :
    filteredHilbert (I.restrictScalars ℂ) n = ∑ S ∈ matrixFaces a b, n.choose S.card := by
  rw [(chainOrder_degreeFirst _).filteredHilbert_eq, ← card_faceBall]
  apply congrArg Finset.card
  apply Finset.ext
  intro d
  rw [mem_standardBall, faceBall, mem_filter, mem_degreeBall]
  exact and_congr_right fun _ => ((not_congr (h d)).symm.trans not_not)

/-- The upper comparison at the single cutoff is necessary. -/
theorem fibreHilbertBound_of_squarefreeInitial
    (h : SquarefreeInitial (chainOrder (a+b+1)) (Pivot.fibreIdeal a b) (matrixFaces a b)) :
    FibreHilbertBound a b := by
  unfold FibreHilbertBound
  rw [filteredHilbert_matrixFaces h, matrixFaces_sum]

/-- The proposed initial ideal gives the degree lower bound with
zero shift. The identification with the reduced ideal is a consequence. -/
theorem circularDegreeBound_of_squarefreeInitial
    (h : SquarefreeInitial (chainOrder (a+b+1)) (Pivot.fibreIdeal a b) (matrixFaces a b)) :
    CircularDegreeBound a b := by
  have he := pivotFibre_iff_isRadical.mpr h.isRadical
  change Pivot.fibreIdeal a b = Zideal a b at he
  rw [he] at h
  unfold CircularDegreeBound
  rw [← matrixFaces_top_card]
  refine ⟨0, fun n => ⟨n,le_rfl,?_⟩⟩
  rw [Nat.sub_zero, filteredHilbert_matrixFaces h]
  exact face_sum_lower _ _ _

/-- **One Hilbert cutoff and geometric facet exclusion.** This is
equivalent to the chain-order assertion. The first input is a single
dimension inequality with no straightening data for joint nonfaces. -/
theorem chainOrder_squarefreeInitial_iff_hilbert :
    SquarefreeInitial (chainOrder (a+b+1)) (Pivot.fibreIdeal a b) (matrixFaces a b) ↔
      FibreHilbertBound a b ∧ ExcludeFacetPowers a b := by
  rw [matrixFaces, chainOrder_squarefreeInitial_iff]
  exact ⟨fun h => ⟨fibreHilbertBound_of_squarefreeInitial
    (chainOrder_squarefreeInitial_iff.mpr h),h.2⟩, fun h => ⟨(h.1.cutoff h.2).joint,h.2⟩⟩

/-- **One finite comparison and a degree lower bound.** Neither input
requires explicit straightening of joint nonfaces or unbounded
leading-term tests. The equivalence is for the fixed chain order. -/
theorem chainOrder_squarefreeInitial_iff_cutoff_degree :
    SquarefreeInitial (chainOrder (a+b+1)) (Pivot.fibreIdeal a b) (matrixFaces a b) ↔
      FibreCutoff a b ∧ CircularDegreeBound a b := by
  constructor
  · intro h
    obtain ⟨hc,hu⟩ := chainOrder_squarefreeInitial_iff_hilbert.mp h
    exact ⟨hc.cutoff hu,circularDegreeBound_of_squarefreeInitial h⟩
  · rintro ⟨hc,hg⟩
    exact chainOrder_squarefreeInitial_iff.mpr ⟨hc.joint,hg.exclude hc.joint⟩

end SymFun.HookRibbon.Circular
