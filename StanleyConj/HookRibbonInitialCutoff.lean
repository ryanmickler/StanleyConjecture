import StanleyConj.HookRibbonInitialBounds
import StanleyConj.HookRibbonInitialComparison

/-!
# A single Hilbert cutoff for the joint nonfaces

Codex, `bdd_circular_facets.md` §1, Theorem 2, and
`bdd_circular_heights.md` §3 at 52e4bc7. The cumulative test below is a
further deduction for the chain order. The two source orders differ, so
we use only the ordinary dimension comparison from the heights argument.
Every minimal nonface has at most `p²` sites.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial

variable {p a b : ℕ}

/-- The chain order compares ordinary degree first. -/
theorem chainOrder_degreeFirst (p : ℕ) : DegreeFirst (chainOrder p) := by
  intro d e h
  by_contra hn
  exact (not_lt_of_ge h) ((chainOrderWith_lt_iff _ _ _).mpr (.inl (lt_of_not_ge hn)))

/-- Circular faces in the coordinates used for the fibre ideal. -/
def matrixFaces (a b : ℕ) :=
  (circularFaces a b).image (Finset.map siteEquiv.toEmbedding)

/-- The coordinate bijection preserves the cumulative face count. -/
theorem matrixFaces_sum (a b n : ℕ) :
    ∑ S ∈ matrixFaces a b, n.choose S.card = ∑ S ∈ circularFaces a b, n.choose S.card := by
  rw [matrixFaces, sum_image (map_injective siteEquiv.toEmbedding).injOn]
  simp

/-- Every circular face has at most `p²-1` sites. -/
theorem circularFaces_card_le {S : Finset (Site (a+b+1))} (h : S ∈ circularFaces a b) :
    S.card ≤ (a+b+1)^2-1 := by
  obtain ⟨F,hF,hs⟩ := mem_biUnion.mp h
  exact (card_le_card (mem_powerset.mp hs)).trans_eq (card_facet hF)

/-- The size bound also holds after changing to matrix coordinates. -/
theorem matrixFaces_card_le (S) (h : S ∈ matrixFaces a b) : S.card ≤ (a+b+1)^2-1 := by
  obtain ⟨T,hT,rfl⟩ := mem_image.mp h
  rw [card_map]
  exact circularFaces_card_le hT

/-- The number of largest matrix faces equals the number of circular
facets, with no assumption on the occurrence of a matching. -/
theorem matrixFaces_top_card (a b : ℕ) :
    ((matrixFaces a b).filter (fun S => S.card = (a+b+1)^2-1)).card =
      (circularFacets a b).card := by
  have he : (matrixFaces a b).filter (fun S => S.card = (a+b+1)^2-1) =
      (circularFacets a b).image (Finset.map siteEquiv.toEmbedding) := by
    ext S
    constructor
    · intro hs
      obtain ⟨hs,hc⟩ := mem_filter.mp hs
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hs
      obtain ⟨F,hF,hsub⟩ := mem_biUnion.mp hT
      rw [card_map] at hc
      have ht : T = F := eq_of_subset_of_card_le (mem_powerset.mp hsub)
        ((card_facet hF).trans hc.symm).le
      exact mem_image.mpr ⟨T, ht.symm ▸ hF, rfl⟩
    · intro hs
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hs
      exact mem_filter.mpr ⟨mem_image.mpr ⟨T, mem_biUnion.mpr
        ⟨T,hT,mem_powerset.mpr (Subset.refl _)⟩,rfl⟩, (card_map _).trans (card_facet hT)⟩
  rw [he, card_image_of_injective _ (map_injective _)]

/-- The squarefree exponent of sites has degree exactly their number. -/
theorem siteExponent_degree (S : Finset (Site p)) : (siteExponent S).degree = S.card := by
  rw [Finsupp.degree_apply, siteExponent_support]
  calc
    _ = ∑ _ ∈ S.map siteEquiv.toEmbedding, (1 : ℕ) :=
      sum_congr rfl fun _ hc => Finsupp.indicator_of_mem hc _
    _ = _ := by simp

/-- Deleting any one site from a minimal nonface gives a face, so
the squarefree witness is needed only through ordinary degree `p²`. -/
theorem minimalNonface_degree_le {S : Finset (Site (a+b+1))}
    (h : ∀ T ⊂ S, T ∈ circularFaces a b) : (siteExponent S).degree ≤ (a+b+1)^2 := by
  rw [siteExponent_degree]
  rcases S.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · simp [he]
  have hc := circularFaces_card_le (h _ (erase_ssubset hx))
  rw [card_erase_of_mem hx] at hc
  have hp : 0 < (a+b+1)^2 := by positivity
  omega

/-- A relation space inside the fibre passes the comparison through
degree `p²`. Both rank and leading-term tests refer to the same space.
One may take the span of explicit rows of bounded degree. -/
def FibreCutoff (a b : ℕ) : Prop :=
  ∃ V : Submodule ℂ (MvPolynomial (NCoord (a+b+1)) ℂ),
    V ≤ (Pivot.fibreIdeal a b).restrictScalars ℂ ∧
    TruncatedComparison (chainOrder (a+b+1)) V (matrixFaces a b) ((a+b+1)^2)

/-- One cumulative comparison implies the entire joint lower bound. -/
theorem FibreCutoff.joint (h : FibreCutoff a b) : JointMinimalNonfaces a b := by
  obtain ⟨V,hV,h⟩ := h
  intro S hn hmin _ _
  have hs : (siteExponent S).support ∉ matrixFaces a b := by
    rw [siteExponent_support]
    intro he
    obtain ⟨T,hT,he⟩ := mem_image.mp he
    exact hn ((map_injective _ he) ▸ hT)
  obtain ⟨f,hf,h0,hd⟩ := h.leader (chainOrder_degreeFirst _) (minimalNonface_degree_le hmin) hs
  exact ⟨f,hV hf,h0,hd⟩

/-- A single upper bound on the ordinary cumulative Hilbert function
of the scheme fibre, independent of the choice of order. -/
def FibreHilbertBound (a b : ℕ) : Prop :=
  filteredHilbert ((Pivot.fibreIdeal a b).restrictScalars ℂ) ((a+b+1)^2) ≤
    ∑ S ∈ circularFaces a b, ((a+b+1)^2).choose S.card

/-- If the geometric facet exclusion is available, the single Hilbert
bound alone suffices for the joint nonfaces. -/
theorem FibreHilbertBound.cutoff (h : FibreHilbertBound a b) (hu : ExcludeFacetPowers a b) :
    FibreCutoff a b := by
  refine ⟨_, le_rfl, ?_, ?_⟩
  · rw [matrixFaces_sum]
    exact h
  · intro f hf hf0 _
    exact upper_of_excludeFacetPowers hu f (pivotFibre_le_Zideal a b hf) hf0

/-- Hilbert route to the scheme initial ideal using the upper test
of `HookRibbonInitialBounds` and no joint straightening hypothesis. -/
theorem pivotSquarefreeInitial_of_hilbert_bound (h : FibreHilbertBound a b)
    (hu : ExcludeFacetPowers a b) : PivotSquarefreeInitial a b :=
  pivotSquarefreeInitial_of_line_bounds (h.cutoff hu).joint hu

end SymFun.HookRibbon.Circular
