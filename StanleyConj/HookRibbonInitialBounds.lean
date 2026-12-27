import StanleyConj.HookRibbonInitialViolation

/-!
# Lower and upper tests for the two-pivot initial ideal

After Lemma 3 of Codex, `bdd_circular_chains.md` §2 at 52e4bc7, the
lower test concerns only minimal nonfaces whose two projections pass the
line tests. For the upper test it suffices to exclude powers of the
product of the sites of each facet from the initial ideal of the reduced
circular complex. The upper test is proved in all ranks as
`excludeFacetPowers_holds` in `HookRibbonInitialRectangleDiagonal`. The
initial ideal itself is `pivotSquarefreeInitial_holds` in
`HookRibbonNonnegativity`, which replaces the lower test by a comparison
of filtered dimensions.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset

variable {p a b : ℕ}

/-- The squarefree exponent of a set of sites from both lines. -/
def siteExponent (S : Finset (Site p)) : NCoord p →₀ ℕ :=
  Finsupp.indicator (S.map siteEquiv.toEmbedding) (fun _ _ => 1)

/-- The support of the product of sites is the specified set in
matrix coordinates. -/
theorem siteExponent_support (S : Finset (Site p)) :
    (siteExponent S).support = S.map siteEquiv.toEmbedding := by
  ext c
  simp [Finsupp.mem_support_iff, siteExponent]

/-- The positive line of the site product consists of the left sites. -/
theorem lineSupport_siteExponent_left (S : Finset (Site p)) :
    lineSupport true (siteExponent S) = S.toLeft := by
  ext z
  rw [lineSupport, siteExponent_support, mem_filter, mem_toLeft]
  change (_ ∧ siteEquiv (.inl z) ∈ S.map siteEquiv.toEmbedding) ↔ _
  rw [mem_map_equiv, Equiv.symm_apply_apply, and_iff_right (mem_univ _)]

/-- The negative line of the site product consists of the right sites. -/
theorem lineSupport_siteExponent_right (S : Finset (Site p)) :
    lineSupport false (siteExponent S) = S.toRight := by
  ext z
  rw [lineSupport, siteExponent_support, mem_filter, mem_toRight]
  change (_ ∧ siteEquiv (.inr z) ∈ S.map siteEquiv.toEmbedding) ↔ _
  rw [mem_map_equiv, Equiv.symm_apply_apply, and_iff_right (mem_univ _)]

/-- Every exponent supported within a set of sites divides a positive
power of its squarefree monomial. -/
theorem le_smul_siteExponent {S : Finset (Site p)} {d : NCoord p →₀ ℕ}
    (h : d.support ⊆ S.map siteEquiv.toEmbedding) : ∃ n : ℕ, 0 < n ∧ d ≤ n • siteExponent S := by
  refine ⟨d.support.sup d + 1, Nat.succ_pos _, (Finsupp.le_iff _ _).mpr ?_⟩
  intro c hc
  rw [Finsupp.smul_apply, siteExponent, Finsupp.indicator_of_mem (h hc), smul_eq_mul, mul_one]
  exact (le_sup (f := d) hc).trans (Nat.le_succ _)

/-- A set of sites contained in the support gives a squarefree divisor. -/
theorem siteExponent_le {S : Finset (Site p)} {d : NCoord p →₀ ℕ}
    (h : S.map siteEquiv.toEmbedding ⊆ d.support) : siteExponent S ≤ d := by
  rw [Finsupp.le_iff, siteExponent_support]
  intro c hc
  rw [siteExponent, Finsupp.indicator_of_mem hc]
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (h hc))


/-- Remaining lower test. For each minimal nonface passing both
individual line tests the squarefree product must lead a relation in
the scheme fibre ideal. -/
def JointMinimalNonfaces (a b : ℕ) : Prop :=
  ∀ S : Finset (Site (a+b+1)), S ∉ circularFaces a b →
    (∀ T ⊂ S, T ∈ circularFaces a b) → LineFace a b S.toLeft → LineFace b a S.toRight →
    ∃ f ∈ Pivot.fibreIdeal a b, f ≠ 0 ∧ (chainOrder (a+b+1)).degree f = siteExponent S

/-- Remaining upper test. No positive power of the squarefree
product of an entire facet leads a nonzero relation in the reduced
circular ideal. -/
def ExcludeFacetPowers (a b : ℕ) : Prop :=
  ∀ S ∈ circularFacets a b, ∀ n : ℕ, 0 < n → ∀ f ∈ Zideal a b, f ≠ 0 →
    (chainOrder (a+b+1)).degree f ≠ n • siteExponent S

/-- Lemma 3 and the remaining joint test imply the full lower bound
in the scheme ideal. Choose a minimal nonface inside the support and
multiply its leading monomial up to the prescribed exponent. -/
theorem lower_of_jointMinimalNonfaces (h : JointMinimalNonfaces a b)
    (d : NCoord (a+b+1) →₀ ℕ)
    (hd : d.support ∉ (circularFaces a b).image (Finset.map siteEquiv.toEmbedding)) :
    ∃ f ∈ Pivot.fibreIdeal a b, f ≠ 0 ∧ (chainOrder (a+b+1)).degree f = d := by
  let U := d.support.map siteEquiv.symm.toEmbedding
  have hu : U.map siteEquiv.toEmbedding = d.support := by simp [U, map_map]
  let B := U.powerset.filter fun S => S ∉ circularFaces a b
  have he : B.Nonempty := ⟨U,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
    fun hU => hd (mem_image.mpr ⟨U,hU,hu⟩)⟩⟩
  obtain ⟨S,hS,hmin⟩ := B.exists_min_image card he
  obtain ⟨hs,hn⟩ := mem_filter.mp hS
  have hsu := mem_powerset.mp hs
  have hproper (T) (hT : T ⊂ S) : T ∈ circularFaces a b := by
    by_contra ht
    exact (card_lt_card hT).not_ge (hmin T (mem_filter.mpr
      ⟨mem_powerset.mpr (hT.1.trans hsu),ht⟩))
  have hdiv : siteExponent S ≤ d := siteExponent_le (hu ▸
    (show S.map siteEquiv.toEmbedding ⊆ U.map siteEquiv.toEmbedding from map_subset_map.mpr hsu))
  suffices ∃ f ∈ Pivot.fibreIdeal a b, f ≠ 0 ∧
      (chainOrder (a+b+1)).degree f = siteExponent S by
    obtain ⟨f,hf,hf0,hdeg⟩ := this
    exact exists_degree_of_le (chainOrder _) hf hf0 (hdeg.le.trans hdiv)
  by_cases hl : LineFace a b S.toLeft
  · by_cases hr : LineFace b a S.toRight
    · exact h S hn hproper hl hr
    · apply exists_degree_of_not_lineFace_fibre (pos := false)
      rw [lineSupport_siteExponent_right]
      exact hr
  · apply exists_degree_of_not_lineFace_fibre (pos := true)
    rw [lineSupport_siteExponent_left]
    exact hl

/-- Excluding the powers of facet products suffices to exclude every
leading term supported on a face of the circular complex. -/
theorem upper_of_excludeFacetPowers (h : ExcludeFacetPowers a b)
    (f) (hf : f ∈ Zideal a b) (h0 : f ≠ 0) :
    ((chainOrder (a+b+1)).degree f).support ∉
      (circularFaces a b).image (Finset.map siteEquiv.toEmbedding) := by
  rintro hm
  obtain ⟨T,hT,he⟩ := mem_image.mp hm
  obtain ⟨S,hS,hTS⟩ := mem_biUnion.mp hT
  have hs : ((chainOrder (a+b+1)).degree f).support ⊆ S.map siteEquiv.toEmbedding :=
    he ▸ (show T.map siteEquiv.toEmbedding ⊆ S.map siteEquiv.toEmbedding from
      map_subset_map.mpr (mem_powerset.mp hTS))
  obtain ⟨n,hn,hd⟩ := le_smul_siteExponent hs
  obtain ⟨g,hg,hg0,heq⟩ := exists_degree_of_le (chainOrder _) hf h0 hd
  exact h S hS n hn g hg hg0 heq

/-- At the fixed chain order the lower and upper tests are necessary
and sufficient. Necessity on the reduced ideal uses the radicality
consequence of a squarefree initial ideal. The left side is proved in
all ranks as `chainOrder_squarefreeInitial_holds`. -/
theorem chainOrder_squarefreeInitial_iff :
    SquarefreeInitial (chainOrder (a+b+1)) (Pivot.fibreIdeal a b)
      ((circularFaces a b).image (Finset.map siteEquiv.toEmbedding)) ↔
      JointMinimalNonfaces a b ∧ ExcludeFacetPowers a b := by
  constructor
  · intro h
    constructor
    · intro S hn _ _ _
      apply (h _).mp
      rw [siteExponent_support]
      intro hm
      obtain ⟨T,hT,he⟩ := mem_image.mp hm
      exact hn ((Finset.map_injective _ he) ▸ hT)
    · intro S hS n hn f hf hf0 he
      have heq := pivotFibre_iff_isRadical.mpr h.isRadical
      change Pivot.fibreIdeal a b = Zideal a b at heq
      rw [← heq] at hf
      have hcontra := (h _).mpr ⟨f,hf,hf0,he⟩
      rw [Finsupp.support_smul_eq hn.ne', siteExponent_support] at hcontra
      exact hcontra (mem_image.mpr ⟨S, mem_biUnion.mpr
        ⟨S,hS,mem_powerset.mpr (Subset.refl _)⟩,rfl⟩)
  · rintro ⟨h₁,h₂⟩ d
    refine ⟨lower_of_jointMinimalNonfaces h₁ d, ?_⟩
    rintro ⟨f,hf,hf0,rfl⟩
    exact upper_of_excludeFacetPowers h₂ f (pivotFibre_le_Zideal a b hf) hf0

/-- The lower and upper tests imply the existential initial ideal
statement for the scheme fibre, without assuming reducedness. -/
theorem pivotSquarefreeInitial_of_line_bounds (lower : JointMinimalNonfaces a b)
    (upper : ExcludeFacetPowers a b) : PivotSquarefreeInitial a b :=
  pivotSquarefreeInitial_of_bounds (chainOrder _) (lower_of_jointMinimalNonfaces lower)
    (upper_of_excludeFacetPowers upper)

end SymFun.HookRibbon.Circular
