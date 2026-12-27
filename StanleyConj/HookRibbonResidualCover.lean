import StanleyConj.HookRibbonResidualRidges

/-!
# The obstruction to coverage by the residual tour intervals

In the residual complex of `residual_tour.md` at `3424741`, §§3–5, the
interval of a facet consists of the faces containing every negative
contact of that facet. A boundary ridge obtained by removing a negative
contact is the only possible obstruction to covering all faces.
Opposite signs imply disjointness for adjacent facets independently of
whether all faces are covered.
-/

namespace SymFun.HookRibbon.Circular.Tours.Residual

open Finset

variable {a b : ℕ} {F G S : Finset (Site (a+b))} {x y : Site (a+b)}

/-- The intervals of two distinct completions of a ridge are disjoint.
One repair is negative, so its site belongs to every face in its own
interval and is absent from the other facet. -/
theorem disjoint_of_shared (ha : 0 < a) (hb : 0 < b)
    (hf : F ∈ residualFacets a b) (hg : G ∈ residualFacets a b)
    (hx : x ∈ F) (hy : y ∈ G) (hr : F.erase x = G.erase y) (hne : x ≠ y)
    (nf : (residualGrid a b).negativeSites F ⊆ S) (sf : S ⊆ F)
    (ng : (residualGrid a b).negativeSites G ⊆ S) (sg : S ⊆ G) : False := by
  classical
  have nx : ¬ (residualGrid a b).Negative F x := by
    intro hn
    have h : x ∈ G.erase y := mem_erase.mpr ⟨hne, sg (nf (mem_filter.mpr ⟨hx,hn⟩))⟩
    exact notMem_erase _ _ (hr.symm ▸ h)
  have ny : (residualGrid a b).Negative G y :=
    by_contra fun h => nx ((opposite_signs ha hb hf hg hx hy hr hne).mpr h)
  have h : y ∈ F.erase x := mem_erase.mpr ⟨hne.symm, sf (ng (mem_filter.mpr ⟨hy,ny⟩))⟩
  exact notMem_erase _ _ (hr ▸ h)

/-- **Coverage is equivalent to repair of every negative contact.**
A missing repair gives an uncovered ridge. Conversely the first
facet over an uncovered face would have an earlier neighbour over
that face. No connectivity or link assumption enters this criterion. -/
theorem cover_iff (ha : 0 < a) (hb : 0 < b) :
    (∀ S : Finset (Site (a+b)), (∃ H ∈ residualFacets a b, S ⊆ H) →
      ∃ F ∈ residualFacets a b, (residualGrid a b).negativeSites F ⊆ S ∧ S ⊆ F) ↔
    ∀ F ∈ residualFacets a b, ∀ x ∈ F, (residualGrid a b).Negative F x →
      ∃ G ∈ residualFacets a b, G ≠ F ∧ F.erase x ⊆ G := by
  classical
  constructor
  · intro cov F hf x hx hn
    obtain ⟨G,hg,ng,sg⟩ := cov (F.erase x) ⟨F,hf,erase_subset _ _⟩
    refine ⟨G,hg,?_,sg⟩
    rintro rfl
    exact notMem_erase _ _ (ng (mem_filter.mpr ⟨hx,hn⟩))
  · intro repair S hs
    refine cover_of_negative_repairs ha hb ?_ hs
    intro F hf x hx hn
    obtain ⟨G,hg,ng,sg⟩ := repair F hf x hx hn
    obtain ⟨y,hy,hne,hr⟩ :=
      other_repair ng.symm ((residual_card hf).trans (residual_card hg).symm) hx sg
    exact ⟨G,hg,y,hy,hr,hne⟩

/-- Interiority of the positive contacts gives coverage before using
any connectivity or link argument for uniqueness. -/
theorem cover_of_interior (ha : 0 < a) (hb : 0 < b)
    (hi : (residualGrid a b).PositiveInterior (residualFacets a b))
    (hs : ∃ H ∈ residualFacets a b, S ⊆ H) :
    ∃ F ∈ residualFacets a b, (residualGrid a b).negativeSites F ⊆ S ∧ S ⊆ F := by
  refine (cover_iff ha hb).mpr ?_ S hs
  intro F hf x hx hn
  have h : Interior (residualFacets a b) (F.erase x) := by
    apply hi _ hf
    intro y hy hp
    exact mem_erase.mpr ⟨fun e => hp (e.symm ▸ hn), hy⟩
  exact h F hf x hx Subset.rfl

end SymFun.HookRibbon.Circular.Tours.Residual
