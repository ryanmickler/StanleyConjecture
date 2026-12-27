import StanleyConj.HookRibbonInitialOrbitIdeal
import StanleyConj.HookRibbonInitialCutoff
import StanleyConj.HookRibbonToursSize

/-!
# The sides of a top standard plane

Codex, `prefix_count.md` §4 at 6ea539c (unpublished). The two individual
line tests bound the total support by p²−1. At equality the projected
supports have exactly the sizes required in the definition of their
labels.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset

variable {p a b : ℕ} {S T : Finset (LSite p)}

/-- The combined plane in physical matrix coordinates. -/
def pairPlane (S T : Finset (LSite p)) : Finset (NCoord p) :=
  (S.disjSum T).map siteEquiv.toEmbedding

/-- Every support uniquely projects to the two individual lines.
Here we use only existence of the decomposition. -/
theorem exists_pairPlane (F : Finset (NCoord p)) :
    ∃ S T, F = pairPlane S T := by
  let U := F.map siteEquiv.symm.toEmbedding
  refine ⟨U.toLeft,U.toRight,?_⟩
  rw [pairPlane,toLeft_disjSum_toRight]
  ext c
  simp only [U,mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]

/-- Containment of monomials in the combined plane projects to
both line supports. -/
theorem lineSupports_subset {d : NCoord p →₀ ℕ} (h : d.support ⊆ pairPlane S T) :
    lineSupport true d ⊆ S ∧ lineSupport false d ⊆ T := by
  constructor
  · intro s hs
    have he : siteEquiv (.inl s) ∈ pairPlane S T := h (mem_filter.mp hs).2
    simpa [pairPlane,mem_map_equiv] using he
  · intro t ht
    have he : siteEquiv (.inr t) ∈ pairPlane S T := h (mem_filter.mp ht).2
    simpa [pairPlane,mem_map_equiv] using he

/-- Splitting a monomial support counts its elements exactly once. -/
theorem lineSupports_card (d : NCoord p →₀ ℕ) :
    (lineSupport true d).card + (lineSupport false d).card = d.support.card := by
  obtain ⟨U,V,h⟩ := exists_pairPlane d.support
  have hu : lineSupport true d = U := by
    ext e
    simp only [lineSupport,mem_filter,mem_univ,true_and,h,pairPlane]
    change siteEquiv (.inl e) ∈ _ ↔ _
    simp
  have hv : lineSupport false d = V := by
    ext e
    simp only [lineSupport,mem_filter,mem_univ,true_and,h,pairPlane]
    change siteEquiv (.inr e) ∈ _ ↔ _
    simp
  rw [hu,hv,h,pairPlane,card_map,card_disjSum]

/-- The cardinality bound on a line uses the first rank in that
line's own indexing. -/
theorem lineFace_card_le (h : LineFace a b S) : S.card ≤ p.choose 2 + a := by
  obtain ⟨C,hs,hc,_,he⟩ := Tours.longest S false 0
  have ha : chainLenFrom S false 0 ≤ a := he.ge.trans (h.1 C (mem_powerset.mpr hs) hc)
  have hb := Tours.size_bound h
  omega

/-- For p = a+b+1 the two separate cardinality bounds sum to p²−1. -/
theorem pair_card_identity (a b : ℕ) :
    (a+b+1).choose 2 + a + ((a+b+1).choose 2 + b) = (a+b+1)^2 - 1 := by
  rw [sq]
  have := two_mul_choose_two_add (a+b+1)
  omega

/-- At the sum of the two size bounds, an all-powers standard
plane has an element of each of the two largest-support lists. -/
theorem supports_of_top_plane {U V : Finset (LSite (a+b+1))}
    (hc : (pairPlane U V).card = (a+b+1)^2-1)
    (h : AvoidsPlane (chainOrder _) (pairPlane U V) (Zideal a b)) :
    U ∈ supports (a+b+1) a b ∧ V ∈ supports (a+b+1) b a := by
  have hl (pos) : LineFace (lineRank a b pos false) (lineRank a b pos true)
      (lineSupport pos (siteExponent (U.disjSum V))) := by
    by_contra hn
    obtain ⟨f,hf,hn,he⟩ := exists_degree_of_not_lineFace hn
    exact h f hf hn (by rw [he,siteExponent_support]; exact Subset.rfl)
  have hu : LineFace a b U := by
    simpa only [lineSupport_siteExponent_left,toLeft_disjSum,lineRank,↓reduceIte,
      Bool.false_eq_true] using hl true
  have hv : LineFace b a V := by
    simpa only [lineSupport_siteExponent_right,toRight_disjSum,lineRank,↓reduceIte,
      Bool.false_eq_true] using hl false
  rw [pairPlane,card_map,card_disjSum,← pair_card_identity] at hc
  have h₁ := lineFace_card_le hu
  have h₂ := lineFace_card_le hv
  exact ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by omega⟩,hu⟩,
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by omega⟩,hv⟩⟩

/-- The product orbit has no leading monomial on its combined plane. -/
theorem orbitIdeal_avoids (hs : S ∈ supports p a b) (ht : T ∈ supports p b a) :
    AvoidsPlane (chainOrder p) (pairPlane S T) (orbitIdeal p (label S) (label T)) := by
  intro f hf hn h
  obtain ⟨h₁,h₂⟩ := lineSupports_subset h
  exact orbitPair_standard hs ht h₁ h₂ f hf hn rfl

end SymFun.HookRibbon.Circular
