import StanleyConj.HookRibbonCircular

/-!
# Boolean intervals for ordinary and residual circular complexes

The character calculation needs a partition into intervals with facets
as upper ends. It does not use the ordering of a shelling. We separate
these conditions here and record the residual facets of
`residual_tour.md` at `3424741`, statement and §§1–2. The ordinary rank
sum is `p-1`. The residual rank sum is `p`. Each residual facet omits
exactly `p²` sites.

The existence of the residual partition is stated as a proposition,
`ResidualIntervals`. The theorem `residualIntervals_holds` in
`HookRibbonIntervalPartitions` proves it in all ranks.
-/

noncomputable section

namespace SymFun.HookRibbon

open Finset

namespace Shelling

variable {E : Type*} [DecidableEq E] {n : ℕ} {F R : Fin n → Finset E}

/-- The intervals with lower ends `R k` and upper ends `F k` partition
all subsets of the given upper ends. No order condition is imposed. -/
def BooleanIntervals (R F : Fin n → Finset E) : Prop :=
  (∀ k, R k ⊆ F k) ∧ ∀ S ∈ faces F, ∃! k, R k ⊆ S ∧ S ⊆ F k

/-- Each shelling gives the partition with its restriction sets as lower ends. -/
theorem IsShelling.intervals (h : IsShelling F) : BooleanIntervals (restriction F) F :=
  ⟨restriction_subset F, fun _ hs => existsUnique_of_mem_faces h hs⟩

/-- Sum a face character over a Boolean interval partition. This applies
even when no shelling realizes the chosen lower ends. -/
theorem BooleanIntervals.sum_faces [Fintype E] {K : Type*} [CommRing K]
    (h : BooleanIntervals R F) (χ : E → K) :
    ∑ S ∈ faces F, faceTerm χ S = ∑ k, intervalTerm χ (R k) (F k) := by
  have he : faces F = univ.biUnion fun k => (F k).powerset.filter (R k ⊆ ·) := by
    ext S
    simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_powerset]
    constructor
    · intro hs
      obtain ⟨k, hr, hf⟩ := (h.2 S hs).exists
      exact ⟨k, hf, hr⟩
    · rintro ⟨k, hf, _⟩
      exact mem_faces.mpr ⟨k, hf⟩
  rw [he, sum_biUnion]
  · exact sum_congr rfl fun k _ => sum_interval χ (h.1 k)
  · intro k _ j _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro S hk hj
    simp only [mem_filter, mem_powerset] at hk hj
    exact hne ((h.2 S (mem_faces.mpr ⟨k, hk.1⟩)).unique ⟨hk.2, hk.1⟩ ⟨hj.2, hj.1⟩)

end Shelling

namespace Circular

variable {p a b : ℕ}

/-- A partition by Boolean intervals whose upper ends are the specified
facets of a two-line complex. -/
def FacetIntervals (Δ : Finset (Finset (Site p))) : Prop :=
  ∃ (n : ℕ) (F R : Fin n → Finset (Site p)), univ.image F = Δ ∧ Shelling.BooleanIntervals R F

/-- An ordinary shelling suffices for the interval condition. -/
theorem CircularShelling.intervals (h : CircularShelling a b) :
    FacetIntervals (circularFacets a b) := by
  obtain ⟨n, F, hf, hs⟩ := h
  exact ⟨n, F, _, hf, hs.intervals⟩

/-- Facets in the residual case, with bounds `(a,b)` on the first
line and `(b,a)` on the second. Compatibility is tested on the physical
labels. See `residual_tour.md` at `3424741`, statement and Lemma 1. -/
def residualFacets (a b : ℕ) : Finset (Finset (Site (a+b))) :=
  (((supports (a+b) a b) ×ˢ (supports (a+b) b a)).filter fun LR =>
    compatible (a+b) (label LR.1) (label LR.2)).image fun LR => LR.1.disjSum LR.2

/-- **The Boolean interval partition for residual ranks.** This is the
existence conclusion of the theorem of `residual_tour.md` at `3424741`,
whose written proof also specifies a tour order. Proved in all ranks as
`residualIntervals_holds` in `HookRibbonIntervalPartitions`. -/
def ResidualIntervals (a b : ℕ) : Prop := FacetIntervals (residualFacets a b)

/-- A residual shelling gives the residual interval partition by assigning
each face to the first facet containing it. -/
theorem residualIntervals_of_shelling {n : ℕ} {F : Fin n → Finset (Site (a+b))}
    (hf : univ.image F = residualFacets a b) (hs : Shelling.IsShelling F) :
    ResidualIntervals a b :=
  ⟨n, F, _, hf, hs.intervals⟩

/-- In the residual case exactly `p²` sites are outside a facet.
The number on the negative line is `p² - binom(p,2) - b`, independent
of the facet and of the interval restriction. -/
theorem card_outside_residual {F : Finset (Site (a+b))} (hF : F ∈ residualFacets a b) :
    (univ \ F).card = (a+b)^2 ∧
    Shelling.negOutside sitePos F = (a+b)*(a+b) - ((a+b).choose 2 + b) := by
  obtain ⟨⟨L, R⟩, hLR, rfl⟩ := mem_image.mp hF
  obtain ⟨hmem, -⟩ := mem_filter.mp hLR
  obtain ⟨hL, hR⟩ := mem_product.mp hmem
  have he := (mem_supports.mp hL).1
  have hf := (mem_supports.mp hR).1
  have hH := two_mul_choose_two_add (a+b)
  change (univ \ L.disjSum R).card = _ ∧ Shelling.negOutside sitePos (L.disjSum R) = _
  constructor
  · rw [card_univ_sdiff, card_site, card_disjSum, he, hf, sq]
    omega
  · have hfilt : (univ \ L.disjSum R).filter (fun e => sitePos e = false) =
        (univ \ R).map Function.Embedding.inr := by
      ext x
      rcases x with x | x <;> simp [Finset.mem_disjSum]
    rw [Shelling.negOutside, hfilt, card_map, card_univ_sdiff, card_lsite, hf]

end Circular

end SymFun.HookRibbon
