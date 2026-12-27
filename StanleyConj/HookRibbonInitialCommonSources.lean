import StanleyConj.HookRibbonInitialPathRank

/-!
# Compatible matching pairs with common sources

For the signed representative in Codex, `bdd_circular_loops.md` §5 at
52e4bc7, a common set of physical sources permits a direct construction
in every rank. No two arrows compose. The marked-column counts bound the
ranks, so no additional arrows are required.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Matrix Finset

variable {p a b : ℕ} {S T : Finset (LSite p)}

/-- The two lists of sources coincide after reflecting the second
line. Only the physical positions from 0 through 2p−1 are tested. -/
def CommonSources (S T : Finset (LSite p)) : Prop :=
  ∀ i, i < 2*p → (i ∈ marked S ↔ 2*p-1-i ∈ marked T)

/-- On either line, the signed matching matrix has arrows only from
the common source set to its complement. -/
theorem CommonSources.arrow (h : CommonSources S T) {c : NCoord p}
    (hc : signedMatching p (label S) (label T) c ≠ 0) :
    (arrowEnds c).1 ∈ marked S ∧ (arrowEnds c).2 ∉ marked S := by
  have hm : MatchedArrow (label S) (label T) c := by
    by_contra hn
    exact hc (by rw [signedMatching_apply,ite_eq_right hn])
  cases hs : sitePos (coordSite c) <;>
    simp only [MatchedArrow,arrowEdge,hs,Bool.false_eq_true,↓reduceIte] at hm
  · obtain ⟨⟨i,j⟩,he,heq⟩ := List.mem_map.mp hm
    obtain ⟨hi,hj,_,hl,hr⟩ := (Tours.label_matching T).arc _ he
    simp only [Prod.ext_iff,Prod.fst_swap,Prod.snd_swap] at heq
    simp only at hi hj hl hr
    rw [← heq.2,← heq.1,h _ (by omega),h _ (by omega),
      show 2*p-1-(2*p-1-i) = i by omega,show 2*p-1-(2*p-1-j) = j by omega]
    exact ⟨of_decide_eq_true hl,of_decide_eq_false hr⟩
  · obtain ⟨_,_,_,hl,hr⟩ := (Tours.label_matching S).arc _ hm
    exact ⟨of_decide_eq_true hl,of_decide_eq_false hr⟩

/-- Both compositions vanish term by term for the signed representative. -/
theorem CommonSources.products (h : CommonSources S T) :
    let x := signedMatching p (label S) (label T)
    matA x * matB x = 0 ∧ matB x * matA x = 0 := by
  intro x
  have hz (d e : NCoord p) (he : (arrowEnds d).1 = (arrowEnds e).2) : x d * x e = 0 := by
    by_contra hn
    obtain ⟨hd,he'⟩ := mul_ne_zero_iff.mp hn
    exact (h.arrow he').2 (he ▸ (h.arrow hd).1)
  constructor
  · ext i j
    rw [mul_apply,Matrix.zero_apply]
    exact sum_eq_zero fun k _ => hz (.A i k) (.B k j) rfl
  · ext i j
    rw [mul_apply,Matrix.zero_apply]
    exact sum_eq_zero fun k _ => hz (.B i k) (.A k j) rfl

/-- Each block has at most as many nonzero columns as there are
marks of its colour. This works even below maximal support size. -/
theorem CommonSources.rank (h : CommonSources S T) (t : Bool) :
    let x := signedMatching p (label S) (label T)
    (if t then matB x else matA x).rank ≤ chainLenFrom S t 0 := by
  intro x
  let M := if t then matB x else matA x
  rw [← rank_transpose,← card_markedColumns]
  apply rank_le_card_of_support_subset
  intro i hi
  by_contra hn
  apply hi
  funext j
  have hm : M j i = x (lineEntry true t i j) := by cases t <;> rfl
  change M j i = 0
  rw [hm]
  by_contra hv
  have ha := (h.arrow hv).1
  rw [arrowEnds_entry] at ha
  exact hn (mem_filter.mpr ⟨mem_univ _,ha⟩)

/-- Compatibility and the top rank bounds suffice to lift a signed
pair of matchings with common sources. -/
theorem CommonSources.lift {S T : Finset (LSite (a+b+1))} (h : CommonSources S T)
    (hs : LineFace a b S) (hc : compatible (a+b+1) (label S) (label T) = true)
    : DistanceLift a b (signedMatching _ (label S) (label T)) := by
  have hr : signedMatching (a+b+1) (label S) (label T) ∈ Zset a b := by
    obtain ⟨C,hC,h₁,_,e₁⟩ := Tours.longest S false 0
    obtain ⟨D,hD,h₂,_,e₂⟩ := Tours.longest S true 0
    exact ⟨h.products.1,h.products.2,
      (h.rank false).trans (e₁.ge.trans (hs.1 C (mem_powerset.mpr hC) h₁)),
      (h.rank true).trans (e₂.ge.trans (hs.2.1 D (mem_powerset.mpr hD) h₂))⟩
  exact (matchingDifferential_of_mem hc hr).lift

/-- **Unconditional orbit product inclusion for common sources.**
The line-face rank bounds and compatibility give polynomial lifts for
all points on both independently scaled triangular orbits. -/
theorem CommonSources.orbits {S T : Finset (LSite (a+b+1))} (h : CommonSources S T)
    (hs : LineFace a b S) (hc : compatible (a+b+1) (label S) (label T) = true)
    (x) (hx : x ∈ matchingOrbit (a+b+1) true (label S))
    (y) (hy : y ∈ matchingOrbit (a+b+1) false (label T)) :
    DistanceLift a b (linePair x y) :=
  (h.lift hs hc).matching_orbits hc x hx y hy

/-- For facet exclusion it suffices to construct the path differential
only for compatible pairs with different physical sources. The two
one-line tests are hypotheses here. Lean proves the paths and the tests
in all ranks (`pathCompletion_holds`, `lineOrbitStandard_holds`). -/
theorem excludeFacetPowers_of_remaining_paths
    (hp : ∀ S ∈ supports (a+b+1) a b, ∀ T ∈ supports (a+b+1) b a,
      compatible (a+b+1) (label S) (label T) = true → ¬ CommonSources S T →
      PathCompletion (a+b+1) (label S) (label T))
    (h₁ : LineOrbitStandard (a+b+1) a b true) (h₂ : LineOrbitStandard (a+b+1) b a false) :
    ExcludeFacetPowers a b := by
  apply excludeFacetPowers_of_matchingLifts _ h₁ h₂
  intro S hs T ht hc
  by_cases h : CommonSources S T
  · exact h.lift (mem_filter.mp hs).2 hc
  exact (hp S hs T ht hc h).lift hs

end SymFun.HookRibbon.Circular
