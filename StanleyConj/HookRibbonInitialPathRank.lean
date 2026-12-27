import StanleyConj.HookRibbonInitialRankCut
import StanleyConj.HookRibbonInitialRankMark
import StanleyConj.HookRibbonToursSize

/-!
# Rank recovery for a matching differential

Codex, `bdd_circular_loops.md` §§4–5 at 52e4bc7. For the two path
construction one may take the path with more X vertices as an unbalanced
cut. The strict bound on total rank and both lower bounds from the top
matching determine the two ranks.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo

variable {a b : ℕ} {S : Finset (LSite (a+b+1))} {R : List (ℕ × ℕ)}
  {h : ℕ → ℤ} {x : NCoord (a+b+1) → ℂ}

/-- For a largest top support, the two matching minors saturate
the total rank allowed by one cut with more X than Y vertices. -/
theorem MatchingEntries.ranks (he : MatchingEntries (label S) R h x)
    (hs : S ∈ supports (a+b+1) a b) (hu : UnbalancedCut x)
    (hab : matA x * matB x = 0) (hba : matB x * matA x = 0) :
    (matA x).rank = a ∧ (matB x).rank = b := by
  obtain ⟨ha,hb,_⟩ := Tours.support_equality rfl hs
  have h₁ : a ≤ (matA x).rank := ha.symm.le.trans
    (he.rank_le (Finset.mem_filter.mp hs).2 false)
  have h₂ : b ≤ (matB x).rank := hb.symm.le.trans
    (he.rank_le (Finset.mem_filter.mp hs).2 true)
  have := hu.rank_lt hab hba
  omega

/-- A square-zero completion of the prescribed matching entries with
one unbalanced cut. No rank, polynomial path, or ideal condition
appears in this statement. Proved for compatible labels as
`pathCompletion_holds` in `HookRibbonInitialPathCompletion`. -/
def PathCompletion (p : ℕ) (L R : List (ℕ × ℕ)) : Prop :=
  ∃ (h : ℕ → ℤ) (x : NCoord p → ℂ), MatchingEntries L R h x ∧
    matA x * matB x = 0 ∧ matB x * matA x = 0 ∧ UnbalancedCut x

/-- A path completion gives the signed matching lift for every
largest top support, even without a condition on the lower label. -/
theorem PathCompletion.lift (hp : PathCompletion (a+b+1) (label S) R)
    (hs : S ∈ supports (a+b+1) a b) :
    DistanceLift a b (signedMatching _ (label S) R) := by
  obtain ⟨h,x,he,hab,hba,hu⟩ := hp
  obtain ⟨ha,hb⟩ := he.ranks hs hu hab hba
  exact MatchingDifferential.lift
    ⟨h,x,⟨hab,hba,ha.le,hb.le⟩,he.matched,he.extra⟩

/-- **Upper bound via square-zero completions.** It remains to
construct one path completion per compatible pair, and to exclude
leading powers on the two one-line orbits. -/
theorem excludeFacetPowers_of_pathCompletions
    (hp : ∀ S ∈ supports (a+b+1) a b, ∀ T ∈ supports (a+b+1) b a,
      compatible (a+b+1) (label S) (label T) = true →
      PathCompletion (a+b+1) (label S) (label T))
    (h₁ : LineOrbitStandard (a+b+1) a b true) (h₂ : LineOrbitStandard (a+b+1) b a false) :
    ExcludeFacetPowers a b :=
  excludeFacetPowers_of_matchingLifts (fun S hs T ht hc => (hp S hs T ht hc).lift hs) h₁ h₂

end SymFun.HookRibbon.Circular
