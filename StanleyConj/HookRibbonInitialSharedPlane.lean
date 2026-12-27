import StanleyConj.HookRibbonInitialCommonLeads
import StanleyConj.HookRibbonInitialPlaneSides
import StanleyConj.HookRibbonInitialOrbitPrime

/-!
# The common support bound for the distance and orbit ideals

Codex, `prefix_count.md` §4 at 6ea539c (unpublished). The bound holds
for any two individual line faces. We also prove the zero-dimensional
containment test directly by cancellation and the reverse implication
from ideal containment to standardness of the paired plane.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial
open scoped MonomialOrder

variable {a b : ℕ} {S T : Finset (LSite (a+b+1))}

/-- Every exponent using more than p²−1 variables leads a nonzero
relation common to the two ideals. Indeed at least one projected
support violates its line test. -/
theorem exists_degree_distance_inf_orbit (hs : LineFace a b S) (ht : LineFace b a T)
    (d : NCoord (a+b+1) →₀ ℕ) (h : (a+b+1)^2-1 < d.support.card) :
    ∃ f ∈ distanceIdeal a b ⊓ orbitIdeal _ (label S) (label T),
      f ≠ 0 ∧ (chainOrder _).degree f = d := by
  by_cases hu : LineFace a b (lineSupport true d)
  · by_cases hv : LineFace b a (lineSupport false d)
    · rw [← lineSupports_card,← pair_card_identity] at h
      exact (h.not_ge (Nat.add_le_add (lineFace_card_le hu) (lineFace_card_le hv))).elim
    exact exists_degree_inf_of_not_lineFace (pos := false) hs ht hv
  exact exists_degree_inf_of_not_lineFace (pos := true) hs ht hu

/-- In dimension zero all nonconstant leading terms can be
cancelled using the intersection. A standard constant for I
then gives containment in J, even without primality of J. -/
theorem le_of_zero_support_bound {E K : Type} [Field K] {m : MonomialOrder.{0,0} E}
    {I J : Ideal (MvPolynomial E K)} {F : Finset E}
    (h : ∀ d : E →₀ ℕ, 0 < d.support.card → ∃ f ∈ I ⊓ J, f ≠ 0 ∧ m.degree f = d)
    (hi : AvoidsPlane m F I) : I ≤ J := by
  suffices ∀ c : m.syn, ∀ f ∈ I, m.toSyn (m.degree f) = c → f ∈ J from
    fun _ hf => this _ _ hf rfl
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro f hf he
    subst c
    by_cases hz : f = 0
    · exact hz.symm ▸ J.zero_mem
    have hn := hi f hf hz
    have hp : 0 ≺[m] m.degree f := by
      apply lt_of_le_of_ne (m.toSyn_monotone (show 0 ≤ m.degree f from bot_le))
      intro he
      exact hn (by rw [← m.toSyn.injective he]; simp)
    obtain ⟨i,hi',_⟩ := Finset.not_subset.mp hn
    obtain ⟨g,hg,hg',he⟩ := h _ (card_pos.mpr ⟨i,hi'⟩)
    obtain ⟨u,hu,hlt⟩ := cancel_common_degree hg hg' he hp
    have hh := ih _ hlt _ (I.sub_mem hf hu.1) rfl
    simpa only [sub_add_cancel] using J.add_mem hh hu.2

/-- Containment of the distance ideal in the product ideal suffices
for the combined plane to be standard on Z. -/
theorem avoidsPlane_of_distanceIdeal_le_orbitIdeal
    (hs : S ∈ supports (a+b+1) a b) (ht : T ∈ supports (a+b+1) b a)
    (h : distanceIdeal a b ≤ orbitIdeal _ (label S) (label T)) :
    AvoidsPlane (chainOrder _) (pairPlane S T) (Zideal a b) :=
  (avoidsPlane_distanceIdeal_iff _ _ _).mp fun f hf => orbitIdeal_avoids hs ht f (h hf)

/-- The ideal containment places the entire product of orbits in
the distance limit of the original circular complex. -/
theorem orbitPair_subset_of_distanceIdeal_le {L R : List (ℕ × ℕ)}
    (h : distanceIdeal a b ≤ orbitIdeal _ L R) :
    orbitPair (a+b+1) L R ⊆ weightLimit arrowLength (Zset a b) := by
  rw [← zeroLocus_distanceIdeal]
  exact fun _ hx => mem_zeroLocus_iff.mpr fun _ hf => mem_vanishingIdeal_iff.mp (h hf) _ hx

end SymFun.HookRibbon.Circular
