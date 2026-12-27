import StanleyConj.HookRibbonInitialPrefixCard
import StanleyConj.HookRibbonInitialPrefixBound
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The shifted binomial bound for the fibre

Codex, `bdd_circular_heights.md` §§2–4 at 52e4bc7. Summing the support
counts over (8) gives one shifted binomial for each upper endpoint. By
(9) all these terms have the same degree. This permits comparison with
intervals in the circular complex by the sizes of the two lower
endpoints alone.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset

variable {E : Type} [DecidableEq E] {a b : ℕ}

/-- The binomial transform of a Boolean lattice with an offset for
the required sites, by Pascal recursion on the optional sites. -/
theorem choose_sum_optional (D : Finset E) (n r : ℕ) :
    ∑ U ∈ D.powerset, n.choose (r+U.card) = (n+D.card).choose (r+D.card) := by
  induction D using Finset.induction_on generalizing r with
  | empty => simp
  | @insert e D he ih =>
    rw [sum_powerset_insert he,ih,card_insert_of_notMem he]
    have hu : ∑ U ∈ D.powerset, n.choose (r+(insert e U).card) =
        ∑ U ∈ D.powerset, n.choose (r+1+U.card) := by
      apply sum_congr rfl
      intro U hU
      rw [card_insert_of_notMem (show e ∉ U from fun h => he (mem_powerset.mp hU h)),
        show r+(U.card+1) = r+1+U.card by omega]
    rw [hu,ih,show r+1+D.card = r+D.card+1 by omega,
      ← Nat.add_assoc,← Nat.add_assoc,Nat.choose_succ_succ']

/-- Cumulative count through ordinary degree `n` in a Boolean
interval. Each required site uses one copy of its variable. -/
theorem choose_sum_interval {R F : Finset E} (h : R ⊆ F) (n : ℕ) :
    ∑ T ∈ F.powerset.filter (R ⊆ ·), n.choose T.card =
      (n+(F.card-R.card)).choose F.card := by
  rw [← card_sdiff_of_subset h]
  have hc : R.card + (F \ R).card = F.card := by
    rw [card_sdiff_of_subset h, Nat.add_sub_of_le (card_le_card h)]
  refine Eq.trans ?_ ((choose_sum_optional (F \ R) n R.card).trans (by rw [hc]))
  symm
  apply sum_bij (fun U _ => R ∪ U)
  · intro U hu
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset h
      ((mem_powerset.mp hu).trans sdiff_subset)),subset_union_left⟩
  · intro U hu V hv he
    have hu' := disjoint_of_subset_right (mem_powerset.mp hu) disjoint_sdiff
    have hv' := disjoint_of_subset_right (mem_powerset.mp hv) disjoint_sdiff
    exact (union_sdiff_cancel_left hu').symm.trans
      ((congrArg (· \ R) he).trans (union_sdiff_cancel_left hv'))
  · intro T ht
    obtain ⟨ht,hr⟩ := mem_filter.mp ht
    exact ⟨T \ R,mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp ht) le_rfl),
      union_sdiff_of_subset hr⟩
  · intro U hu
    rw [card_union_of_disjoint (disjoint_of_subset_right (mem_powerset.mp hu) disjoint_sdiff)]

/-- Each prefix interval contributes one binomial of degree p²−1,
shifted by the size of its required support. -/
theorem prefixFaces_choose (a b n : ℕ) :
    (∑ S ∈ prefixFaces a b, n.choose S.card) =
      ∑ F ∈ prefixFacets a b,
        (n+((a+b+1)^2-1-(prefixBottom a b F).card)).choose ((a+b+1)^2-1) := by
  have hm : ∀ S ∈ prefixFaces a b, prefixTop a b S ∈ prefixFacets a b :=
    fun _ => mem_image_of_mem _
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro F hF
  obtain ⟨hf,he⟩ := mem_prefixFacets.mp hF
  have hi : (prefixFaces a b).filter (fun S => prefixTop a b S = F) =
      F.powerset.filter (prefixBottom a b F ⊆ ·) := by
    ext T
    rw [mem_filter,mem_filter,mem_powerset,mem_prefixFaces,@and_comm (T ⊆ F) _]
    simpa only [he] using (hf.interval_iff (T := T)).symm
  rw [hi,choose_sum_interval (prefix_between a b F).1,(mem_prefixFacets_iff_card.mp hF).2]

/-- **Uniform Hilbert upper bound by the completed height intervals.**
It holds for the contracted scheme ideal, with no radical, shelling,
or Hilbert series assumptions. -/
theorem filteredHilbert_le_prefixFacets (a b n : ℕ) :
    filteredHilbert ((Pivot.fibreIdeal a b).restrictScalars ℂ) n ≤
      ∑ F ∈ prefixFacets a b,
        (n+((a+b+1)^2-1-(prefixBottom a b F).card)).choose ((a+b+1)^2-1) :=
  (filteredHilbert_le_prefix a b n).trans (prefixFaces_choose a b n).le

/-- A bound using only the number of maximal prefix faces. -/
theorem filteredHilbert_le_prefixDegree (a b n : ℕ) :
    filteredHilbert ((Pivot.fibreIdeal a b).restrictScalars ℂ) n ≤
      (prefixFacets a b).card * (n+((a+b+1)^2-1)).choose ((a+b+1)^2-1) := by
  apply (filteredHilbert_le_prefixFacets a b n).trans
  rw [← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ _ => Nat.choose_le_choose _ (Nat.add_le_add_left (Nat.sub_le _ _) _)

/-- A matching with disjoint circular intervals suffices for the
comparison in *every* degree. Each matched circular facet needs at
most as many required sites as its prefix partner. The incompatibility
condition ensures disjointness. Coverage of the circular complex is
unnecessary. -/
theorem prefixCountBound_of_intervals
    (R F : Finset (NCoord (a+b+1)) → Finset (Site (a+b+1)))
    (hf : ∀ S ∈ prefixFacets a b, F S ∈ circularFacets a b)
    (hr : ∀ S ∈ prefixFacets a b, R S ⊆ F S)
    (hc : ∀ S ∈ prefixFacets a b, (R S).card ≤ (prefixBottom a b S).card)
    (hd : ∀ S ∈ prefixFacets a b, ∀ T ∈ prefixFacets a b, S ≠ T →
      ¬ (R S ⊆ F T ∧ R T ⊆ F S)) : PrefixCountBound a b := by
  intro n
  let I (S : Finset (NCoord (a+b+1))) := (F S).powerset.filter (R S ⊆ ·)
  have hi : (prefixFacets a b).biUnion I ⊆ circularFaces a b := by
    intro U hu
    obtain ⟨S,hs,hu⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨F S,hf S hs,(mem_filter.mp hu).1⟩
  rw [prefixFaces_choose]
  apply le_trans _ (sum_le_sum_of_subset (f := fun U => n.choose U.card) hi)
  rw [sum_biUnion]
  · apply sum_le_sum
    intro S hs
    unfold I
    rw [choose_sum_interval (hr S hs),card_facet (hf S hs)]
    exact Nat.choose_le_choose _ (Nat.add_le_add_left (Nat.sub_le_sub_left (hc S hs) _) _)
  · intro S hs T ht hne
    apply disjoint_left.mpr
    intro U hu hv
    obtain ⟨hu,hr₁⟩ := mem_filter.mp hu
    obtain ⟨hv,hr₂⟩ := mem_filter.mp hv
    exact hd S hs T ht hne ⟨hr₁.trans (mem_powerset.mp hv),hr₂.trans (mem_powerset.mp hu)⟩

end SymFun.HookRibbon.Circular
