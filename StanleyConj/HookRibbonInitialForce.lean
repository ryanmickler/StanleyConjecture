import StanleyConj.HookRibbonInitialSharedPlane
import StanleyConj.HookRibbonTopIntersection

/-!
# A largest standard plane forces its matching pair

Codex, `prefix_count.md` §4 at 6ea539c (unpublished). Apply the
shared-plane theorem of `HookRibbonTopIntersection` to the distance
ideal and the vanishing ideal of two independent matching orbits. The
dimension-zero case is included by elementary cancellation.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset

variable {a b : ℕ} {S T : Finset (LSite (a+b+1))} {F : Finset (NCoord (a+b+1))}

/-- The common leading exponent bound for the shared-plane lemma. -/
theorem supportBound_distance_inf_orbit (hs : LineFace a b S) (ht : LineFace b a T) :
    SupportBound (chainOrder _) (distanceIdeal a b ⊓ orbitIdeal _ (label S) (label T))
      ((a+b+1)^2-1) :=
  exists_degree_distance_inf_orbit hs ht

/-- The two separate line tests alone give the upper bound on
the support of every standard monomial of the reduced ideal. -/
theorem supportBound_Zideal (a b : ℕ) :
    SupportBound (chainOrder _) (Zideal a b) ((a+b+1)^2-1) := by
  intro d h
  by_cases hu : LineFace a b (lineSupport true d)
  · by_cases hv : LineFace b a (lineSupport false d)
    · rw [← lineSupports_card,← pair_card_identity] at h
      exact (h.not_ge (Nat.add_le_add (lineFace_card_le hu) (lineFace_card_le hv))).elim
    exact exists_degree_of_not_lineFace (pos := false) hv
  exact exists_degree_of_not_lineFace (pos := true) hu

/-- **Forcing the orbit in all ranks.** If the full plane of two
largest supports is standard on Z, every equation of the distance
ideal vanishes on the product orbit. The two labels are arbitrary
and no chain compatibility or reducedness of the special fibre is
assumed. -/
theorem distanceIdeal_le_orbitIdeal
    (hs : S ∈ supports (a+b+1) a b) (ht : T ∈ supports (a+b+1) b a)
    (h : StandardPlane (chainOrder _) (Zideal a b) (pairPlane S T)) :
    distanceIdeal a b ≤ orbitIdeal _ (label S) (label T) := by
  have hb := supportBound_distance_inf_orbit (mem_filter.mp hs).2 (mem_filter.mp ht).2
  have hi := (avoidsPlane_distanceIdeal_iff a b (pairPlane S T)).mpr h
  have hj := orbitIdeal_avoids hs ht
  have hc : (pairPlane S T).card = (a+b+1)^2-1 := by
    rw [pairPlane,card_map,card_disjSum,(mem_powersetCard.mp (mem_filter.mp hs).1).2,
      (mem_powersetCard.mp (mem_filter.mp ht).1).2,pair_card_identity]
  cases he : (a+b+1)^2-1 with
  | zero =>
    rw [he] at hb
    exact le_of_zero_support_bound hb hi
  | succ r =>
    rw [he] at hb hc
    exact (chainOrder_degreeFirst _).le_of_shared_standardPlane
      (orbitIdeal_isPrime _ _ _) hb hc hi hj

/-- Containment in the product ideal characterizes the all-powers
standard plane condition on two largest supports. -/
theorem standardPlane_pairPlane_iff
    (hs : S ∈ supports (a+b+1) a b) (ht : T ∈ supports (a+b+1) b a) :
    StandardPlane (chainOrder _) (Zideal a b) (pairPlane S T) ↔
      distanceIdeal a b ≤ orbitIdeal _ (label S) (label T) :=
  ⟨distanceIdeal_le_orbitIdeal hs ht,avoidsPlane_of_distanceIdeal_le_orbitIdeal hs ht⟩

/-- Each largest standard plane supplies the two largest individual
supports and forces the ideal containment for that specific pair. -/
theorem exists_forced_orbit_of_standardPlanes
    (h : F ∈ standardPlanes (chainOrder _) (Zideal a b) ((a+b+1)^2-1)) :
    ∃ S ∈ supports (a+b+1) a b, ∃ T ∈ supports (a+b+1) b a, F = pairPlane S T ∧
      distanceIdeal a b ≤ orbitIdeal _ (label S) (label T) := by
  obtain ⟨S,T,rfl⟩ := exists_pairPlane F
  obtain ⟨hc,hs⟩ := mem_standardPlanes.mp h
  obtain ⟨hu,hv⟩ := supports_of_top_plane hc hs
  exact ⟨S,hu,T,hv,rfl,distanceIdeal_le_orbitIdeal hu hv hs⟩

/-- In particular the signed matching lies in the least-distance
limit. This is the point needed in §5. The assertion concerns
vanishing of least forms, without asserting a polynomial path lift. -/
theorem signedMatching_mem_distanceLimit
    (hs : S ∈ supports (a+b+1) a b) (ht : T ∈ supports (a+b+1) b a)
    (h : StandardPlane (chainOrder _) (Zideal a b) (pairPlane S T)) :
    signedMatching _ (label S) (label T) ∈ weightLimit arrowLength (Zset a b) :=
  orbitPair_subset_of_distanceIdeal_le (distanceIdeal_le_orbitIdeal hs ht h)
    (signedMatching_mem_orbitPair _ _ _)

end SymFun.HookRibbon.Circular
