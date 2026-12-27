import StanleyConj.HookRibbonInitialPrefixInterval

/-!
# Dimension of the prefix intervals

Codex, `bdd_circular_heights.md` §4 (9), at 52e4bc7. The number of sites
of an upper endpoint is obtained by summing diagonal increments.
Complementary edges make the total independent of the rank split and the
support.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset

variable {p a b : ℕ} {S : Finset (NCoord (a+b+1))}

/-- Telescoping a sum along one coordinate of a grid with zero boundary. -/
theorem prefix_shift_sum (p : ℕ) (f : ℕ → ℕ) (h : f 0 = 0) :
    ∑ i : Fin p, f (i.val+1) = (∑ i : Fin p, f i.val) + f p := by
  have he := (Fin.sum_univ_succ (fun i : Fin (p+1) => f i.val)).symm.trans
    (Fin.sum_univ_castSucc (fun i : Fin (p+1) => f i.val))
  simpa [h] using he

/-- The count of the unit diagonal increases of one completed height. -/
theorem HeightGrid.card {h : ℕ → ℕ → ℕ} (hh : HeightGrid p h) :
    (∑ i : Fin p, ∑ j : Fin p, if h (i.val+1) (j.val+1) = h i j + 1 then 1 else 0) =
      (∑ i : Fin p, h i p) + (∑ j : Fin p, h p j) + h p p := by
  have he (i j : Fin p) :
      (if h (i.val+1) (j.val+1) = h i j + 1 then 1 else 0) + h i j = h (i.val+1) (j.val+1) := by
    have h₁ := (hh.fst _ _ i.isLt j.isLt.le).trans (hh.snd _ _ i.isLt j.isLt)
    have h₂ := hh.diag _ _ i.isLt j.isLt
    split <;> omega
  have ht : (∑ i : Fin p, ∑ j : Fin p, h (i.val+1) j) =
      (∑ i : Fin p, ∑ j : Fin p, h i j) + ∑ j : Fin p, h p j :=
    prefix_shift_sum p (fun i => ∑ j : Fin p, h i j)
      (sum_eq_zero fun j _ => hh.left _ j.isLt.le)
  have hu (i : Fin p) : (∑ j : Fin p, h (i.val+1) (j.val+1)) =
      (∑ j : Fin p, h (i.val+1) j) + h (i.val+1) p :=
    prefix_shift_sum p _ (hh.right _ i.isLt)
  apply Nat.add_right_cancel (m := ∑ i : Fin p, ∑ j : Fin p, h i j)
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib,he,hu]
  rw [sum_add_distrib,ht,prefix_shift_sum p (fun i => h i p) (hh.left _ le_rfl),sum_add_distrib]
  omega

/-- Coordinates are indexed once by their block, source and target. -/
def prefixCoordEquiv (p : ℕ) : Bool × Fin p × Fin p ≃ NCoord p where
  toFun c := lineEntry true c.1 c.2.1 c.2.2
  invFun c := match c with
    | .A j i => (false,i,j)
    | .B j i => (true,i,j)
  left_inv := by rintro ⟨(_|_),i,j⟩ <;> rfl
  right_inv c := by cases c <;> rfl

/-- Adding the two block counts gives the cardinality in matrix coordinates. -/
theorem card_prefixSites (p : ℕ) (P Q : ℕ → ℕ → Prop) [DecidableRel P] [DecidableRel Q] :
    (prefixSites p P Q).card =
      (∑ i : Fin p, ∑ j : Fin p, if P i j then 1 else 0) +
      (∑ i : Fin p, ∑ j : Fin p, if Q i j then 1 else 0) := by
  classical
  let w (c : NCoord p) : ℕ := if c ∈ prefixSites p P Q then 1 else 0
  have he : (∑ c, w c) = (prefixSites p P Q).card := by
    simp [w]
  rw [← he,← Equiv.sum_comp (prefixCoordEquiv p) w,Fintype.sum_prod_type,Fintype.sum_bool,
    add_comm]
  simp only [Fintype.sum_prod_type]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> apply sum_congr rfl <;> intro j _
  · have hm : NCoord.A j i ∈ prefixSites p P Q ↔ P i j := by
      unfold prefixSites
      rw [mem_filter]
      exact and_iff_right (mem_univ _)
    change (if NCoord.A j i ∈ prefixSites p P Q then 1 else 0) = _
    simp [hm]
  · have hm : NCoord.B j i ∈ prefixSites p P Q ↔ Q i j := by
      unfold prefixSites
      rw [mem_filter]
      exact and_iff_right (mem_univ _)
    change (if NCoord.B j i ∈ prefixSites p P Q then 1 else 0) = _
    simp [hm]

/-- **Equation (9).** Every upper endpoint has exactly p²−1 sites. -/
theorem PrefixFace.card_top (hs : PrefixFace a b S) :
    (prefixTop a b S).card = (a+b+1)^2-1 := by
  classical
  unfold prefixTop permittedSite
  rw [card_prefixSites,(firstGrid_grid a b S).card,hs.second_grid.card,
    hs.corners.1,hs.corners.2]
  have he : (∑ i : Fin (a+b+1), firstGrid a b S i (a+b+1)) +
      (∑ i : Fin (a+b+1), secondGrid a b S (a+b+1) i) =
      ∑ i : Fin (a+b+1), i.val := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (hs.edges i.isLt).1
  have hf : (∑ i : Fin (a+b+1), firstGrid a b S (a+b+1) i) +
      (∑ i : Fin (a+b+1), secondGrid a b S i (a+b+1)) =
      ∑ i : Fin (a+b+1), i.val := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (hs.edges i.isLt).2
  have ht : (∑ i : Fin (a+b+1), i.val) * 2 = (a+b+1) * (a+b) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id_mul_two,Nat.add_sub_cancel]
  rw [show (a+b+1)^2 = (a+b+1)*(a+b)+(a+b)+1 by ring]
  omega

/-- In particular the prefix supports all have size at most p²−1. -/
theorem prefixFaces_card_le (hs : S ∈ prefixFaces a b) : S.card ≤ (a+b+1)^2-1 :=
  (card_le_card (prefix_between a b S).2).trans (mem_prefixFaces.mp hs).card_top.le

/-- The interval representatives are exactly the prefix faces attaining the size bound. -/
theorem mem_prefixFacets_iff_card :
    S ∈ prefixFacets a b ↔ S ∈ prefixFaces a b ∧ S.card = (a+b+1)^2-1 := by
  rw [mem_prefixFacets,mem_prefixFaces]
  exact and_congr_right fun hs => ⟨fun he => he ▸ hs.card_top,
    fun he => (eq_of_subset_of_card_le (prefix_between a b S).2
      (hs.card_top.trans he.symm).le).symm⟩

end SymFun.HookRibbon.Circular
