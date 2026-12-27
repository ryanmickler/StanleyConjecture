import StanleyConj.HookRibbonCommonTight

/-!
# Removing a coloop in the common-complement problem

See `rank_descent.md` at `ded2ba2`, “Cyclic bounds and induction”.
Removing a coloop preserves the positroid basis test on the smaller
circle. Neither prescribed partition loses a block if another point
remains. The common complement extends by one singleton at the coloop.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A B : Finset ℕ} {R : Finset ℕ → ℕ} {k i : ℕ} {x t : ℕ → ℕ}

/-- In every subset containing a coloop, its deletion costs one
unit of rank. -/
theorem Positroid.coloop_rank (h : Positroid A k R) (hi : i ∈ A)
    (drop : R (A.erase i) < k) (sub : B ⊆ A) (hb : i ∈ B) :
    R (B.erase i) + 1 = R B := by
  have lt := h.toRank.insert_strict_of_subset (i := i) (erase_subset_erase i sub)
    (by rw [insert_erase hi,h.full]; exact drop)
  have le := h.unit.insert_le (B.erase i) i
  rw [insert_erase hb] at lt le
  omega

/-- Delete a coloop in the cyclic basis criterion. Adjoining the
coloop to a proposed basis satisfies every original bound, since
the test on the remaining points is a test on the smaller circle. -/
theorem Positroid.erase_coloop (h : Positroid A k R) (hi : i ∈ A)
    (drop : R (A.erase i) < k) : Positroid (A.erase i) (R (A.erase i)) R := by
  refine ⟨h.toRank,rfl,h.unit,h.empty,?_⟩
  intro B sub size test
  have ni : i ∉ B := fun e => notMem_erase _ _ (sub e)
  have rank := h.coloop_rank hi drop (Subset.refl A) hi
  rw [h.full] at rank
  have e : (insert i B).card = k := by rw [card_insert_of_notMem ni,size,rank]
  have full := h.test (insert i B) (insert_subset hi (sub.trans (erase_subset ..))) e
  have le : k ≤ R (insert i B) := by
    apply full
    intro I c
    have q := test _ (c.restrict (erase_subset i A))
    have eq : B ∩ (I ∩ A.erase i) = B ∩ I := by
      rw [← inter_assoc,inter_eq_left.mpr (inter_subset_left.trans sub)]
    rw [eq] at q
    by_cases m : i ∈ I
    · have ee : I ∩ A.erase i = I.erase i := by
        ext z
        simp only [mem_inter,mem_erase]
        exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,c.1 h.2⟩⟩
      rw [ee] at q
      rw [insert_inter_of_mem m,card_insert_of_notMem (fun g => ni (mem_inter.mp g).1),
        ← h.coloop_rank hi drop c.1 m]
      exact Nat.add_le_add_right q 1
    · rw [insert_inter_of_notMem m]
      exact q.trans (h.mono inter_subset_left)
  have := h.unit.insert_le B i
  omega

/-- The prescribed partition retains every block on deleting a
coloop, provided at least one point remains. -/
theorem RankTest.erase_coloop (h : RankTest A R t) (hi : i ∈ A) (ne : (A.erase i).Nonempty)
    (drop : R (A.erase i) < k) (size : k + count t A = A.card + 1) :
    count t (A.erase i) = count t A := by
  have := h _ (erase_subset i A) ne
  have := card_erase_add_one hi
  have le : count t (A.erase i) ≤ count t A := card_le_card (image_mono t (erase_subset ..))
  omega

/-- Insert i with its own block name, using positive names for
the original blocks. -/
def singletonAt (i : ℕ) (x : ℕ → ℕ) (z : ℕ) := if z = i then 0 else x z + 1

/-- A new singleton creates no crossing, regardless of its position
in the cyclic order. -/
theorem NC.with_singleton (h : NC (A.erase i) x) : NC A (singletonAt i x) := by
  have eq {u v : ℕ} (l : u < v) (e : singletonAt i x u = singletonAt i x v) :
      u ≠ i ∧ v ≠ i ∧ x u = x v := by
    unfold singletonAt at e
    split at e <;> split at e <;> omega
  intro a b c d ha hb hc hd ab bc cd ac bd
  obtain ⟨na,nc,ac'⟩ := eq (ab.trans bc) ac
  obtain ⟨nb,nd,bd'⟩ := eq (bc.trans cd) bd
  have e := h (mem_erase.mpr ⟨na,ha⟩) (mem_erase.mpr ⟨nb,hb⟩)
    (mem_erase.mpr ⟨nc,hc⟩) (mem_erase.mpr ⟨nd,hd⟩) ab bc cd ac' bd'
  simp [singletonAt,na,nb,e]

/-- On any subset, the singleton contributes precisely its membership
indicator to the number of blocks. -/
theorem count_singletonAt (i : ℕ) (x : ℕ → ℕ) (B : Finset ℕ) :
    count (singletonAt i x) B = count x (B.erase i) + if i ∈ B then 1 else 0 := by
  have same : (B.erase i).image (singletonAt i x) = ((B.erase i).image x).image Nat.succ := by
    rw [image_image]
    exact image_congr fun z hz => by simp [singletonAt,(mem_erase.mp hz).1]
  unfold count
  by_cases m : i ∈ B
  · have e : B.image (singletonAt i x) = insert 0 ((B.erase i).image (singletonAt i x)) := by
      conv => lhs; rw [← insert_erase m,image_insert]
      simp [singletonAt]
    rw [ite_eq_left m,e,same,card_insert_of_notMem (by simp),card_image_of_injective _ Nat.succ_injective]
  · rw [erase_eq_of_notMem m] at same
    rw [ite_eq_right m,erase_eq_of_notMem m]
    rw [same,card_image_of_injective _ Nat.succ_injective,add_zero]

end SymFun.HookRibbon.Circle
