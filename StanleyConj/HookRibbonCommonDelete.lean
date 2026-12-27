import StanleyConj.HookRibbonCommonColoop

/-!
# The singleton step of common-complement induction

In the coloop case of `rank_descent.md` at `ded2ba2` the two given partitions have
unchanged counts after deletion. Add the same singleton to the smaller common
complement for both of them.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A : Finset ℕ} {R : Finset ℕ → ℕ} {k i : ℕ} {x t : ℕ → ℕ}

/-- The family on deleting a coloop extends by a singleton. On
sets containing i both the block count and the rank increase by one. -/
theorem Family.add_coloop (f : Family (A.erase i) (R (A.erase i)) R x)
    (h : Positroid A k R) (hi : i ∈ A) (drop : R (A.erase i) < k) :
    Family A k R (singletonAt i x) := by
  refine ⟨f.1.with_singleton,?_,?_⟩
  · rw [count_singletonAt,ite_eq_left hi,f.2.1,h.coloop_rank hi drop (Subset.refl A) hi,h.full]
  intro B sub
  rw [count_singletonAt]
  have le := f.2.2 _ (erase_subset_erase i sub)
  by_cases m : i ∈ B
  · rw [ite_eq_left m,← h.coloop_rank hi drop sub m]
    exact Nat.add_le_add_right le 1
  · rw [ite_eq_right m,add_zero]
    exact le.trans (h.mono (erase_subset ..))

/-- Adding a singleton on the moving side preserves connectivity
when every block of the fixed side is already represented. -/
theorem Joined.add_singleton (h : Joined (A.erase i) t x)
    (same : count t (A.erase i) = count t A) :
    Joined A t (singletonAt i x) := by
  have e : (A.erase i).image t = A.image t :=
    eq_of_subset_of_card_le (image_mono t (erase_subset ..)) same.ge
  intro P ht hx a ha b hb
  have lift (z : ℕ) (hz : z ∈ A) : ∃ w ∈ A.erase i, P z ↔ P w := by
    obtain ⟨w,hw,eq⟩ := mem_image.mp (e.symm ▸ mem_image_of_mem t hz : t z ∈ (A.erase i).image t)
    exact ⟨w,hw,ht hz (mem_erase.mp hw).2 eq.symm⟩
  obtain ⟨v,hv,pv⟩ := lift a ha
  obtain ⟨w,hw,pw⟩ := lift b hb
  refine pv.trans ((h P ?_ ?_ v hv w hw).trans pw.symm)
  · exact fun _ _ r s => ht (mem_erase.mp r).2 (mem_erase.mp s).2
  · intro u v hu hv eq
    apply hx (mem_erase.mp hu).2 (mem_erase.mp hv).2
    simp [singletonAt,(mem_erase.mp hu).1,(mem_erase.mp hv).1,eq]

/-- **Coloop reduction.** With at least two points it suffices
to solve the common-complement problem on the deletion. -/
theorem commonRank_of_coloop (h : Positroid A k R) (hi : i ∈ A)
    (ne : (A.erase i).Nonempty) (drop : R (A.erase i) < k)
    (ih : CommonRankSuffices (A.erase i) (R (A.erase i)) R) :
    CommonRankSuffices A k R := by
  intro t u st su ht hu
  have et := ht.erase_coloop hi ne drop st
  have eu := hu.erase_coloop hi ne drop su
  have rank := h.coloop_rank hi drop (Subset.refl A) hi
  rw [h.full] at rank
  have := card_erase_add_one hi
  obtain ⟨x,v,w⟩ := ih t u (by omega) (by omega)
    (fun _ sub => ht _ (sub.trans (erase_subset ..)))
    (fun _ sub => hu _ (sub.trans (erase_subset ..)))
  have f := v.1.add_coloop h hi drop
  exact ⟨_,⟨f,st,v.2.2.add_singleton et⟩,f,su,w.2.2.add_singleton eu⟩

/-- **Initial step.** On the empty circle the two counts cannot
sum to one. On a singleton the unique partition is the required
complement whenever the hypotheses hold. -/
theorem commonRank_of_small (h : Positroid A k R) (small : A.card ≤ 1) :
    CommonRankSuffices A k R := by
  intro t u st su ht hu
  rcases eq_empty_or_nonempty A with e|ne
  · subst A
    have := h.full
    simp [h.empty] at this
    simp [count,← this] at st
  obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm small (card_pos.mpr ne))
  have eq : k = 1 := by simpa [count] using st
  have f : Family {i} k R id := by
    refine ⟨?_,by simp [count,eq],?_⟩
    · intro a b c d ha hb hc hd ab
      simp only [mem_singleton] at ha hb
      omega
    · intro B sub
      rcases eq_empty_or_nonempty B with e|n
      · simp [e,count]
      have e := eq_of_subset_of_card_le sub (by simpa using card_pos.mpr n)
      rw [e,h.full,eq]
      simp [count]
  have j (x : ℕ → ℕ) : Joined {i} x id := by
    intro P _ _ a ha b hb
    simp only [mem_singleton] at ha hb
    rw [ha,hb]
  exact ⟨_,⟨f,st,j t⟩,f,su,j u⟩

end SymFun.HookRibbon.Circle
