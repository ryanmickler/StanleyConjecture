import Mathlib.Algebra.Group.Torsion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# The inclusion equations above the middle level

Codex, `bdd_circular_heights.md` §2 after (4), and
`bdd_circular_chains.md` §2, Lemma 3, at 52e4bc7. We prove the needed
injectivity by differences. Subtract the values obtained by fixing one
slot to two distinct letters. Their difference satisfies the smaller
system with both letters removed. This works for any number of letters
strictly less than twice the number of slots, including the case of a
violation by more than one.
-/

namespace SymFun.HookRibbon.Circular

open Finset Function

variable {ι α V : Type*} [DecidableEq ι] [DecidableEq α] [AddCommGroup V]

/-- Relations on a function of labelled slots. Repeated entries give
zero, exchanging two slots leaves the value unchanged, and the sum over
the alphabet in any one slot vanishes for assignments in the alphabet. -/
structure InclusionRelations (S : Finset ι) (D : Finset α) (F : (ι → α) → V) : Prop where
  /-- The coefficients are supported on distinct letters. -/
  repeated : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x, x i = x j → F x = 0
  /-- Symmetry in any two active slots. -/
  swap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x a b,
    F (update (update x i a) j b) = F (update (update x i b) j a)
  /-- The incidence equation for the subset obtained by omitting one slot. -/
  contract : ∀ i ∈ S, ∀ x, (∀ j ∈ S, x j ∈ D) → ∑ a ∈ D, F (update x i a) = 0

variable {S : Finset ι} {D : Finset α} {F : (ι → α) → V}

/-- Deleting a slot and taking a difference at two letters removes
both letters from the incidence equations. Their two crossed terms
cancel by symmetry. -/
theorem InclusionRelations.difference (h : InclusionRelations S D F)
    {i : ι} (hi : i ∈ S) {a b : α} (ha : a ∈ D) (hb : b ∈ D) (hne : a ≠ b) :
    InclusionRelations (S.erase i) ((D.erase a).erase b)
      (fun x => F (update x i a) - F (update x i b)) := by
  constructor
  · intro j hj k hk hjk x hx
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    obtain ⟨hki,hk⟩ := mem_erase.mp hk
    have he (c : α) := h.repeated j hj k hk hjk (update x i c)
      (by rw [update_of_ne hji, update_of_ne hki, hx])
    exact sub_eq_zero.mpr ((he a).trans (he b).symm)
  · intro j hj k hk hjk x c d
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    obtain ⟨hki,hk⟩ := mem_erase.mp hk
    have he (e : α) : F (update (update (update x j c) k d) i e) =
        F (update (update (update x j d) k c) i e) := by
      rw [update_comm hki, update_comm hji, update_comm hki, update_comm hji]
      exact h.swap j hj k hk hjk _ c d
    exact congrArg₂ (· - ·) (he a) (he b)
  · intro j hj x hx
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    let G := fun c d => F (update (update x i c) j d)
    have hc (c : α) (hc : c ∈ D) : ∑ d ∈ D, G c d = 0 := by
      apply h.contract j hj
      intro k hk
      by_cases hki : k = i
      · simpa [hki]
      rw [update_of_ne hki]
      exact (mem_erase.mp (mem_erase.mp (hx k (mem_erase.mpr ⟨hki,hk⟩))).2).2
    have hz (c : α) : G c c = 0 := h.repeated i hi j hj hji.symm _
      (by rw [update_of_ne hji.symm, update_self, update_self])
    have hsum (c : α) (hc' : c ∈ D) :
        G c a + (G c b + ∑ d ∈ (D.erase a).erase b, G c d) = 0 := by
      rw [add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm,hb⟩),
        add_sum_erase _ _ ha, hc c hc']
    have h₁ := hsum a ha
    have h₂ := hsum b hb
    rw [hz, zero_add] at h₁
    rw [hz, zero_add] at h₂
    have hab : G a b = G b a := h.swap i hi j hj hji.symm x a b
    rw [hab] at h₁
    simp only [update_comm hji, sum_sub_distrib]
    exact sub_eq_zero.mpr (add_left_cancel (h₁.trans h₂.symm))

/-- **Injectivity of the inclusion equations.** Above the middle level
a symmetric function satisfying the deletion sums is zero. Only additive
torsion-freeness of the value group is needed. -/
theorem InclusionRelations.vanish [IsAddTorsionFree V] (h : InclusionRelations S D F)
    (hcard : D.card < 2 * S.card) (x : ι → α) (hx : ∀ i ∈ S, x i ∈ D) : F x = 0 := by
  induction S using Finset.strongInductionOn generalizing D F x with
  | _ S ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    by_cases hr : ∃ j ∈ S.erase i, x j = x i
    · obtain ⟨j,hj,hji⟩ := hr
      exact h.repeated j (mem_erase.mp hj).2 i hi (mem_erase.mp hj).1 x hji
    let T := D \ (S.erase i).image x
    have hiT : x i ∈ T := mem_sdiff.mpr ⟨hx i hi, fun he => hr (mem_image.mp he)⟩
    have hz : ∑ b ∈ T, F (update x i b) = 0 := by
      refine (sum_subset (sdiff_subset (s := D) (t := (S.erase i).image x)) ?_).trans
        (h.contract i hi x hx)
      intro b hb hnb
      have hmem : b ∈ (S.erase i).image x := by
        by_contra hn
        exact hnb (mem_sdiff.mpr ⟨hb,hn⟩)
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hmem
      exact h.repeated j (mem_erase.mp hj).2 i hi (mem_erase.mp hj).1 _
        (by rw [update_of_ne (mem_erase.mp hj).1, update_self])
    have he (b : α) (hb : b ∈ T) : F (update x i b) = F x := by
      by_cases hbi : b = x i
      · rw [hbi, update_eq_self]
      have ha := hx i hi
      have hbD := (mem_sdiff.mp hb).1
      have hc : ((D.erase (x i)).erase b).card < 2 * (S.erase i).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hbi,hbD⟩), card_erase_of_mem ha, card_erase_of_mem hi]
        have := card_pos.mpr (show (D.erase (x i)).Nonempty from ⟨b, mem_erase.mpr ⟨hbi,hbD⟩⟩)
        rw [card_erase_of_mem ha] at this
        omega
      have he := ih (S.erase i) (erase_ssubset hi) (h.difference hi ha hbD (Ne.symm hbi)) hc x
        (fun j hj => mem_erase.mpr ⟨fun h' => (mem_sdiff.mp hb).2 (mem_image.mpr ⟨j,hj,h'⟩),
          mem_erase.mpr ⟨fun h' => hr ⟨j,hj,h'⟩, hx j (mem_erase.mp hj).2⟩⟩)
      rw [update_eq_self, sub_eq_zero] at he
      exact he.symm
    rw [sum_congr rfl he, sum_const] at hz
    exact (nsmul_eq_zero_iff_right (card_pos.mpr ⟨_, hiT⟩).ne').mp hz

end SymFun.HookRibbon.Circular
