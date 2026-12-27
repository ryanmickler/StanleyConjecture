import StanleyConj.HookRibbonToursRidgeSlots

/-!
# The extra endpoints in an ordinary tour

In ordinary ranks a one-line repair has to avoid matching the
two extra endpoints. We derive this from the full circuit condition
in `mixed_hook_tours.md` at `6a9e64d`, §3, even before verifying the
size and the chain bounds of the new support. Only the exits of
the fixed blanks are needed.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv Equiv.Perm

variable {a b : ℕ} {F : Finset (Site (a+b+1))} {σ : Perm (Slot (a+b+1))}

/-- **Extra endpoints cannot be paired on the same line.** A pairing
on the first line would fix its extra blank. A pairing on the second
line would prevent a path from the first extra blank from ever
reaching the second. Both contradict the single circuit. -/
theorem extra_unpaired
    (hr : ReadsSlots (connect a b) F σ)
    (cy : σ.IsCycleOn (univ : Finset (Slot (a+b+1))))
    (fix : ∀ s i, i < a+b+1 → i ≠ (if s then b else a) →
      pos F s (length (a+b+1)) i = a+b+1+i)
    (s : Bool) :
    pos F s (length (a+b+1)) (if s then b else a) ≠ a+b+1+(if s then b else a) := by
  intro bad
  let p := a+b+1
  obtain ⟨u,hu⟩ := exists_read (p := p) false (i := a) (by unfold p; omega)
  obtain ⟨v,hv⟩ := exists_read (p := p) true (i := b) (by unfold p; omega)
  have path : σ.SameCycle u v := cy.2 (mem_univ u) (mem_univ v)
  cases s
  · have fixed : σ u = u := by
      apply read_injective
      rw [hr,hu]
      change connect a b false (pos F false (length p) a) = (false,a)
      change pos F false (length p) a = p+a at bad
      rw [bad]
      simp [connect,nextBlank,p]
      omega
    have e := path.eq_of_left fixed
    have := congrArg readSlot e
    rw [hu,hv] at this
    cases this
  · let stays (z : Slot p) := readSlot z = (false,a) ∨ p ≤ (readSlot z).2
    have step (z : Slot p) (hz : stays z) : stays (σ z) := by
      let t := (readSlot z).1
      let i := (readSlot z).2
      let j := pos F t (length p) i
      have bound : j < 2*p := pos_lt F t le_rfl (read_lt z)
      unfold stays
      rw [hr]
      change connect a b t j = (false,a) ∨ p ≤ (connect a b t j).2
      by_cases lt : j < p
      · right
        simp [connect,show j < a+b+1 from lt,p]
      have endpt : j = p+a ∧ t = false := by
        by_contra no
        have e : pos F t (length p) (j-p) = p+(j-p) := by
          by_cases he : j-p = (if t then b else a)
          · cases et : t
            · rw [et] at he
              change j-p = a at he
              exact (no ⟨by omega,et⟩).elim
            · rw [et] at he
              rw [he]
              exact bad
          exact fix t (j-p) (by omega) he
        have eq : j-p = i := (pos F t (length p)).injective (e.trans (by
          change p + (j-p) = j
          omega))
        rcases hz with hz | hz
        · have ht : t = false := congrArg Prod.fst hz
          have hi : i = a := congrArg Prod.snd hz
          exact no ⟨by omega,ht⟩
        · change p ≤ i at hz
          omega
      left
      rw [endpt.1,endpt.2]
      simp [connect,p,nextBlank]
      omega
    obtain ⟨n,hn⟩ := path.exists_nat_pow_eq
    have reach : stays ((σ^n) u) := by
      clear hn
      induction n with
      | zero => exact Or.inl hu
      | succ m ih =>
        rw [pow_succ',mul_apply]
        exact step _ ih
    rw [hn] at reach
    simp [stays,hv,p] at reach

end SymFun.HookRibbon.Circular.Tours
