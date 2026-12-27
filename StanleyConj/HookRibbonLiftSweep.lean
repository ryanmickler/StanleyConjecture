import StanleyConj.HookRibbonLiftRidge

/-!
# Realizing a dominated exit list by a reduced square word

GPT Astra 6.3, *Interval bounds and changes of matching in the hook
degeneration*, unpublished `bdd_circular_intervals.md` at `52e4bc7`, §2,
Lemma 3. Only the physical thresholds are compared. The target must
preserve the order of the blanks, including the extra one.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv Connected

variable {p i j k t : ℕ} {P : Finset (LSite p)} {σ τ : Perm ℕ} {c : Bool}

/-- At every physical threshold the initial prefix sums of the first
permutation are bounded by the corresponding sums of the second. -/
def PrefixLE (p : ℕ) (σ τ : Perm ℕ) : Prop :=
  ∀ q, p ≤ q → ∀ n, countGE σ q n ≤ countGE τ q n

/-- The empty word can dominate only the identity among orders with
increasing blanks. The first displaced letter would otherwise be
a physical letter larger than its position. -/
theorem PrefixLE.initial (h : PrefixLE p σ (Equiv.refl _))
    (bl : ∀ i j, i < j → j < p → σ i < σ j) :
    σ = Equiv.refl _ := by
  ext i
  change σ i = i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let j := σ.symm i
    have e : σ j = i := σ.apply_symm_apply i
    have ge : i ≤ j := by
      by_contra! lt
      exact lt.ne ((ih j lt).symm.trans e)
    rcases ge.eq_or_lt with eq|lt
    · rwa [← eq] at e
    by_cases low : j < p
    · have l := bl i j lt low
      rw [e] at l
      exact (l.ne (σ.injective (ih _ l))).elim
    have le := h j (by omega) (i+1)
    rw [countGE_refl,countGE_succ,ite_eq_left (le_refl (σ.symm i))] at le
    omega

/-- Undoing the comparison on a descent gives a prefix vector
dominated by the old one. An ascent can be left unchanged. -/
theorem PrefixLE.undo (h : PrefixLE p σ (compareAt p k τ)) :
    PrefixLE p (if σ.symm (k+1) < σ.symm k then σ.trans (swap k (k+1)) else σ) τ := by
  intro q hq n
  have outside (m : ℕ) (hm : m ≠ k+1) : countGE σ q m ≤ countGE τ q m := by
    have le := h q hq m
    unfold compareAt at le
    split at le
    · rwa [countGE_swap _ _ _ hm] at le
    · exact le
  by_cases mid : n = k+1
  · subst n
    have l := outside k (by omega)
    have r := outside (k+2) (by omega)
    simp only [countGE_succ] at r
    split
    · rw [countGE_succ,countGE_swap _ _ _ (by omega),countGE_succ]
      simp only [symm_trans_apply,symm_swap,swap_apply_left]
      split_ifs at r ⊢ <;> omega
    · rw [countGE_succ,countGE_succ]
      split_ifs at r ⊢ <;> omega
  split
  · rw [countGE_swap _ _ _ mid]; exact outside n mid
  · exact outside n mid

/-- Undoing an adjacent descent cannot reverse two ordered blanks. -/
theorem undo_blanks (bl : ∀ i j, i < j → j < p → σ i < σ j)
    (desc : σ.symm (k+1) < σ.symm k) :
    ∀ i j, i < j → j < p → σ.trans (swap k (k+1)) i < σ.trans (swap k (k+1)) j := by
  intro i j ij hj
  have h := bl _ _ ij hj
  have no : σ i = k → σ j ≠ k+1 := by
    intro l r
    rw [← r,← l,symm_apply_apply,symm_apply_apply] at desc
    omega
  simp only [trans_apply,swap_apply_def]
  split_ifs <;> omega

/-- Restoring an undone descent adds exactly one inversion. -/
theorem undo_inversions (hk : k+1 < i) (h : σ.symm (k+1) < σ.symm k) :
    inversions (σ.trans (swap k (k+1))) i + 1 = inversions σ i := by
  have step := inversions_swap (σ.trans (swap k (k+1))) hk (by simpa using h)
  simpa [Equiv.trans_assoc] using step.symm

/-- Forward sweeps that make the same decisions before a cut agree
at that cut. -/
theorem run_agrees {C D : Decisions} (h : ∀ i < t, C c i = D c i) :
    run p C c t = run p D c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,h t (by omega),ih (fun i hi => h i (by omega))]

/-- **Reduced subword criterion, sufficiency.** Any list with ordered
blanks satisfying all physical prefix comparisons after the first
`t` letters has a realization respecting the prescribed sites.
The number of crossings is its inversion count. -/
theorem realize_prefix (ht : t ≤ p*p) (bl : ∀ i j, i < j → j < p → σ i < σ j)
    (h : PrefixLE p σ (sorted P c t)) :
    ∃ C : Decisions, Keeps P C ∧ run p C c t = σ ∧
      inversions σ (2*p) + (∑ i ∈ range t, (C c i).toNat) = t := by
  induction t generalizing σ with
  | zero =>
    have e := h.initial bl
    subst σ
    exact ⟨fun _ _ => true, fun _ _ _ => rfl, rfl, by simp [inversions_refl]⟩
  | succ t ih =>
    let k := lower p t
    obtain ⟨τ,d,hτ,bτ,back,score,keep⟩ :
        ∃ (τ : Perm ℕ) (d : Bool), PrefixLE p τ (sorted P c t) ∧
          (∀ i j, i < j → j < p → τ i < τ j) ∧
          (if d then τ else τ.trans (swap k (k+1))) = σ ∧
          inversions σ (2*p) + d.toNat = inversions τ (2*p) + 1 ∧
          (contactAt P c t → d) := by
      rw [sorted] at h
      cases he : contactAt P c t with
      | true =>
        rw [ite_eq_left he] at h
        exact ⟨σ,true,h,bl,rfl,rfl,fun _ => rfl⟩
      | false =>
        rw [ite_eq_right (by simp [he])] at h
        have u := h.undo
        by_cases desc : σ.symm (k+1) < σ.symm k
        · rw [ite_eq_left desc] at u
          have hk : k+1 < 2*p := lower_bound (p := p) (t := t) (by unfold length; omega)
          exact ⟨_,false,u,undo_blanks bl desc,by simp [k,Equiv.trans_assoc],
            (undo_inversions hk desc).symm,by simp⟩
        rw [ite_eq_right desc] at u
        exact ⟨σ,true,u,bl,rfl,rfl,fun _ => rfl⟩
    obtain ⟨C,hC,out,inv⟩ := ih (by omega) bτ hτ
    let D : Decisions := fun e i => if e = c ∧ i = t then d else C e i
    have old (i : ℕ) (hi : i < t) : D c i = C c i := by simp [D,hi.ne]
    have last : D c t = d := by simp [D]
    refine ⟨D,?_,?_,?_⟩
    · intro e i site
      unfold D
      split
      next eq => exact keep (by rwa [← eq.1,← eq.2])
      next => exact hC e i site
    · rw [run,last,run_agrees old,out]
      exact back
    · have same : (∑ i ∈ range t, (D c i).toNat) = ∑ i ∈ range t, (C c i).toNat :=
        sum_congr rfl fun i hi => congrArg Bool.toNat (old _ (mem_range.mp hi))
      rw [sum_range_succ,last,same]
      omega

end SymFun.HookRibbon.Circular.Tours
