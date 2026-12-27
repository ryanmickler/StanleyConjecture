import StanleyConj.HookRibbonLiftFrontier

/-!
# The two forward lists respect the prescribed sites

We pass from the two common orders at the join to the full prefix tests
of *Interval bounds and changes of matching in the hook degeneration*,
unpublished `bdd_circular_intervals.md` at `52e4bc7`, §2, Lemma 3 and
§4, Lemma 6. The right block is tested by its reversed suffix.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a t : ℕ} {P : Finset (LSite p)} {E σ : Perm ℕ} {w : Bool → ℕ → ℕ}

/-- The full prefix of any order on the frontier contains the
prescribed number of letters above each threshold. -/
theorem countGE_end {n : ℕ} (out : ∀ z, n ≤ z → σ z = z) (q : ℕ) :
    countGE σ q n = n-q := by
  have inv (z : ℕ) (hz : n ≤ z) : σ.symm z = z := σ.symm_apply_eq.mpr (out z hz).symm
  exact (reindex_rows (perm_range inv) (fun i => if q ≤ i then 1 else 0)).trans
    (countGE_refl q n)

/-- Reading a terminal prefix backwards removes its letters from
the full count. The values of `f` are the rows in this reading. -/
theorem countGE_back (out : ∀ z, 2*p ≤ z → σ z = z) {f : ℕ → ℕ}
    (back : ∀ i < p, f i = σ.symm (2*p-1-i)+1-p) (s : ℕ) (ht : t ≤ p) :
    countGE σ (p+s) (2*p-t) + hits f (s+1) t = p-s := by
  induction t with
  | zero =>
    rw [Nat.sub_zero,countGE_end out]
    simp only [hits,range_zero,sum_empty]
    omega
  | succ t ih =>
    specialize ih (by omega)
    rw [show 2*p-t = 2*p-1-t+1 by omega,countGE_succ] at ih
    rw [show 2*p-(t+1) = 2*p-1-t by omega,hits_succ,back _ ht]
    split_ifs at ih ⊢ <;> omega

/-- Both prefix tests on the actual input lists, with no assumed
order on the blanks. -/
theorem cutList_prefix (ord : ∀ c, TargetOrder P a E c (w c))
    (fix : ∀ i, 2*p ≤ i → E i = i) (out : ∀ i, 2*p ≤ i → σ i = i)
    (front : ∀ i, σ.symm i = atFront p w i) (c : Bool) :
    PrefixLE p (cutList p E σ c) (exits P c) := by
  intro q hq n
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hq
  have fixed := cutList_fixed fix out c
  by_cases big : 2*p ≤ n
  · rw [countGE_end (n := n) (fun z hz => fixed z (big.trans hz)),
      countGE_end (σ := exits P c) (n := n) (fun z hz => sorted_fixed P c le_rfl (big.trans hz))]
  by_cases small : n ≤ p
  · have le := (ord (!c)).top (s+1) n small
    rw [hits_top,Bool.not_not] at le
    refine le_trans (le_of_eq ?_) le
    apply sum_congr rfl
    intro i hi
    have lt := (mem_range.mp hi).trans_le small
    rw [(cutList_letters (E := E) front c lt).1,Function.comp_apply,pairRow]
    split_ifs <;> omega
  have le := (ord c).right (s+1) (2*p-n) (by omega)
  have cap := hits_right P c s (show 2*p-n ≤ p by omega)
  have back : ∀ i < p, (pairRow p E c ∘ w c) i = (cutList p E σ c).symm (2*p-1-i)+1-p := by
    intro i hi
    rw [(cutList_letters front c hi).2]
    rfl
  have e := countGE_back fixed back s (show 2*p-n ≤ p by omega)
  rw [show 2*p-(2*p-n) = n by omega] at e cap
  omega

end SymFun.HookRibbon.Circular.Tours
