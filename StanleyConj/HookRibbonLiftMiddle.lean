import StanleyConj.HookRibbonLiftSweep

/-!
# Common orders from prefix inequalities

A direct proof of the two-order step in *Interval bounds and changes of
matching in the hook degeneration*, unpublished
`bdd_circular_intervals.md` at `52e4bc7`, §2, Lemma 4 and §4, Lemma 6.
Undo a descent of the top maximum and transfer the comparison to the
opposite list. On returning, a swap of actual pairs in decreasing order
of their opposite letters restores the original lower bounds.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Equiv Finset

variable {n k t : ℕ} {σ ρ : Perm ℕ} {Y B : ℕ → ℕ}

/-- Threshold counts on a list of letters which may have ties. -/
def hits (f : ℕ → ℕ) (q t : ℕ) :=
  ∑ i ∈ range t, if q ≤ f i then 1 else 0

/-- Increment of a prefix count. -/
theorem hits_succ (f : ℕ → ℕ) (q t : ℕ) :
    hits f q (t+1) = hits f q t + if q ≤ f t then 1 else 0 :=
  sum_range_succ _ _

/-- Swapping adjacent letters changes just the prefix separating them. -/
theorem hits_swap (f : ℕ → ℕ) (q k : ℕ) (ne : t ≠ k+1) :
    hits (f ∘ swap k (k+1)) q t = hits f q t := by
  have low (m : ℕ) (hm : m ≤ k) : hits (f ∘ swap k (k+1)) q m = hits f q m := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [Function.comp_apply,swap_apply_of_ne_of_ne (by omega) (by omega)]
  by_cases le : t ≤ k
  · exact low _ le
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show k+2 ≤ t by omega)
  clear le ne
  induction d with
  | zero =>
    simp only [Nat.add_zero,hits_succ,low k le_rfl,Function.comp_apply,
      swap_apply_left,swap_apply_right]
    omega
  | succ d ih =>
    rw [← Nat.add_assoc (k+2) d 1,hits_succ,hits_succ,ih,Function.comp_apply,
      swap_apply_of_ne_of_ne (by omega) (by omega)]

/-- The top maximum `σ` sends the ordered top letters to positions.
For an opposite threshold `y`, the first `x` top letters can supply
at most `hits Y y x` of the required opposite letters. -/
def PrefixTest (n : ℕ) (σ : Perm ℕ) (Y B : ℕ → ℕ) : Prop :=
  ∀ x ≤ n, ∀ y t, t ≤ n → hits B y t ≤ countGE σ x t + hits Y y x

/-- An increasing comparison gives the least possible split prefix
on the opposite list, at every threshold at once. -/
def lowFirst (B : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
  if B (k+1) < B k then B ∘ swap k (k+1) else B

/-- Undo a top descent and apply the opposite comparison. The two
neighbouring inequalities control the new middle prefix. -/
theorem PrefixTest.transfer (h : PrefixTest n σ Y B) (hk : k+1 < n) :
    PrefixTest n (σ.trans (swap k (k+1))) Y (lowFirst B k) := by
  intro x hx y t ht
  by_cases mid : t = k+1
  · subst t
    have l := h x hx y k (by omega)
    have r := h x hx y (k+2) (by omega)
    simp only [hits_succ,countGE_succ] at r
    rw [countGE_succ,countGE_swap _ _ _ (by omega)]
    simp only [symm_trans_apply,symm_swap,swap_apply_left]
    unfold lowFirst
    split
    · rw [hits_succ,hits_swap _ _ _ (by omega),Function.comp_apply,swap_apply_left]
      split_ifs at r ⊢ <;> omega
    · rw [hits_succ]
      split_ifs at r ⊢ <;> omega
  rw [countGE_swap _ _ _ mid]
  unfold lowFirst
  split
  · rw [hits_swap _ _ _ mid]; exact h x hx y t ht
  · exact h x hx y t ht

/-- The three conditions for an admissible common order. The last
one prevents an unnecessary pair of inversions at the two ends. -/
structure CommonOrder (n : ℕ) (σ : Perm ℕ) (Y B : ℕ → ℕ) (ρ : Perm ℕ) : Prop where
  /-- Only the chosen block moves. -/
  fixed : ∀ i, n ≤ i → ρ i = i
  /-- Upper bounds in top order. -/
  upper : PrefixLE 0 ρ σ
  /-- Lower bounds in the reverse of the other frontier order. -/
  lower : ∀ q t, t ≤ n → hits B q t ≤ hits (Y ∘ ρ.symm) q t
  /-- Equal comparisons at the two ends hold at the join. -/
  shortest : ∀ i j, i < j → j < n → Y j ≤ Y i → ρ i < ρ j

/-- Either choice at a top descent respects the original upper bound. -/
theorem restore_upper (desc : σ.symm (k+1) < σ.symm k)
    (h : PrefixLE 0 ρ (σ.trans (swap k (k+1)))) (d : Bool) :
    PrefixLE 0 (if d then ρ.trans (swap k (k+1)) else ρ) σ := by
  intro q hq t
  have outside (m : ℕ) (hm : m ≠ k+1) :
      countGE (if d then ρ.trans (swap k (k+1)) else ρ) q m ≤ countGE σ q m := by
    have le := h q hq m
    rw [countGE_swap _ _ _ hm] at le
    split
    · rw [countGE_swap _ _ _ hm]; exact le
    · exact le
  by_cases eq : t = k+1
  · subst t
    apply (countGE_bound _ _ _).trans
    have l := outside k (by omega)
    have r := outside (k+2) (by omega)
    have e := countGE_compare σ k hq
    rw [compareAt,ite_eq_right (by omega : ¬ (0 ≤ σ.symm (k+1) ∧ σ.symm k < σ.symm (k+1)))] at e
    exact (min_le_min (Nat.add_le_add_right l 1) r).trans e.ge
  exact outside t eq

/-- A decreasing comparison on the paired letters suffices for the
original lower bounds after transferring one comparison. -/
theorem restore_lower {f : ℕ → ℕ} (hk : k+1 < n)
    (h : ∀ q t, t ≤ n → hits (lowFirst B k) q t ≤ hits f q t)
    (q t : ℕ) (ht : t ≤ n) :
    hits B q t ≤ hits (if f k < f (k+1) then f ∘ swap k (k+1) else f) q t := by
  have outside (m : ℕ) (hm : m ≠ k+1) (le : m ≤ n) : hits B q m ≤ hits f q m := by
    have bound := h q m le
    unfold lowFirst at bound
    split at bound
    · rwa [hits_swap _ _ _ hm] at bound
    · exact bound
  by_cases mid : t = k+1
  · subst t
    have l := outside k (by omega) (by omega)
    have r := outside (k+2) (by omega) (by omega)
    simp only [hits_succ] at r
    split
    · rw [hits_succ,hits_succ,hits_swap _ _ _ (by omega),Function.comp_apply,swap_apply_left]
      split_ifs at r ⊢ <;> omega
    · rw [hits_succ,hits_succ]
      split_ifs at r ⊢ <;> omega
  split
  · rw [hits_swap _ _ _ mid]; exact outside t mid ht
  · exact outside t mid ht

/-- Move back through a top descent, choosing the order by the other
list. An agreeing comparison can never be reversed by this choice. -/
theorem CommonOrder.restore (h : CommonOrder n (σ.trans (swap k (k+1))) Y (lowFirst B k) ρ)
    (hk : k+1 < n) (desc : σ.symm (k+1) < σ.symm k) :
    ∃ π, CommonOrder n σ Y B π := by
  let f := Y ∘ ρ.symm
  let d := decide (f k < f (k+1))
  let π := if d then ρ.trans (swap k (k+1)) else ρ
  refine ⟨π,?_,restore_upper desc h.upper d,?_,?_⟩
  · intro i hi
    unfold π
    split
    · rw [trans_apply,h.fixed i hi,swap_apply_of_ne_of_ne (by omega) (by omega)]
    · exact h.fixed _ hi
  · intro q t ht
    have eq : Y ∘ π.symm = if f k < f (k+1) then f ∘ swap k (k+1) else f := by
      unfold π d
      simp only [decide_eq_true_eq]
      split
      · ext i; simp [f]
      · rfl
    rw [eq]
    exact restore_lower hk h.lower q t ht
  intro i j ij hj y
  have ord := h.shortest _ _ ij hj y
  unfold π d
  simp only [decide_eq_true_eq]
  split
  next lt =>
    have no : ρ i = k → ρ j ≠ k+1 := by
      intro l r
      rw [← r,← l] at lt
      simp only [f,Function.comp_apply,symm_apply_apply] at lt
      omega
    simp only [trans_apply,swap_apply_def]
    split_ifs <;> omega
  next => exact ord

/-- An order supported on the first `n` positions is the identity
unless it has an adjacent descent there. -/
theorem identity_or_descent (fix : ∀ i, n ≤ i → σ i = i) :
    σ = Equiv.refl _ ∨ ∃ k, k+1 < n ∧ σ.symm (k+1) < σ.symm k := by
  by_cases h : ∃ k, k+1 < n ∧ σ.symm (k+1) < σ.symm k
  · exact .inr h
  push Not at h
  have inc : StrictMono σ.symm := by
    apply strictMono_nat_of_lt_succ
    intro i
    have ne := σ.symm.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self i))
    by_cases lo : i+1 < n
    · exact lt_of_le_of_ne (h i lo) ne
    have eq : σ.symm (i+1) = i+1 := σ.symm_apply_eq.mpr (fix _ (by omega)).symm
    rw [eq]
    by_contra! lt
    have e := fix (σ.symm i) (by omega)
    rw [apply_symm_apply] at e
    omega
  left
  ext i
  have le := inc.id_le (σ i)
  rw [symm_apply_apply] at le
  have inv : StrictMono σ := by
    intro u v uv
    by_contra! e
    have := inc.monotone e
    simp only [symm_apply_apply] at this
    omega
  exact (inv.id_le i).antisymm le |>.symm

/-- **Two-order comparison lemma.** Given the upper maximum on the
top side and the opposite lower list, the mixed threshold tests give
a common order preserving all comparisons on which the two lists
agree. This holds for any block size and repeated threshold values. -/
theorem PrefixTest.common_order (h : PrefixTest n σ Y B)
    (fix : ∀ i, n ≤ i → σ i = i) : ∃ ρ, CommonOrder n σ Y B ρ := by
  induction σ using WellFounded.induction (measure (fun π : Perm ℕ => inversions π n)).wf generalizing B with
  | h σ ih =>
    rcases identity_or_descent fix with e|⟨k,hk,desc⟩
    · subst σ
      refine ⟨Equiv.refl _,fun _ _ => rfl,fun _ _ _ => le_rfl,?_,fun _ _ lt _ _ => lt⟩
      intro q t ht
      change hits B q t ≤ hits Y q t
      simpa only [countGE_refl,Nat.sub_self,Nat.zero_add] using h t ht q t ht
    have less : inversions (σ.trans (swap k (k+1))) n < inversions σ n := by
      have := undo_inversions hk desc
      omega
    obtain ⟨ρ,good⟩ := ih (σ.trans (swap k (k+1))) less (h.transfer hk) (by
      intro i hi
      rw [trans_apply,fix i hi,swap_apply_of_ne_of_ne (by omega) (by omega)])
    exact good.restore hk desc

end SymFun.HookRibbon.Circular.Tours
