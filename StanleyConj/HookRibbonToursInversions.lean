import StanleyConj.HookRibbonToursSorting

/-!
# Inversions and actual swaps in one sorting grid

We prove the crossing count behind Lemma 4, equation (6) of Codex's
unpublished `bdd_circular_chains.md`, §3 at `52e4bc7`. The number of
inversions in the final word is bounded above by the number of empty
cells. Equality forces the permutation to agree with the forward grid of
compulsory swaps, as required in `bdd_circular_ridges.md`, §3 at the
same commit.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p t n k : ℕ} {S : Finset (LSite p)} {c : Bool}

/-- The number of inversions among the first `n` positions. Each position
counts the larger inputs preceding it. -/
def inversions (σ : Perm ℕ) (n : ℕ) :=
  ∑ i ∈ range n, countGE σ (σ.symm i + 1) i

/-- Extending a prefix adds the inversions at its new position. -/
theorem inversions_succ (σ : Perm ℕ) (n : ℕ) :
    inversions σ (n+1) = inversions σ n + countGE σ (σ.symm n + 1) n :=
  sum_range_succ _ _

/-- Ordered inputs have no inversions. -/
theorem inversions_refl (n : ℕ) : inversions (Equiv.refl ℕ) n = 0 := by
  simp [inversions,countGE_refl]

/-- Swapping an increasing adjacent pair adds one inversion. The count
is taken on any prefix containing both positions. -/
theorem inversions_swap (σ : Perm ℕ) (hk : k+1 < n) (h : σ.symm k < σ.symm (k+1)) :
    inversions (σ.trans (swap k (k+1))) n = inversions σ n + 1 := by
  have small : inversions (σ.trans (swap k (k+1))) k = inversions σ k := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [countGE_swap _ _ _ (by omega)]
    simp [swap_apply_of_ne_of_ne (show i ≠ k by omega) (show i ≠ k+1 by omega)]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show k+2 ≤ n by omega)
  clear hk
  induction d with
  | zero =>
    simp only [Nat.add_zero,inversions_succ,small,symm_trans_apply,symm_swap,
      swap_apply_left,swap_apply_right,countGE_succ]
    rw [countGE_swap _ _ _ (by omega),countGE_swap _ _ _ (by omega)]
    split_ifs <;> omega
  | succ d ih =>
    rw [← Nat.add_assoc (k+2) d 1,inversions_succ,inversions_succ,ih,countGE_swap _ _ _ (by omega)]
    simp only [symm_trans_apply,symm_swap,
      swap_apply_of_ne_of_ne (show k+2+d ≠ k by omega) (show k+2+d ≠ k+1 by omega)]
    omega

/-- The number of contacts before a given forward time. -/
def contacts (S : Finset (LSite p)) (c : Bool) (t : ℕ) :=
  ∑ z ∈ range t, (contactAt S c z).toNat

/-- Each successful comparison increases the number of inversions by one.
If no comparison is lost, the actual forward permutation agrees with
decreasing sort. -/
theorem inversion_bound (S : Finset (LSite p)) (c : Bool) (ht : t ≤ p*p) :
    inversions (sorted S c t) (2*p) + contacts S c t ≤ t ∧
    (t ≤ inversions (sorted S c t) (2*p) + contacts S c t →
      forward S c t = sorted S c t) := by
  induction t with
  | zero => simp [sorted,contacts,inversions_refl,forward]
  | succ t ih =>
    obtain ⟨le,eq⟩ := ih (by omega)
    have step : contacts S c (t+1) = contacts S c t + (contactAt S c t).toNat :=
      sum_range_succ _ _
    rw [step,sorted,forward,forwardMove]
    cases h : contactAt S c t
    · simp only [Bool.false_eq_true,ite_false,Bool.toNat_false,Nat.add_zero]
      unfold compareAt
      split
      next inc =>
        have hk := lower_bound (p := p) (t := t) (by unfold length; omega)
        rw [inversions_swap _ hk inc.2]
        exact ⟨by omega,fun h' => by rw [eq (by omega)]⟩
      next => exact ⟨by omega,by omega⟩
    · simp only [ite_true,Bool.toNat_true]
      refine ⟨by omega,fun h' => ?_⟩
      rw [eq (by omega)]
      rfl

/-- Two sites of one colour with equal cell indices coincide. -/
theorem index_inj {x y : LSite p} (hc : x.col = y.col)
    (he : x.src.val + p*x.tgt.val = y.src.val + p*y.tgt.val) : x = y := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by have := x.src.isLt; omega)
  have col := congrArg (· % p) he
  have row := congrArg (· / p) he
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.src.isLt,Nat.mod_eq_of_lt y.src.isLt]
    at col
  simp only [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt x.src.isLt,Nat.div_eq_of_lt y.src.isLt,
    zero_add] at row
  exact Subtype.ext (Prod.ext hc (Prod.ext (Fin.ext col) (Fin.ext row)))

/-- Each site contributes exactly one contact on its own grid. -/
theorem contacts_eq (S : Finset (LSite p)) (c : Bool) :
    contacts S c (p*p) = (S.filter (fun x => x.col = c)).card := by
  let idx := fun x : LSite p => x.src.val + p*x.tgt.val
  have eq : ((range (p*p)).filter (fun t => contactAt S c t = true)) =
      (S.filter fun x => x.col = c).image idx := by
    ext t
    simp only [mem_filter,mem_range,contactAt,decide_eq_true_eq,mem_image]
    constructor
    · rintro ⟨_,x,hx,hc,he⟩
      exact ⟨x,⟨hx,hc⟩,he⟩
    · rintro ⟨x,⟨hx,hc⟩,rfl⟩
      exact ⟨cell_bound x,x,hx,hc,rfl⟩
  have inj : Set.InjOn idx (↑(S.filter fun x => x.col = c)) :=
    fun x hx y hy => index_inj ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  calc
    _ = ((range (p*p)).filter (fun t => contactAt S c t = true)).card := by
      rw [card_filter]
      apply sum_congr rfl
      intro t _
      cases contactAt S c t <;> rfl
    _ = _ := by rw [eq,card_image_of_injOn inj]

/-- The two inversion counts and the support cardinality sum to at
most the total number of cells. Equality implies that both forward
grids realize the decreasing-sort permutations. -/
theorem pair_bound (S : Finset (LSite p)) :
    let score := inversions (sorted S false (p*p)) (2*p) +
      inversions (sorted S true (p*p)) (2*p) + S.card
    score ≤ 2*(p*p) ∧ (2*(p*p) ≤ score → ∀ c, forward S c (p*p) = sorted S c (p*p)) := by
  have total : contacts S false (p*p) + contacts S true (p*p) = S.card := by
    rw [contacts_eq,contacts_eq,add_comm]
    simpa using card_filter_add_card_filter_not (s := S) (fun x => x.col = true)
  obtain ⟨l,el⟩ := inversion_bound S false (le_refl _)
  obtain ⟨r,er⟩ := inversion_bound S true (le_refl _)
  dsimp only
  refine ⟨by omega,?_⟩
  intro hs c
  cases c
  · exact el (by omega)
  · exact er (by omega)

end SymFun.HookRibbon.Circular.Tours
