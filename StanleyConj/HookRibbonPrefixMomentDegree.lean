import StanleyConj.HookRibbonPrefixMomentGrid
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The signed top degree and the strict translation

The absolute top degree of the signatures of `prefix_count.md` §§2 and 6
at `6ea539c` is linear on the pinned order cone. On the square of
negated signatures the strict translation is (i,j) ↦ i+j−2a.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PrefixMoment

open PrefixSignature Finset

variable {n k i a b : ℕ}

/-- The diagonal degree subtracts entries before the pin and adds entries
after it. The last b coordinates are indexed in reverse order. -/
def cost (a b : ℕ) : (Grid (a+b) → ℤ) →+ ℤ where
  toFun x := (∑ i ∈ range a, -x (diagonal (a+b) i)) +
    ∑ i ∈ range b, x (diagonal (a+b) (a+b-i))
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply,neg_add,sum_add_distrib]
    ring

/-- The top row is weakly decreasing across all its actual entries. -/
theorem top_le (w : Signatures a b) {i j : ℕ} (h : i ≤ j) (hj : j ≤ a+b) :
    w.rows (a+b+1) j ≤ w.rows (a+b+1) i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have e := w.rowChain.step (a+b) (by omega) j (by omega)
    exact e.1.trans (e.2.trans (ih (by omega)))

/-- The first a entries account for all positive weight, including
the case of additional zero entries. -/
theorem positive_cost (w : Signatures a b) :
    (weight (a+b+1) (w.pos.rows (a+b+1)) : ℤ) =
      ∑ i ∈ range a, -grid w (diagonal (a+b) i) := by
  unfold weight
  rw [Nat.cast_sum]
  symm
  refine Eq.trans ?_ (sum_subset (range_mono (show a ≤ a+b+1 by omega)) ?_)
  · apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    have e := top_le w h.le (by omega : a ≤ a+b)
    rw [w.pin] at e
    rw [diagonal,grid_node w false le_rfl (by omega)]
    change -(-w.rows _ i) = (↑(positive (min _ _) (w.rows _) i) : ℤ)
    simp [positive,show i < a+b+1 by omega,Int.toNat_of_nonneg e]
  · intro i hi hn
    have h := mem_range.mp hi
    have e := top_le w (le_of_not_gt (mt mem_range.mpr hn)) (by omega : i ≤ a+b)
    rw [w.pin] at e
    change (↑(positive (min _ _) (w.rows _) i) : ℤ) = 0
    simp [positive,h,Int.toNat_of_nonpos e]

/-- The last b entries in reverse order give the negative partition. -/
theorem negative_cost (w : Signatures a b) :
    (weight (a+b+1) (w.neg.rows (a+b+1)) : ℤ) =
      ∑ i ∈ range b, grid w (diagonal (a+b) (a+b-i)) := by
  unfold weight
  rw [Nat.cast_sum]
  symm
  refine Eq.trans ?_ (sum_subset (range_mono (show b ≤ a+b+1 by omega)) ?_)
  · apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    have e := top_le w (by omega : a ≤ a+b-i) (by omega)
    rw [w.pin] at e
    rw [diagonal,grid_node w false le_rfl (by omega)]
    change -w.rows _ (a+b-i) = (↑(negative (min _ _) (w.rows _) i) : ℤ)
    simp [negative,show i < a+b+1 by omega,Int.toNat_of_nonneg (neg_nonneg.mpr e)]
  · intro i hi hn
    have h := mem_range.mp hi
    have t := mt mem_range.mpr hn
    have e := top_le w (by omega : a+b-i ≤ a) (by omega)
    rw [w.pin] at e
    change (↑(negative (min _ _) (w.rows _) i) : ℤ) = 0
    simp [negative,h,Int.toNat_of_nonpos (neg_nonpos.mpr e)]

/-- The ordinary degree of a signed pair is precisely the linear grid cost. -/
theorem cost_grid (w : Signatures a b) : cost a b (grid w) = w.degree := by
  rw [Signatures.degree,Nat.cast_add,positive_cost,negative_cost]
  rfl

/-- When both parts have zero weight the whole top row is zero. -/
theorem top_zero (w : Signatures a b) (h : w.degree = 0) (i : ℕ) (hi : i ≤ a+b) :
    w.rows (a+b+1) i = 0 := by
  rw [Signatures.degree,Nat.add_eq_zero_iff] at h
  have e₁ := (sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ range (a+b+1)) =>
    Nat.zero_le (w.pos.rows (a+b+1) j))).mp h.1 i (mem_range.mpr (by omega))
  have e₂ := (sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ range (a+b+1)) =>
    Nat.zero_le (w.neg.rows (a+b+1) j))).mp h.2 (a+b-i) (mem_range.mpr (by omega))
  change positive (min _ _) (w.rows _) i = 0 at e₁
  change negative (min _ _) (w.rows _) (a+b-i) = 0 at e₂
  simp [positive,negative,show i < a+b+1 by omega,show a+b-i < a+b+1 by omega,
    show a+b-(a+b-i)=i by omega] at e₁ e₂
  omega

/-- The interlacing inequalities propagate a vanishing top to every row. -/
theorem chain_zero {c : ℕ → Signed} (hc : SignedChain (n+1) c)
    (h : ∀ i, i ≤ n → c (n+1) i = 0) (hk : k ≤ n+1) :
    ∀ i, i < k → c k i = 0 := by
  induction hk using Nat.decreasingInduction with
  | self => exact fun i hi => h i (by omega)
  | of_succ k hk ih =>
    intro i hi
    have e := hc.step k hk i hi
    rw [ih _ (by omega),ih _ (by omega)] at e
    omega

/-- Every nonzero weak pinned grid has positive degree. In particular every
individual gap of every extension has positive cost. -/
theorem cost_pos (a b : ℕ) (x : Grid (a+b) → ℤ) (h : Fits (Edge (a+b)) (pin a b) false x)
    (hne : x ≠ 0) : 0 < cost a b x := by
  let w := ungrid x h
  have eq : grid w = x := grid_ungrid x h
  rw [← eq,cost_grid]
  by_contra! hz
  have h₀ := top_zero w (by omega)
  apply hne
  rw [← eq]
  funext u
  obtain ⟨s,k,i,hk,hi,rfl⟩ := exists_node u
  rw [grid_node w s hk hi]
  have hs : SignedChain (a+b+1) (if s then w.cols else w.rows) := by
    cases s; exact w.rowChain; exact w.colChain
  have he : (if s then w.cols else w.rows) (a+b+1) = w.rows (a+b+1) := by
    cases s; rfl; exact w.top.symm
  rw [chain_zero hs (by rw [he]; exact h₀) hk i hi,neg_zero]
  rfl

/-- Translate by the rank function of the square with value zero at the pin. -/
def delta (a b : ℕ) (u : Grid (a+b)) : ℤ := (u.1.val : ℤ) + u.2.val - 2*a

/-- Each defining edge has translation increment one. -/
theorem delta_step {u v : Grid (a+b)} (h : Edge (a+b) u v) :
    delta a b v = delta a b u + 1 := by
  unfold delta
  rcases edge_step h with h|h <;> omega

/-- On the top row the translation has consecutive differences two. -/
theorem delta_diag (h : i ≤ a+b) : delta a b (diagonal (a+b) i) = 2*(i : ℤ) - 2*a := by
  simp [delta,diagonal,node,min_eq_right h]
  ring

/-- Each side of the top contributes twice a triangular number. -/
theorem sum_cost (n : ℕ) :
    (∑ i ∈ range n, (2*(n : ℤ)-2*i)) = ↑(n*(n+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have eq : ∑ i ∈ range n, (2*(↑(n+1 : ℕ) : ℤ)-2*i) =
        ∑ i ∈ range n, ((2*(n : ℤ)-2*i)+2) := by
      apply sum_congr rfl
      intro i _
      push_cast
      ring
    rw [eq,sum_add_distrib,ih,sum_const,card_range,nsmul_eq_mul]
    push_cast
    ring

/-- Cost of replacing weak by strict interlacing with the pin fixed. -/
theorem cost_delta (a b : ℕ) :
    cost a b (delta a b) = ↑(a*(a+1)+b*(b+1)) := by
  change (∑ i ∈ range a, -delta a b (diagonal (a+b) i)) +
    (∑ i ∈ range b, delta a b (diagonal (a+b) (a+b-i))) = _
  rw [Nat.cast_add,← sum_cost,← sum_cost]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [delta_diag (by omega)]
    ring
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [delta_diag (by omega),Nat.cast_sub (by omega : i ≤ a+b)]
  push_cast
  ring

end SymFun.HookRibbon.Circular.PrefixMoment
