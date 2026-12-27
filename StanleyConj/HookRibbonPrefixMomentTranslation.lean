import StanleyConj.HookRibbonPrefixMomentDegree

/-!
# Reciprocity for the cumulative signed-signature count

We combine the finite-difference and grid arguments of `prefix_count.md`
§6 at `6ea539c`. All ranks are allowed, including the one-cell square.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PrefixMoment

open PrefixSignature

variable {a b : ℕ}

/-- Translation by the pinned rank function converts the weak inequalities
exactly into strict inequalities. -/
theorem strict_iff (x : Grid (a+b) → ℤ) :
    Fits (Edge (a+b)) (pin a b) true (x + delta a b) ↔
    Fits (Edge (a+b)) (pin a b) false x := by
  have hp : delta a b (pin a b) = 0 := by
    rw [pin,delta_diag (by omega),sub_self]
  simp only [Fits,Pi.add_apply,hp,add_zero,ite_true,Bool.false_eq_true,ite_false]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro u
  apply forall_congr'
  intro v
  apply forall_congr'
  intro h
  rw [delta_step h]
  omega

/-- The translation is bijective on arrays up to the corresponding
degree shift, with no restriction on the integral cutoff. -/
def translation (a b : ℕ) (n : ℤ) :
    Arrays (Edge (a+b)) (pin a b) (cost a b) false (n-↑(a*(a+1)+b*(b+1))) ≃
    Arrays (Edge (a+b)) (pin a b) (cost a b) true n :=
  Equiv.subtypeEquiv (Equiv.addRight (delta a b)) (by
    intro x
    change (_ ∧ _) ↔ Fits _ _ _ (x + delta a b) ∧ cost a b (x + delta a b) ≤ n
    rw [strict_iff,map_add,cost_delta,le_sub_iff_add_le])

/-- The same strict translation shifts the upper cutoff on the weak count. -/
theorem strict_count (a b : ℕ) (n : ℤ) :
    count (Edge (a+b)) (pin a b) (cost a b) true n =
      count (Edge (a+b)) (pin a b) (cost a b) false (n-↑(a*(a+1)+b*(b+1))) := by
  unfold count
  rw [Nat.card_congr (translation a b n)]

/-- The grid has p² vertices counting the pinned entry once. -/
theorem grid_card (n : ℕ) : Fintype.card (Grid n) = (n+1)^2-1+1 := by
  unfold Grid
  rw [Fintype.card_prod,Fintype.card_fin,pow_two]
  exact (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n))).symm

/-- **Interlacing reciprocity.** In dimension p²−1 the two cumulative
counts with shifts zero and a(a+1)+b(b+1) are reciprocal. -/
theorem grid_reciprocal (a b : ℕ) :
    Reciprocal ((a+b+1)^2-1)
      (fun n => count (Edge (a+b)) (pin a b) (cost a b) false (n-↑(a*(a+1)+b*(b+1))))
      (count (Edge (a+b)) (pin a b) (cost a b) false) := by
  rw [← funext (strict_count a b)]
  exact count_reciprocal (grid_card _) (label_injective _) label_edge (cost_pos a b)

/-- Bounded signed pairs as used in the reversible strict-chain rule. -/
def boundedGrid (a b N : ℕ) :
    {w : Signatures a b // w.degree ≤ N} ≃
      Arrays (Edge (a+b)) (pin a b) (cost a b) false N where
  toFun w := ⟨grid w.val,grid_fits w.val,by
    rw [cost_grid]
    exact_mod_cast w.property⟩
  invFun x := ⟨ungrid x.val x.property.1,by
    have h := cost_grid (ungrid x.val x.property.1)
    rw [grid_ungrid] at h
    have := x.property.2
    omega⟩
  left_inv w := Subtype.ext (ungrid_grid w.val)
  right_inv x := Subtype.ext (grid_ungrid x.val x.property.1)

/-- At negative cutoffs there are no weak arrays. -/
theorem count_neg (a b : ℕ) {n : ℤ} (h : n < 0) :
    count (Edge (a+b)) (pin a b) (cost a b) false n = 0 := by
  have : IsEmpty (Arrays (Edge (a+b)) (pin a b) (cost a b) false n) := by
    constructor
    rintro ⟨x,hx,he⟩
    have hh := cost_grid (ungrid x hx)
    rw [grid_ungrid] at hh
    omega
  simp [count]

end SymFun.HookRibbon.Circular.PrefixMoment
