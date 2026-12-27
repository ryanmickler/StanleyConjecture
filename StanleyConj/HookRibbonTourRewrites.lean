import StanleyConj.HookRibbonTourWordMoves
import StanleyConj.HookRibbonConnectedOrder

/-!
# Moving a prescribed descent to the front of a grid

This implements the adjacent-transposition argument in
`mixed_hook_tours.md` at `6a9e64d`, §6, Theorem 7, "Word operations
when the two sites are on one side". We compare first letters and
the order of names in the output. Two possible first letters on
overlapping positions require three names in decreasing order.
-/

namespace SymFun.HookRibbon.Words.TourHecke

open Equiv Equiv.Perm

variable {m : ℕ} {i j : Fin m} {u v w : List (Fin m)} {σ : Perm (Fin (m+1))}

/-- Commutations and braids on a single word, without moving a
letter between the two parts of a line. -/
inductive Rewrites : List (Fin m) → List (Fin m) → Prop where
  | commute (i j : Fin m) (w : List (Fin m)) (h : i.val + 1 < j.val) :
      Rewrites (i :: j :: w) (j :: i :: w)
  | braid (i j : Fin m) (w : List (Fin m)) (h : i.succ = j.castSucc) :
      Rewrites (i :: j :: i :: w) (j :: i :: j :: w)
  | cons (i : Fin m) {u v : List (Fin m)} : Rewrites u v → Rewrites (i :: u) (i :: v)
  | refl (w : List (Fin m)) : Rewrites w w
  | symm {u v : List (Fin m)} : Rewrites u v → Rewrites v u
  | trans {u v w : List (Fin m)} : Rewrites u v → Rewrites v w → Rewrites u w

/-- Single-word rewrites act on either grid after an arbitrary prefix. -/
theorem Rewrites.grids (h : Rewrites u v) (k : ℕ) (r w : List (Fin m)) :
    Moves k (r ++ u,w) (r ++ v,w) ∧ Moves k (w,r ++ u) (w,r ++ v) := by
  induction h generalizing r with
  | commute i j l e => exact ⟨.leftCommute _ _ _ _ _ e,.rightCommute _ _ _ _ _ e⟩
  | braid i j l e => exact ⟨.leftBraid _ _ _ _ _ e,.rightBraid _ _ _ _ _ e⟩
  | cons i _ ih => simpa only [List.append_assoc,List.singleton_append] using ih (r ++ [i])
  | refl => exact ⟨.refl _,.refl _⟩
  | symm _ ih => exact ⟨(ih r).1.symm,(ih r).2.symm⟩
  | trans _ _ ih jh => exact ⟨(ih r).1.trans (jh r).1,(ih r).2.trans (jh r).2⟩

/-- Neither the length nor the full output changes during a rewrite. -/
theorem Rewrites.data (h : Rewrites u v) :
    u.length = v.length ∧ wordPerm u = wordPerm v := by
  induction h with
  | commute i j l e =>
    have h₁ : swap i.castSucc i.succ j.castSucc = j.castSucc := by
      apply swap_apply_of_ne_of_ne <;> simp [Fin.ext_iff] <;> omega
    have h₂ : swap i.castSucc i.succ j.succ = j.succ := by
      apply swap_apply_of_ne_of_ne <;> simp [Fin.ext_iff] <;> omega
    simp only [List.length_cons,wordPerm_cons,adj,← mul_assoc]
    rw [mul_swap_eq_swap_mul (swap i.castSucc i.succ),h₁,h₂]
    exact ⟨trivial,rfl⟩
  | braid i j l e =>
    have ne : i.castSucc ≠ j.succ := by
      have := congrArg Fin.val e
      simp [Fin.ext_iff] at this ⊢
      omega
    have l₁ : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
    have l₂ : i.succ ≠ j.succ := by rw [e]; simp [Fin.ext_iff]
    refine ⟨rfl,?_⟩
    simp only [wordPerm_cons,adj,← e,← mul_assoc]
    rw [mul_swap_eq_swap_mul (swap i.castSucc i.succ) i.succ j.succ,
      mul_swap_eq_swap_mul (swap i.succ j.succ) i.castSucc i.succ,
      swap_apply_right,swap_apply_left,swap_apply_of_ne_of_ne ne.symm l₂.symm,
      swap_apply_of_ne_of_ne l₁ ne,mul_swap_mul_self,mul_swap_mul_self]
  | cons i _ ih => simp [ih.1,ih.2]
  | refl => exact ⟨rfl,rfl⟩
  | symm _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
  | trans _ _ ih jh => exact ⟨ih.1.trans jh.1,ih.2.trans jh.2⟩

/-- The letter `i+1` precedes `i` in the output. This is the descent
that can be removed by changing the first step of a reduced word. -/
abbrev descends (σ : Perm (Fin (m+1))) (i : Fin m) := σ⁻¹ i.succ < σ⁻¹ i.castSucc

/-- Prepending a letter increases the inversion count exactly when
it is not already a descent. -/
theorem inv_adj_ite (σ : Perm (Fin (m+1))) (i : Fin m) :
    inv (adj i * σ) + (if descends σ i then 1 else 0) =
      inv σ + (if descends σ i then 0 else 1) := by
  have ne := (σ⁻¹).injective.ne (show i.castSucc ≠ i.succ by simp [Fin.ext_iff])
  rw [← inv_inverse (adj i * σ),mul_inv_rev,show (adj i)⁻¹ = adj i from swap_inv ..]
  have h := inv_mul_adj σ⁻¹ i
  rw [inv_inverse] at h
  unfold descends
  rcases lt_or_gt_of_ne ne with a | b
  · simpa only [a,not_lt.mpr a.le,ite_true,ite_false] using h
  · simpa only [b,not_lt.mpr b.le,ite_true,ite_false] using h

end SymFun.HookRibbon.Words.TourHecke
