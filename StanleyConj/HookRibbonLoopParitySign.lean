import StanleyConj.HookRibbonToursPlanar
import Mathlib.GroupTheory.Perm.Fin

/-!
# The sign of a noncrossing matching in pair order

We use the physical order and arrow conventions of Codex,
*The components of the circular degeneration for hooks*, unpublished
`bdd_circular_loops.md` at `52e4bc7`, §§1–2. The argument below
computes the parity needed for the closed-curve obstruction of §4.
The parity version appears in §5 of *Exact prefix and circular counts*,
`prefix_count.md` at `6ea539c`.
We allow arbitrary gaps between the endpoints of the matching.
-/

namespace SymFun.HookRibbon.Circular.Tours.LoopParity

open Finset Equiv Equiv.Perm

variable {m : ℕ} {a b c d : ℕ}

/-- The contribution of two positions to the sign of a printed list.
It vanishes on equal positions so that the function is alternating. -/
def orderSign (a b : ℕ) : ℤ := if a < b then 1 else if b < a then -1 else 0

/-- Reversing the two positions negates the comparison. -/
theorem orderSign_swap (a b : ℕ) : orderSign a b = -orderSign b a := by
  unfold orderSign
  split_ifs <;> omega

/-- A third point contributes a minus sign against the endpoints of
an arc exactly when it is strictly between those endpoints. -/
theorem orderSign_side (ac : a ≠ c) (bc : b ≠ c) :
    orderSign a c * orderSign b c =
      if (a < c ∧ c < b) ∨ (b < c ∧ c < a) then -1 else 1 := by
  unfold orderSign
  split_ifs <;> first | rfl | omega

/-- Two disjoint or nested pairs contribute an even number of inversions
between the pairs. The minus sign reverses the comparison of c with b. -/
theorem orderSign_uncrossed (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (pl : uncrossed a b c d) :
    (-orderSign a c * orderSign b d) * (orderSign a d * orderSign c b) = 1 := by
  calc
    _ = (orderSign a c * orderSign b c) * (orderSign a d * orderSign b d) := by
      rw [orderSign_swap c b]
      ring
    _ = 1 := by
      rw [orderSign_side ac bc,orderSign_side ad bd]
      unfold uncrossed insideArc at pl
      simp only [pl]
      split <;> decide

variable {α : Type} [Fintype α]

/-- The number q of pairs whose Y endpoint precedes the X endpoint. -/
def yBefore (X Y : α → ℕ) : ℕ := (univ.filter fun i => Y i < X i).card

/-- Comparisons within pairs contribute the sign of q. -/
theorem within_pairs {X Y : α → ℕ} (ne : ∀ i, X i ≠ Y i) :
    (∏ i, orderSign (X i) (Y i)) = (-1 : ℤ) ^ yBefore X Y := by
  have eq (i : α) : orderSign (X i) (Y i) = if Y i < X i then -1 else 1 := by
    have := ne i
    unfold orderSign
    split_ifs <;> omega
  simp_rw [eq]
  rw [← prod_filter,prod_const,yBefore]

/-- The inversion sign of the printed order X₀,Y₀,X₁,Y₁,…, factored by
colour. For i < j the mixed product compares Xⱼ to Yᵢ in reverse print
order, so we include one compensating minus sign per index pair. -/
def printed (X Y : Fin m → ℕ) : ℤ :=
  (∏ i, ∏ j ∈ Ioi i, -orderSign (X i) (X j)) *
  (∏ i, ∏ j ∈ Ioi i, orderSign (Y i) (Y j)) *
  ∏ i, ∏ j, orderSign (X i) (Y j)

/-- For a noncrossing perfect matching of distinct endpoints the sign
of the list in pair order is exactly the product of the within-pair
signs. The order chosen for printing the pairs is arbitrary. -/
theorem printed_eq {X Y : Fin m → ℕ} (ix : Function.Injective X) (iy : Function.Injective Y)
    (dis : ∀ i j, X i ≠ Y j)
    (pl : ∀ i j, i ≠ j → uncrossed (X i) (Y i) (X j) (Y j)) :
    printed X Y = (-1 : ℤ) ^ yBefore X Y := by
  have mixed :
      (∏ i, ∏ j, orderSign (X i) (Y j)) =
      (∏ i, ∏ j ∈ Ioi i, orderSign (X i) (Y j) * orderSign (X j) (Y i)) *
        ∏ i, orderSign (X i) (Y i) := by
    rw [MacPieri.prod_Ioi_mul_swap (fun i j => orderSign (X i) (Y j)),← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (prod_erase_mul _ _ (mem_univ i)).symm
  rw [printed,mixed,← mul_assoc,within_pairs (fun i => dis i i)]
  refine (congrArg (· * ((-1 : ℤ) ^ yBefore X Y)) ?_).trans (one_mul _)
  simp only [← prod_mul_distrib]
  refine prod_eq_one fun i _ => prod_eq_one fun j hj => ?_
  have ne := (mem_Ioi.mp hj).ne
  exact orderSign_uncrossed (ix.ne ne) (dis i j) (dis j i).symm (iy.ne ne) (pl i j ne)

/-- Permuting only the Y entries multiplies the printed sign by the
permutation sign. All mixed comparisons are merely reindexed. -/
theorem printed_perm (X Y : Fin m → ℕ) (σ : Perm (Fin m)) :
    printed X (Y ∘ σ) = (sign σ : ℤ) * printed X Y := by
  have alt := σ.prod_Ioi_comp_eq_sign_mul_prod
    (f := fun i j => orderSign (Y i) (Y j)) (fun i j => orderSign_swap _ _)
  have mixed (i : Fin m) := Equiv.prod_comp σ (fun j => orderSign (X i) (Y j))
  simp only [printed,Function.comp_apply,alt,mixed,Int.cast_id]
  ring

end SymFun.HookRibbon.Circular.Tours.LoopParity
