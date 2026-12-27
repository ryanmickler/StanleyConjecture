import StanleyConj.HookRibbonConnectedExchanges
import StanleyConj.HookRibbonConnectedPairs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Lifting a change of one intermediate order

GPT Astra 6.3, *Connectivity for a fixed matching in the hook degeneration*, unpublished,
`bdd_circular_subwords.md` at `52e4bc7`, §§3 and 5. The cross-block inversions depend
only on the shuffle. A downward step in either relative order thus gives a downward step
of the full output. On the same shortest path it gives an upward step at the opposite
end, also after the right block is read backward. Finally a downward step between
attainable orders can be realized by clearing a single flag in any reduced realization of
the larger order.
-/

namespace SymFun.HookRibbon.Words

variable {m r s : ℕ} {U : List (Fin m)} {L : List (Fin m × Bool)}
  {u v d : Equiv.Perm (Fin (m + 1))}

/-- The inversion count is the sum of the indicators over ordered pairs of positions. -/
theorem inv_sum (u : Equiv.Perm (Fin (m + 1))) :
    inv u = ∑ x, ∑ y, if x < y ∧ u y < u x then 1 else 0 := by
  rw [inv, invSet, Finset.card_filter, Fintype.sum_prod_type]

/-- The inversion count after ordering the two blocks is the sum of the prescribed
cross-block count and the two relative counts. No attainability is required. -/
theorem IsShuffle.inv_blockSum {D : Set (Fin (r + 1 + s + 1))}
    {ρ : Equiv.Perm (Fin (r + 1 + s + 1))} (h : IsShuffle (r + 1) D ρ)
    (u : Equiv.Perm (Fin (r + 1))) (v : Equiv.Perm (Fin (s + 1))) :
    inv (ρ * blockSum u v) = inv ρ + inv u + inv v := by
  let a := r + 1
  let b := s + 1
  have hl : StrictMono (fun x : Fin a => ρ (x.castAdd b)) := by
    intro x y hxy
    exact h.increasing hxy (iff_of_true x.isLt y.isLt)
  have hr : StrictMono (fun x : Fin b => ρ (x.natAdd a)) := by
    intro x y hxy
    refine h.increasing ((Fin.natAdd_lt_natAdd_iff _).mpr hxy) ?_
    simp only [Fin.val_natAdd, a]
    omega
  have el : ∀ x y : Fin a, ρ (x.castAdd b) < ρ (y.castAdd b) ↔ x < y :=
    fun _ _ => hl.lt_iff_lt
  have er : ∀ x y : Fin b, ρ (x.natAdd a) < ρ (y.natAdd a) ↔ x < y :=
    fun _ _ => hr.lt_iff_lt
  have ll : ∀ x y : Fin a, x.castAdd b < y.castAdd b ↔ x < y := fun _ _ => Iff.rfl
  have lr : ∀ (x : Fin a) (y : Fin b), x.castAdd b < y.natAdd a := by
    intro x y
    rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have rl : ∀ (x : Fin b) (y : Fin a), ¬ x.natAdd a < y.castAdd b :=
    fun x y => (lr y x).not_gt
  let c (x : Fin a) (y : Fin b) := if ρ (y.natAdd a) < ρ (x.castAdd b) then 1 else 0
  have split_sum (f : Fin (r + 1 + s + 1) → ℕ) :
      ∑ i, f i = (∑ i : Fin a, f (i.castAdd b)) + ∑ i : Fin b, f (i.natAdd a) :=
    Fin.sum_univ_add (a := a) (b := b) f
  have aux : ∀ (p : Equiv.Perm (Fin (r + 1))) (q : Equiv.Perm (Fin (s + 1))),
      inv (ρ * blockSum p q) = inv p + (∑ x, ∑ y, c x y) + inv q := by
    intro p q
    dsimp only [a, b] at split_sum el er ll lr rl
    rw [inv_sum]
    simp only [split_sum, Equiv.Perm.mul_apply, blockSum_left,
      blockSum_right, ll, lr, rl, el, er, Fin.natAdd_lt_natAdd_iff, true_and, false_and,
      ite_false, Finset.sum_add_distrib, Finset.sum_const_zero, zero_add]
    rw [inv_sum, inv_sum]
    have hc : (∑ x, ∑ y, c (p x) (q y)) = ∑ x, ∑ y, c x y := by
      simp only [Equiv.sum_comp q (c _)]
      exact Equiv.sum_comp p (fun x => ∑ y, c x y)
    rw [← hc]
  have h₀ := aux 1 1
  simp only [blockSum_one, mul_one, inv_one, zero_add, add_zero] at h₀
  rw [aux, h₀, Nat.add_comm (inv u)]

/-- The two orders measured from the other end of a shortest path differ by the
opposite downward step, including the change of orientation of a right block. -/
theorem Down.opposite (h : Down u v) (hu : Shortest d u) (hv : Shortest d v) :
    Down (mirror (d⁻¹ * v)) (mirror (d⁻¹ * u)) := by
  obtain ⟨hd, a, b, he⟩ := h
  constructor
  · rw [inv_mirror, inv_mirror]
    unfold Shortest at hu hv
    omega
  · have he' : u = Equiv.swap a b * v := by rw [he, Equiv.swap_mul_self_mul]
    rw [he', mirror, mirror, ← mul_assoc d⁻¹, Equiv.mul_swap_eq_swap_mul,
      ← mul_assoc Fin.revPerm, ← mul_assoc Fin.revPerm, Equiv.mul_swap_eq_swap_mul]
    exact ⟨Fin.revPerm (d⁻¹ a), Fin.revPerm (d⁻¹ b), by simp only [mul_assoc]⟩

/-- Changing just the first relative order by a downward step gives a downward step
of the full output. The other block need not be in increasing order. -/
theorem Down.left {D : Set (Fin (m + 1 + s + 1))} {ρ : Equiv.Perm (Fin (m + 1 + s + 1))}
    (h : Down u v) (hρ : IsShuffle (m + 1) D ρ) (w : Equiv.Perm (Fin (s + 1))) :
    Down (ρ * blockSum u w) (ρ * blockSum v w) := by
  obtain ⟨hd, a, b, rfl⟩ := h
  constructor
  · rw [hρ.inv_blockSum, hρ.inv_blockSum]
    omega
  · have e : blockSum (Equiv.swap a b * u) w =
        blockSum (Equiv.swap a b) (1 : Equiv.Perm (Fin (s + 1))) * blockSum u w := by
      rw [blockSum_mul, one_mul]
    rw [e, blockSum, Equiv.Perm.sumCongr_swap_one, permCongr_swap,
      ← mul_assoc, Equiv.mul_swap_eq_swap_mul, mul_assoc]
    exact ⟨_, _, rfl⟩

/-- Changing only the second relative order by a downward step gives a downward step
of the full output. -/
theorem Down.right {D : Set (Fin (r + 1 + m + 1))} {ρ : Equiv.Perm (Fin (r + 1 + m + 1))}
    (h : Down u v) (hρ : IsShuffle (r + 1) D ρ) (w : Equiv.Perm (Fin (r + 1))) :
    Down (ρ * blockSum w u) (ρ * blockSum w v) := by
  obtain ⟨hd, a, b, rfl⟩ := h
  constructor
  · rw [hρ.inv_blockSum, hρ.inv_blockSum]
    omega
  · have e : blockSum w (Equiv.swap a b * u) =
        blockSum (1 : Equiv.Perm (Fin (r + 1))) (Equiv.swap a b) * blockSum w u := by
      rw [blockSum_mul, one_mul]
    rw [e, blockSum, Equiv.Perm.sumCongr_one_swap, permCongr_swap,
      ← mul_assoc, Equiv.mul_swap_eq_swap_mul, mul_assoc]
    exact ⟨_, _, rfl⟩

/-- A transposition decreasing the inversion count exchanges an inverted pair. For
attainable shorter output `v`, the opposite orientation would let us delete a crossing
from a reduced realization of `v` to obtain the longer order with too few flags. -/
theorem Down.exists_linv (h : Down u v) (hv : Attains U v) :
    ∃ a b, LInv u a b ∧ v = Equiv.swap a b * u := by
  obtain ⟨hd, a, b, he⟩ := h
  obtain ⟨a, b, hab, he⟩ : ∃ a b, a < b ∧ v = Equiv.swap a b * u := by
    rcases lt_trichotomy a b with h | h | h
    · exact ⟨a, b, h, he⟩
    · subst b
      have hvu : v = u := by rw [he, Equiv.swap_self]; rfl
      rw [hvu] at hd
      omega
    · exact ⟨b, a, h, by rwa [Equiv.swap_comm]⟩
  refine ⟨a, b, ⟨hab, ?_⟩, he⟩
  by_contra! hn
  have hlt : u⁻¹ a < u⁻¹ b := lt_of_le_of_ne hn (u⁻¹.injective.ne hab.ne)
  obtain ⟨R, _, ho, hr⟩ := exists_realizes.mpr hv
  have hi : LInv (out R) a b := by
    rw [ho, he]
    exact ⟨hab, by simpa [mul_inv_rev] using hlt⟩
  obtain ⟨A, i, B, rfl, ht⟩ := hi.exists_delete
  rw [ho, he, Equiv.swap_mul_self_mul] at ht
  have hle := inv_mul_out_le 1 (A ++ (i, false) :: B)
  rw [one_mul, ht, inv_one] at hle
  rw [ho] at hr
  simp only [flags_append, flags_cons, Bool.false_eq_true, ite_false, ite_true] at hr hle
  omega

/-- Given any reduced realization of the larger output, a downward step to an attainable
output lifts to clearing exactly one crossing in that realization. -/
theorem Down.delete (h : Down u v) (hl : Realizes U u L) (hv : Attains U v) :
    ∃ R, Realizes U v R ∧ Deletes L R := by
  obtain ⟨a, b, hi, he⟩ := h.exists_linv hv
  obtain ⟨hw, rfl, hr⟩ := hl
  obtain ⟨A, i, B, rfl, ho, ht⟩ := hi.exists_reduced_delete hr (by rw [← he]; exact h.1)
  exact ⟨_, ⟨by simpa using hw, ho.trans he.symm, ht⟩, ⟨A, i, B, rfl, rfl⟩⟩

end SymFun.HookRibbon.Words
