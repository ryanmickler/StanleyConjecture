import StanleyConj.HookRibbonRidgeCharge

/-!
# Telescoping the signed turns of a path

Codex, *The ridge count for circular complexes*, unpublished
`bdd_circular_ridges.md` at `52e4bc7`, §5, Lemma 4. In joined
coordinates the second square has the same sequence of adjacent
comparisons as the first. Track the indicator of a vertical segment
along a single path, restarting the indicator at the join. Only a
contact changes it.
-/

namespace SymFun.HookRibbon.Circular.Tours.Ridge

open Finset Equiv

variable {p i j k t o a b : ℕ} {F : Finset (Site p)} {s : Bool}

/-- At a contact the earlier incoming path turns up and the later
one turns right in the current square of the joined word. -/
def turn (F : Finset (Site p)) (x : Site p) (k : ℕ) : ℤ :=
  (if entry F x false = k then 1 else 0) - (if entry F x true = k then 1 else 0)

/-- The signed turns on path `k` on line `s` in the first `t` comparisons. -/
def turns (F : Finset (Site p)) (s : Bool) (k t : ℕ) : ℤ :=
  ∑ u ∈ range t, ∑ x ∈ F, if siteAt p s u = some x then turn F x k else 0

/-- At column `i` of row `j` the horizontal segment at the current
corner splits the vertical part of the frontier into two pieces.
Position `z` indexes the full frontier, starting at zero. -/
def vertical (p j i z : ℕ) : ℤ :=
  if p ≤ z+j+1 ∧ z+j < 2*p ∧ z+j+1 ≠ p+i then 1 else 0

/-- The two vertically adjacent frontiers agree at a row transition. -/
theorem vertical_row (p j z : ℕ) : vertical p j p z = vertical p (j+1) 0 z := by
  unfold vertical
  split_ifs <;> omega

/-- At a crossing both paths continue in their incoming directions. -/
theorem vertical_swap (hi : i < p) (hl : t+j+1 = p+i) (z : ℕ) :
    vertical p j (i+1) (swap t (t+1) z) = vertical p j i z := by
  simp only [vertical,swap_apply_def]
  split_ifs <;> omega

/-- At a contact the change in the vertical indicator is the signed
contribution of the two compared positions. -/
theorem vertical_stay (hi : i < p) (hl : t+j+1 = p+i) (z : ℕ) :
    vertical p j (i+1) z = vertical p j i z +
      ((if t = z then 1 else 0) - (if t+1 = z then 1 else 0)) := by
  unfold vertical
  split_ifs <;> omega

/-- In either square the cell at column `i`, row `j` compares the
positions on each side of the cut of size `p+i-j`. In the second
square both time and position were reversed. -/
theorem lower_square (ho : o = 0 ∨ o = p*p) (hi : i < p) (hj : j < p) :
    lower p (o+p*j+i) + j + 1 = p+i := by
  rcases ho with rfl|rfl
  · rw [zero_add]
    have := lower_cell hi hj
    omega
  let v := p*(p-1-j)+(p-1-i)
  have eq : p*p+p*j+i + v + 1 = length p := by
    unfold v length
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one]
    have := Nat.mul_le_mul_left p hj
    rw [Nat.mul_succ] at this
    omega
  have hv : v < p*p := by unfold length at eq; omega
  have rev := lower_reflect hv
  rw [show joinedTime p true v = p*p+p*j+i by simp only [joinedTime,ite_true]; omega] at rev
  have h : lower p v + 1 = p+(p-1-i)-(p-1-j) :=
    lower_cell (by omega) (by omega)
  omega

/-- One cell updates the vertical indicator along a path by precisely
the change of its signed turn count. A missing site is a crossing. -/
theorem step (F : Finset (Site p)) (s : Bool) (k : ℕ)
    (hi : i < p) (hl : lower p t + j + 1 = p+i) :
    turns F s k (t+1) - turns F s k t =
      vertical p j (i+1) (pos F s (t+1) k) - vertical p j i (pos F s t k) := by
  rw [turns,turns,sum_range_succ,add_sub_cancel_left,pos,trans_apply]
  by_cases con : ∃ x ∈ F, siteAt p s t = some x
  · obtain ⟨x,hx,e⟩ := con
    have miss (y) (_ : y ∈ F) (ne : y ≠ x) : siteAt p s t ≠ some y :=
      fun h => ne (Option.some.inj (h.symm.trans e))
    rw [sum_eq_single_of_mem x hx (fun y hy ne => ite_eq_right (miss y hy ne)),ite_eq_left e]
    have id : move F s t = Equiv.refl _ := by simp [move,e,hx]
    have ent (c : Bool) : entry F x c = k ↔ lower p t + c.toNat = pos F s t k := by
      obtain ⟨rfl,rfl⟩ := of_siteAt e
      rw [← pos_entry]
      exact (pos F _ _).injective.eq_iff.symm
    rw [id,refl_apply,vertical_stay hi hl]
    simp only [turn,ent,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,add_sub_cancel_left]
  · have cross : move F s t = swap (lower p t) (lower p t+1) := by
      unfold move
      cases e : siteAt p s t with
      | none => rfl
      | some x => simp [show x ∉ F from fun hx => con ⟨x,hx,e⟩]
    rw [cross,vertical_swap hi hl,sub_self]
    exact sum_eq_zero fun x hx => ite_eq_right (fun e => con ⟨x,hx,e⟩)

/-- Along the first `i` columns of row `j`, the signed count changes
by the difference of the vertical indicators at the two frontiers. -/
theorem along_row (F : Finset (Site p)) (s : Bool) (k : ℕ)
    (ho : o = 0 ∨ o = p*p) (hj : j < p) (hi : i ≤ p) :
    turns F s k (o+p*j+i) - turns F s k (o+p*j) =
      vertical p j i (pos F s (o+p*j+i) k) - vertical p j 0 (pos F s (o+p*j) k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have pre := ih (by omega)
    have next := step F s k hi (lower_square ho hi hj)
    rw [← Nat.add_assoc]
    omega

/-- Telescoping along the first `j` rows of one square. -/
theorem along_rows (F : Finset (Site p)) (s : Bool) (k : ℕ)
    (ho : o = 0 ∨ o = p*p) (hj : j ≤ p) :
    turns F s k (o+p*j) - turns F s k o =
      vertical p j 0 (pos F s (o+p*j) k) - vertical p 0 0 (pos F s o k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have pre := ih (by omega)
    have next := along_row F s k ho hj le_rfl
    rw [vertical_row] at next
    rw [Nat.mul_succ,← Nat.add_assoc]
    omega

/-- Each fixed blank contributes a net signed turn of one in the
early group and minus one in the late group. At the join the two
squares have complementary vertical directions. -/
theorem fixed_turns (hf : lineSupport F s ∈ supports p a b)
    (hk : k < p) (ka : k ≠ a) :
    turns F s k (length p) = if k < a then 1 else -1 := by
  have h := along_rows F s k (o := 0) (.inl rfl) le_rfl
  have g := along_rows F s k (o := p*p) (.inr rfl) le_rfl
  have e : turns F s k 0 = 0 := by simp [turns]
  rw [zero_add,e,pos,refl_apply] at h
  rw [show p*p+p*p = length p by unfold length; omega,fixed_end hf hk ka] at g
  have mid := blank_join hf hk
  have lim := pos_lt F s (show p*p ≤ length p by unfold length; omega)
    (show k < 2*p by omega)
  unfold vertical at h g
  split_ifs at h g ⊢ <;> omega

/-- Reindex a path's signed turns by the actual sites on its line.
Every site occurs exactly at its own comparison time. -/
theorem turns_eq_sum (F : Finset (Site p)) (s : Bool) (k : ℕ) :
    turns F s k (length p) = ∑ x ∈ F with side x = s, turn F x k := by
  rw [turns,sum_comm,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : side x = s
  · subst s
    rw [sum_eq_single_of_mem (time (localSite x)) (mem_range.mpr (time_lt _))]
    · simp [siteAt_time]
    exact fun t _ ne => ite_eq_right (fun h => ne (of_siteAt h).2.symm)
  · rw [ite_eq_right e]
    exact sum_eq_zero fun _ _ => ite_eq_right (fun h => e (of_siteAt h).1)

/-- At a contact the weighted sum of the turns over blank inputs is
the charge. Physical inputs need no term since they have weight zero. -/
theorem sum_turn (F : Finset (Site p)) (x : Site p) (a : ℕ) :
    ∑ k ∈ range p, weight p a k * turn F x k = localCharge a F x := by
  simp only [turn, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq,
    mem_range, localCharge]
  unfold weight
  split_ifs <;> rfl

/-- On a line, the contact charges sum to the sum of the absolute
weights of the blank inputs. This includes the zero at the extra blank. -/
theorem line_total (hf : lineSupport F s ∈ supports p a b) :
    ∑ x ∈ F with side x = s, localCharge a F x =
      ∑ k ∈ range p, if k < a then (a : ℤ) - k else (k : ℤ) - a := by
  simp_rw [← sum_turn]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_sum,← turns_eq_sum,weight,ite_eq_left (mem_range.mp hk)]
  by_cases ka : k = a
  · subst k
    simp
  rw [fixed_turns hf (mem_range.mp hk) ka]
  split <;> ring

/-- Twice the sum of the first `n` nonnegative integers. -/
theorem twice_indices (n : ℕ) : 2 * ∑ k ∈ range n, (k : ℤ) = (n : ℤ) * (n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring

/-- **Lemma 4** in doubled form. The blank weights on an ordinary line
contribute the two triangular numbers, including at zero rank. -/
theorem twice_line (hp : p = a+b+1) (hf : lineSupport F s ∈ supports p a b) :
    2 * (∑ x ∈ F with side x = s, localCharge a F x) =
      (a : ℤ) * (a+1) + (b : ℤ) * (b+1) := by
  rw [line_total hf]
  have lo (k : ℕ) (h : k ∈ range a) :
      (if k < a then (a : ℤ) - k else (k : ℤ) - a) = (a : ℤ) - k :=
    ite_eq_left (mem_range.mp h)
  have hi (k : ℕ) (_ : k ∈ range (b+1)) :
      (if a+k < a then (a : ℤ) - ↑(a+k) else (↑(a+k) : ℤ) - a) = (k : ℤ) := by
    rw [ite_eq_right (by omega)]
    push_cast
    ring
  rw [show p = a+(b+1) by omega,sum_range_add,sum_congr rfl lo,sum_congr rfl hi,
    sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_add,mul_sub,twice_indices,twice_indices]
  push_cast
  ring

/-- The two line charges of a full ordinary facet sum to
`a(a+1)+b(b+1)`. Both lines were read in their own joined order. -/
theorem facet_total {F : Finset (Site (a+b+1))} (hf : F ∈ circularFacets a b) :
    ∑ x ∈ F, charge a b F x = (a : ℤ) * (a+1) + (b : ℤ) * (b+1) := by
  have h := twice_line rfl (facet_line hf false)
  have g := twice_line (by simp; omega) (facet_line hf true)
  have split : (∑ x ∈ F, charge a b F x) =
      (∑ x ∈ F with side x = false, localCharge a F x) +
      ∑ x ∈ F with side x = true, localCharge b F x := by
    rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    cases e : side x <;> simp [charge,e]
  simp only [ite_true] at h g
  omega

end SymFun.HookRibbon.Circular.Tours.Ridge
