import StanleyConj.HookRibbonToursSweep

/-!
# Size and reducedness from the two sorting grids

We prove the support bound of Proposition 6, equation (8), of Codex's unpublished
`bdd_circular_chains.md`, §5 at `52e4bc7`, retaining the local losses of the two-list comparison.
At equality we obtain rank bounds and agreement of the decreasing-sort and actual forward
permutations, extending the ordinary case of `bdd_circular_ridges.md`, §2 at the same commit.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset

variable {p a b i j : ℕ} {S : Finset (LSite p)} {c : Bool}

/-- Sum of local excesses in one suffix. -/
def losses (S : Finset (LSite p)) (c : Bool) (i : ℕ) :=
  ∑ x ∈ Ico i p, loss S c x

/-- Contribution from this colour to the left side of the count.
The index term compensates for sources still to be processed. -/
def cost (S : Finset (LSite p)) (c : Bool) (i : ℕ) :=
  p*(p-i) + losses S c i + (i+c.toNat)*chainLenFrom S c i

/-- The right side counts inversion charges and the attained suffix
rank multiplied by the side length of the square. -/
def credit (S : Finset (LSite p)) (c : Bool) (i : ℕ) :=
  (∑ x ∈ Ico i p, charge (exits S c) (p+x)) + p * chainLenFrom S c i

/-- Adding the two balances and the number of pairs of marked suffix
positions gives the full left side at a cut. -/
def total (S : Finset (LSite p)) (c : Bool) (i j : ℕ) :=
  cost S c i + cost S (!c) j + pairBal S c i j +
    (chainLenFrom S c i + chainLenFrom S (!c) j).choose 2

/-- Reversing the order of the summands does not change the total. -/
theorem total_symm (S : Finset (LSite p)) (c : Bool) (i j : ℕ) :
    total S c i j = total S (!c) j i := by
  unfold total
  rw [pairBal_symm S c,Bool.not_not,Nat.add_comm (cost S c i),
    Nat.add_comm (chainLenFrom S c i)]

/-- The count is preserved when the next source is included. The term
for marked pairs increases by the previous rank sum at a right exit. -/
theorem total_step (h : LineFace a b S) (hi : i < p) (hj : j = i+c.toNat)
    (prev : total S c (i+1) j ≤ credit S c (i+1) + credit S (!c) j) :
    total S c i j ≤ credit S c i + credit S (!c) j := by
  have ep : p*(p-i) = p*(p-(i+1)) + p := by
    rw [show p-i = p-(i+1)+1 by omega,Nat.mul_succ]
  have ls : losses S c i = loss S c i + losses S c (i+1) := by
    unfold losses
    rw [sum_eq_sum_Ico_succ_bot hi]
  have cr : credit S c i = charge (exits S c) (p+i) +
      (∑ x ∈ Ico (i+1) p, charge (exits S c) (p+x)) + p*chainLenFrom S c i := by
    unfold credit
    rw [sum_eq_sum_Ico_succ_bot hi]
  rw [cr]
  unfold total at prev ⊢
  unfold credit cost at prev ⊢
  rw [ep,ls]
  have mul : (i+1+c.toNat) * chainLenFrom S c (i+1) =
      (i+c.toNat) * chainLenFrom S c (i+1) + chainLenFrom S c (i+1) := by ring
  rcases sweep h c hi hj with ⟨rank,bal⟩ | ⟨rank,bal⟩
  · rw [rank]
    omega
  · have same := top_full S (!c) j
    have le : j ≤ p := by cases c <;> simp at hj <;> omega
    rw [rank,Nat.mul_succ,Nat.mul_succ,
      show chainLenFrom S c (i+1)+1+chainLenFrom S (!c) j =
        chainLenFrom S c (i+1)+chainLenFrom S (!c) j+1 by omega,
      Nat.choose_succ_succ' _ 1,Nat.choose_one_right,show (1:ℕ)+1 = 2 by rfl]
    omega

/-- The right-to-left count at every cut just before an X source. -/
theorem total_le (h : LineFace a b S) (hi : i ≤ p) :
    total S false i i ≤ credit S false i + credit S true i := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have rank (c : Bool) : chainLenFrom S c p = 0 := by
      have := chainLen_width S c p
      omega
    have bal (c : Bool) : balance p (topGE S c p) (rightGE S (!c) p) = 0 := by
      apply sum_eq_zero
      intro t ht
      have := top_count S c p (mem_range.mp ht).le
      have eq : topGE S c p t = 0 := by
        unfold topGE exits
        have := mem_range.mp ht
        omega
      simp [eq]
    have hb : pairBal S false p p = 0 := by
      unfold pairBal
      rw [bal,Nat.zero_add]
      exact bal true
    simp [total,cost,losses,credit,hb,rank]
  | of_succ i hi ih =>
    have atY : total S true (i+1) (i+1) ≤ credit S true (i+1) + credit S false (i+1) := by
      rw [total_symm,add_comm (credit S true _)]
      exact ih
    have y := total_step h hi (c := true) (j := i+1) rfl atY
    apply total_step h hi (c := false) (j := i) rfl
    rw [total_symm,add_comm (credit S false _)]
    exact y

/-- Binomial identity for the terminal rank correction. -/
theorem binom_comp {r p : ℕ} (h : r ≤ p) :
    (p-r).choose 2 + p*r = p.choose 2 + r.choose 2 + r := by
  have e : p-r+r = p := Nat.sub_add_cancel h
  have f : (p-r)*(p-r) + 2*(p*r) = p*p + r*r := by
    calc
      _ = (p-r)*(p-r) + 2*((p-r+r)*r) := by rw [e]
      _ = (p-r+r)*(p-r+r) + r*r := by ring
      _ = _ := by rw [e]
  have := two_mul_choose_two_add (p-r)
  have := two_mul_choose_two_add r
  have := two_mul_choose_two_add p
  omega

/-- The two local losses, the final balances and the number of pairs
of missing ranks all occur on the same side of the inversion bound. -/
theorem inversion_lower (h : LineFace a b S) :
    2*(p*p) + pairBal S false 0 0 + losses S false 0 + losses S true 0 +
        (p-(chainLenFrom S false 0 + chainLenFrom S true 0)).choose 2 ≤
      inversions (exits S false) (2*p) + inversions (exits S true) (2*p) +
        p.choose 2 + chainLenFrom S false 0 := by
  have main := total_le h (Nat.zero_le p)
  simp only [total,cost,credit,Bool.not_false,Bool.toNat_false,Bool.toNat_true,
    Nat.sub_zero,Nat.zero_add,zero_mul,one_mul,Nat.Ico_zero_eq_range] at main
  have r : chainLenFrom S false 0 + chainLenFrom S true 0 ≤ p := by
    have m := mixed_suffix h true 0
    simpa [add_comm] using m
  have e := binom_comp r
  rw [Nat.mul_add] at e
  have := charge_le S false
  have := charge_le S true
  omega

/-- **Proposition 6, equation (8)** of `bdd_circular_chains.md`, §5.
We keep the final balances and all local losses in the size inequality. -/
theorem size_bound (h : LineFace a b S) :
    S.card + pairBal S false 0 0 + losses S false 0 + losses S true 0 +
        (p-(chainLenFrom S false 0 + chainLenFrom S true 0)).choose 2 ≤
      p.choose 2 + chainLenFrom S false 0 := by
  have up := (pair_bound S).1
  have lo := inversion_lower h
  unfold exits at lo
  omega

/-- **Equality for any support of the prescribed size.** The first
rank is attained, the sum of the two attained ranks is at least
`p-1`, and both forward permutations agree with decreasing sort.
The final balance and all local losses vanish. These conclusions
use only the cardinality and face tests defining `supports`. -/
theorem support_equality_general (h : S ∈ supports p a b) :
    chainLenFrom S false 0 = a ∧ p-1 ≤ a + chainLenFrom S true 0 ∧
    (∀ c, forward S c (p*p) = exits S c) ∧ pairBal S false 0 0 = 0 ∧
    ∀ c i, i < p → loss S c i = 0 := by
  obtain ⟨hsize,hf⟩ := mem_filter.mp h
  have card := (mem_powersetCard.mp hsize).2
  have ha : chainLenFrom S false 0 ≤ a := by
    obtain ⟨C,hs,hc,_,e⟩ := longest S false 0
    exact e ▸ hf.1 C (mem_powerset.mpr hs) hc
  have bound := size_bound hf
  have gap := Nat.choose_eq_zero_iff.mp
    (show (p-(chainLenFrom S false 0 + chainLenFrom S true 0)).choose 2 = 0 by omega)
  refine ⟨by omega,by omega,?_,by omega,?_⟩
  · apply (pair_bound S).2
    have lo := inversion_lower hf
    unfold exits at lo
    omega
  · intro c i hi
    have sum : losses S c 0 = 0 := by cases c <;> omega
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp sum i
      (mem_Ico.mpr ⟨Nat.zero_le i,hi⟩)

/-- At residual ranks the attained second rank is either the bound
or exactly one less. This includes zero ranks. -/
theorem residual_rank (hp : p = a+b) (h : S ∈ supports p a b) :
    chainLenFrom S true 0 = b ∨ chainLenFrom S true 0 + 1 = b := by
  have gap := (support_equality_general h).2.1
  obtain ⟨C,hs,hc,_,e⟩ := longest S true 0
  have := (mem_filter.mp h).2.2.1 C (mem_powerset.mpr hs) hc
  omega

/-- **Equality for ordinary largest supports.** Both ranks are attained. Both
forward grids give the decreasing-sort permutations. The two balances
and every local excess vanish. -/
theorem support_equality (hp : p = a+b+1) (h : S ∈ supports p a b) :
    chainLenFrom S false 0 = a ∧ chainLenFrom S true 0 = b ∧
    (∀ c, forward S c (p*p) = exits S c) ∧ pairBal S false 0 0 = 0 ∧
    ∀ c i, i < p → loss S c i = 0 := by
  obtain ⟨ha,gap,rest⟩ := support_equality_general h
  obtain ⟨C,hs,hc,_,e⟩ := longest S true 0
  have := (mem_filter.mp h).2.2.1 C (mem_powerset.mpr hs) hc
  exact ⟨ha,by omega,rest⟩

end SymFun.HookRibbon.Circular.Tours
