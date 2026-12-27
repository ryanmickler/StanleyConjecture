import StanleyConj.HookRibbonToursSize
import StanleyConj.HookRibbonToursExits

/-!
# The fixed blank pairs for supports of the prescribed size

We prove equation (4) of Codex's unpublished `bdd_circular_ridges.md`,
§3 at `52e4bc7`. In the equality case of the size bound the balance
vanishes. Thus at every top blank, the two lists have equal prefix
counts and the opposite right position also holds a blank. The input
indices then follow from their order.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a b i j z : ℕ} {S : Finset (LSite p)} {c : Bool}

/-- Decreasing comparisons never interchange two blanks. -/
theorem sorted_blanks (S : Finset (LSite p)) (c : Bool) (t : ℕ)
    (h : i < j) (hj : j < p) : sorted S c t i < sorted S c t j := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [sorted]
    unfold compareAt
    split_ifs with hc hs
    · exact ih
    · have ne : sorted S c t j ≠ lower p t+1 := by
        intro e
        have le := hs.1
        rw [← e,symm_apply_apply] at le
        omega
      simp only [trans_apply,swap_apply_def]
      split_ifs <;> omega
    · exact ih

/-- Counting the blanks before a position by their initial indices. -/
theorem blank_count (σ : Perm ℕ) (z i : ℕ)
    (h : ∀ k < p, σ k < z ↔ k < i) :
    countGE σ p z + min i p = z := by
  induction p with
  | zero => simp [countGE]
  | succ p ih =>
    have e := ih (fun k hk => h k (by omega))
    simp only [countGE_drop σ p z,h p (by omega)] at e
    split at e <;> omega

/-- A blank's input number is the number of earlier blanks. -/
theorem blank_position (S : Finset (LSite p)) (c : Bool) (hi : i < p) :
    countGE (exits S c) p (exits S c i) + i = exits S c i := by
  have h := blank_count (p := p) (exits S c) (exits S c i) i (by
    intro k hk
    constructor
    · intro lt
      by_contra! le
      rcases le.eq_or_lt with rfl | l
      · exact lt_irrefl _ lt
      · exact lt.asymm (sorted_blanks S c _ l hk)
    · exact fun l => sorted_blanks S c _ l hi)
  rwa [min_eq_left hi.le] at h

/-- Appending positions adds at most one blank per position. -/
theorem countGE_lipschitz (σ : Perm ℕ) (q : ℕ) (h : i ≤ j) :
    countGE σ q j + i ≤ countGE σ q i + j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => rw [countGE_succ]; split <;> omega

/-- The first blanks, up to the attained rank, exit at the top. -/
theorem blank_top (hi : i < p) (hr : i < chainLenFrom S c 0) :
    exits S c i < p := by
  by_contra! h
  have ht := top_full S c 0
  unfold topGE at ht
  rw [Nat.add_zero,Nat.sub_zero] at ht
  have := blank_position S c hi
  have := countGE_lipschitz (exits S c) p h
  omega

/-- Dominance also holds when the outgoing threshold is zero for
both colours, including the first X source. -/
theorem dom_zero (h : LineFace a b S) (c : Bool) (hz : z ≤ p) :
    rightGE S (!c) 0 z ≤ topGE S c 0 z := by
  have le := mixed_counts h c 0 hz
  cases c
  · have e := top_step S false 0 z
    change rightGE S true 0 z ≤ topGE S false (0+1) z at le
    change rightGE S true 0 z ≤ topGE S false 0 z
    split at e <;> omega
  · exact le

/-- At an unused top position both thresholds of the two exit
lists agree, by the vanishing final balance. -/
theorem blank_tight_general (h : S ∈ supports p a b)
    (hi : i < p) (hz : z < p) (he : exits S c i = z) :
    rightGE S (!c) 0 z = topGE S c 0 z ∧
    rightGE S (!c) 0 (z+1) = topGE S c 0 z := by
  have bal := (support_equality_general h).2.2.2.1
  have e : balance p (topGE S c 0) (rightGE S (!c) 0) = 0 := by
    unfold pairBal at bal
    cases c <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega
  have free : topGE S c 0 (z+1) = topGE S c 0 z := by
    unfold topGE
    rw [countGE_succ,← he,symm_apply_apply,ite_eq_right (by omega : ¬ p+0 ≤ i),Nat.add_zero]
  have zero := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp e z (mem_range.mpr hz)
  simp only [freeAt,ite_eq_left free,one_mul] at zero
  have face := (mem_filter.mp h).2
  have lo := dom_zero face c hz.le
  have up := dom_zero face c (show z+1 ≤ p from hz)
  have mono : rightGE S (!c) 0 z ≤ rightGE S (!c) 0 (z+1) := by
    rw [rightGE_eq _ _ _ hz.le,rightGE_eq _ _ _ hz]
    exact height_mono le_rfl (by omega)
  omega

/-- At a top blank of an ordinary support the two counts agree. -/
theorem blank_tight (hp : p = a+b+1) (h : S ∈ supports p a b)
    (hi : i < p) (hz : z < p) (he : exits S c i = z) :
    rightGE S (!c) 0 z = topGE S c 0 z ∧
    rightGE S (!c) 0 (z+1) = topGE S c 0 z := by
  subst p
  exact blank_tight_general h hi hz he

/-- With complementary position indices, the corresponding blank input
indices are complementary among the `p` blanks. -/
theorem blanks_complement_general (h : S ∈ supports p a b)
    (hi : i < p) (hr : i < chainLenFrom S c 0) :
    exits S c i + exits S (!c) (p-1-i) + 1 = 2*p := by
  let z := exits S c i
  have hz : z < p := blank_top hi hr
  let w := 2*p-(z+1)
  obtain ⟨e,f⟩ := blank_tight_general h hi hz (c := c) rfl
  have u := right_compl S (!c) 0 hz.le
  have v := right_compl S (!c) 0 (show z+1 ≤ p from hz)
  rw [e,Nat.add_zero,Nat.sub_zero,show 2*p-z = w+1 by unfold w; omega,countGE_succ] at u
  rw [f,Nat.add_zero,Nat.sub_zero] at v
  let j := (exits S (!c)).symm w
  have hj : j < p := by
    change (exits S (!c)).symm w < p
    change countGE (exits S (!c)) p w + topGE S c 0 z = p at v
    split at u <;> omega
  have loc := blank_position S (!c) hj
  have ej : exits S (!c) j = w := apply_symm_apply _ _
  rw [ej] at loc
  have pre : topGE S c 0 z + i = z := blank_position S c hi
  change countGE (exits S (!c)) p w + topGE S c 0 z = p at v
  have ew : w + z + 1 = 2*p := by unfold w; omega
  have eq : p-1-i = j := by omega
  rw [eq,ej]
  change z + w + 1 = 2*p
  omega

/-- Top blanks of ordinary supports have complementary opposite inputs. -/
theorem blanks_complement (hp : p = a+b+1) (h : S ∈ supports p a b)
    (hi : i < p) (hr : i < chainLenFrom S c 0) :
    exits S c i + exits S (!c) (p-1-i) + 1 = 2*p := by
  subst p
  exact blanks_complement_general h hi hr

/-- **Fixed blank exits**, equation (4) in `bdd_circular_ridges.md`, §3.
For any support, the attained second rank is at least `p-1-a`, enough
to apply the complementary blank calculation when `a < i`. -/
theorem fixed_blank_exits_general (h : S ∈ supports p a b)
    (hi : i < p) (hne : i ≠ a) : exitPos S i = p+i := by
  obtain ⟨r₀,r₁,fw,_,_⟩ := support_equality_general h
  have eq : exits S false i + exits S true (p-1-i) + 1 = 2*p := by
    rcases lt_or_gt_of_ne hne with lt | gt
    · exact blanks_complement_general h hi (c := false) (by omega)
    · have e := blanks_complement_general h (c := true) (i := p-1-i) (by omega) (by omega)
      rw [show p-1-(p-1-i) = i by omega,Bool.not_true,Nat.add_comm (exits S true _)] at e
      exact e
  rw [← fw,← fw] at eq
  have e := (join_iff S (show i < 2*p by omega) (p-1-i)).mpr eq
  unfold exitPos
  omega

/-- Each ordinary blank other than the extra one has its prescribed exit. -/
theorem fixed_blank_exits (hp : p = a+b+1) (h : S ∈ supports p a b)
    (hi : i < p) (hne : i ≠ a) : exitPos S i = p+i := by
  subst p
  exact fixed_blank_exits_general h hi hne

end SymFun.HookRibbon.Circular.Tours
