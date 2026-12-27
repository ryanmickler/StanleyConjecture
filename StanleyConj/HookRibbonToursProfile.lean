import StanleyConj.HookRibbonToursBlanks

/-!
# Excesses of the two exit counts at successive cuts

We use the equality case of the size bound to prove the matching assertion
of Lemma 3 in Codex's unpublished `bdd_circular_ridges.md`, §2 at
`52e4bc7`. We now scan the physical sources from left to right, as in
`stackMatch`. At a marked source we remove a right exit from the suffix.
This increases one profile by one above its target. Removing a top exit has
the opposite effect. Zero local losses imply that each profile remains
nondecreasing in the target threshold.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset

variable {p a b i n t z : ℕ} {S : Finset (LSite p)} {c : Bool}

/-- The first source index of a given colour after reading `n` positions. -/
def threshold (c : Bool) (n : ℕ) := (n + (!c).toNat) / 2

/-- At a physical cut, the excess of top over right exits below `t`
among the sources still to be read. The colour refers to the top list. -/
def profile (S : Finset (LSite p)) (n : ℕ) (c : Bool) (t : ℕ) :=
  topGE S c (threshold c n) t - rightGE S (!c) (threshold (!c) n) t

/-- A physical position determines one colour and one index. -/
theorem physical_index (hn : n < 2*p) : ∃ (c : Bool) (i : ℕ), i < p ∧ n = 2*i+c.toNat := by
  by_cases h : n % 2 = 0
  · exact ⟨false,n/2,by omega,by simp; omega⟩
  · exact ⟨true,n/2,by omega,by simp; omega⟩

/-- The four thresholds just before and after one source. -/
theorem thresholds (c : Bool) (i : ℕ) :
    threshold c (2*i+c.toNat) = i ∧ threshold c (2*i+c.toNat+1) = i+1 ∧
    threshold (!c) (2*i+c.toNat) = i+c.toNat ∧
    threshold (!c) (2*i+c.toNat+1) = i+c.toNat := by
  cases c <;> simp [threshold] <;> omega

/-- Removing the source from its own top list lowers the profile by
one exactly for thresholds strictly above its exit. -/
theorem profile_top (h : LineFace a b S) (c : Bool) (i : ℕ) (ht : t ≤ p) :
    profile S (2*i+c.toNat) c t = profile S (2*i+c.toNat+1) c t +
      if exits S c (p+i) < t then 1 else 0 := by
  obtain ⟨a₀,a₁,b₀,b₁⟩ := thresholds c i
  have dom := mixed_counts h c (i+c.toNat) ht
  rw [show i+c.toNat+(!c).toNat = i+1 by cases c <;> simp] at dom
  simp only [profile,a₀,a₁,b₀,b₁]
  rw [top_step S c i]
  split <;> omega

/-- Removing the source from its own right list raises the other
profile by one exactly when that exit was counted. -/
theorem profile_right (h : LineFace a b S) (c : Bool) (hi : i < p) (ht : t ≤ p) :
    profile S (2*i+c.toNat+1) (!c) t = profile S (2*i+c.toNat) (!c) t +
      if 2*p-t ≤ exits S c (p+i) then 1 else 0 := by
  obtain ⟨a₀,a₁,b₀,b₁⟩ := thresholds c i
  have dom := mixed_counts h (!c) i ht
  simp only [profile,Bool.not_not,a₀,a₁,b₀,b₁] at dom ⊢
  have e := right_step S c hi ht
  split_ifs at * <;> omega

/-- A profile vanishes at the target of a top exit just before the
corresponding source is removed. -/
theorem top_zero_general (h : S ∈ supports p a b)
    (hi : i < p) (hz : z < p) (he : exits S c (p+i) = z) :
    profile S (2*i+c.toNat) c z = 0 := by
  have e := (support_equality_general h).2.2.2.2 c i hi
  simp only [loss,he,ite_eq_left hz] at e
  rw [profile_top (mem_filter.mp h).2 c i hz.le,he,ite_eq_right (lt_irrefl _),Nat.add_zero]
  obtain ⟨_,a₁,_,b₁⟩ := thresholds c i
  simpa only [profile,a₁,b₁] using e

/-- The profile of an ordinary support vanishes at every top target being read. -/
theorem top_zero (hp : p = a+b+1) (h : S ∈ supports p a b)
    (hi : i < p) (hz : z < p) (he : exits S c (p+i) = z) :
    profile S (2*i+c.toNat) c z = 0 := by
  subst p
  exact top_zero_general h hi hz he

/-- At a right exit the opposite profile vanishes up to and including
the threshold immediately above the exit, provided the profile is
nondecreasing. Here we establish the endpoint equality. -/
theorem right_zero_general (h : S ∈ supports p a b)
    (hi : i < p) (hz : z < p) (he : exits S c (p+i) = 2*p-1-z) :
    profile S (2*i+c.toNat) (!c) (z+1) = 0 := by
  have e := (support_equality_general h).2.2.2.2 c i hi
  have lt : ¬ 2*p-1-z < p := by omega
  have eq : 2*p-(2*p-1-z) = z+1 := by omega
  simp only [loss,he,ite_eq_right lt,eq] at e
  obtain ⟨a₀,_,b₀,_⟩ := thresholds c i
  simpa only [profile,Bool.not_not,a₀,b₀] using e

/-- For ordinary supports the opposite profile vanishes immediately above a right exit. -/
theorem right_zero (hp : p = a+b+1) (h : S ∈ supports p a b)
    (hi : i < p) (hz : z < p) (he : exits S c (p+i) = 2*p-1-z) :
    profile S (2*i+c.toNat) (!c) (z+1) = 0 := by
  subst p
  exact right_zero_general h hi hz he

/-- A single target contributes at most one incoming right exit. -/
theorem right_unit (S : Finset (LSite p)) (c : Bool) (i : ℕ) (ht : t < p) :
    rightGE S c i (t+1) ≤ rightGE S c i t + 1 := by
  have m := right_compl S c i ht.le
  have n := right_compl S c i (show t+1 ≤ p from ht)
  rw [show 2*p-t = 2*p-(t+1)+1 by omega,countGE_succ] at m
  split at m <;> omega

/-- Initially the profiles increase weakly. When no top exit occurs
at a target, the final balance of the right-to-left count forces zero
excess there. -/
theorem profile_initial_general (h : S ∈ supports p a b) (c : Bool) (ht : t < p) :
    profile S 0 c t ≤ profile S 0 c (t+1) := by
  have th (d : Bool) : threshold d 0 = 0 := by cases d <;> rfl
  simp only [profile,th]
  rcases top_steps S c 0 t ht with free | inc
  · have bal := (support_equality_general h).2.2.2.1
    have e : balance p (topGE S c 0) (rightGE S (!c) 0) = 0 := by
      unfold pairBal at bal
      cases c <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega
    have z := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp e t (mem_range.mpr ht)
    simp only [freeAt,ite_eq_left free,one_mul] at z
    exact z.trans_le (Nat.zero_le _)
  · have := right_unit S (!c) 0 ht
    omega

/-- The first profiles are nondecreasing for ordinary supports. -/
theorem profile_initial (hp : p = a+b+1) (h : S ∈ supports p a b) (c : Bool) (ht : t < p) :
    profile S 0 c t ≤ profile S 0 c (t+1) := by
  subst p
  exact profile_initial_general h c ht

/-- In the equality case all profiles remain nondecreasing as functions
of the threshold. Subtracting one above a top exit is safe because the
old value at that exit is zero. -/
theorem profile_step_general (h : S ∈ supports p a b) (hn : n ≤ 2*p)
    (c : Bool) (ht : t < p) : profile S n c t ≤ profile S n c (t+1) := by
  induction n with
  | zero => exact profile_initial_general h c ht
  | succ n ih =>
    have prev := ih (by omega)
    obtain ⟨d,i,hi,rfl⟩ := physical_index (p := p) (show n < 2*p from hn)
    have hf := (mem_filter.mp h).2
    by_cases e : c = d
    · subst c
      have l := profile_top hf d i ht.le
      have r := profile_top hf d i (show t+1 ≤ p from ht)
      by_cases eq : exits S d (p+i) = t
      · have := top_zero_general h hi ht eq
        split at l <;> omega
      · split_ifs at l r <;> omega
    · have e' : c = !d := by cases c <;> cases d <;> simp_all
      subst c
      rw [profile_right hf d hi ht.le,profile_right hf d hi (show t+1 ≤ p from ht)]
      split_ifs <;> omega

/-- Adjacent thresholds have ordered profile values at every ordinary cut. -/
theorem profile_step (hp : p = a+b+1) (h : S ∈ supports p a b) (hn : n ≤ 2*p)
    (c : Bool) (ht : t < p) : profile S n c t ≤ profile S n c (t+1) := by
  subst p
  exact profile_step_general h hn c ht

/-- Prefix excesses are monotone at every physical cut. -/
theorem profile_mono_general (h : S ∈ supports p a b) (hn : n ≤ 2*p)
    (c : Bool) (hle : t ≤ z) (hz : z ≤ p) : profile S n c t ≤ profile S n c z := by
  induction hle with
  | refl => exact le_rfl
  | step le ih => exact (ih (by omega)).trans (profile_step_general h hn c hz)

/-- At ordinary ranks the profiles are monotone on the full threshold interval. -/
theorem profile_mono (hp : p = a+b+1) (h : S ∈ supports p a b) (hn : n ≤ 2*p)
    (c : Bool) (hle : t ≤ z) (hz : z ≤ p) : profile S n c t ≤ profile S n c z := by
  subst p
  exact profile_mono_general h hn c hle hz

end SymFun.HookRibbon.Circular.Tours
