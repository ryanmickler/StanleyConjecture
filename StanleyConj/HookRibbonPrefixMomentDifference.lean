import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Finite differences for the prefix first moment

We prove the reciprocity argument of *Exact prefix and circular counts*,
`prefix_count.md` at `6ea539c` §6, using cumulative counts on the
integers. A positive step of a difference operator can vary with the gap
being removed. This avoids choosing a common period for all linear
extensions.
-/

namespace SymFun.HookRibbon.Circular.PrefixMoment

open Finset

/-- A function killed by a finite sequence of positive-step differences. -/
inductive Stable : (ℤ → ℤ) → Prop
  | zero : Stable (fun _ => 0)
  | step {f : ℤ → ℤ} (w : ℤ) (hw : 0 < w)
      (h : Stable (fun n => f n - f (n-w))) : Stable f

variable {f g : ℤ → ℤ}

/-- Differences commute, so an extra difference preserves stability. -/
theorem Stable.diff (h : Stable f) (u : ℤ) : Stable (fun n => f n - f (n-u)) := by
  induction h with
  | zero => simpa using Stable.zero
  | @step f w hw _ ih =>
    apply Stable.step w hw
    convert ih using 1
    funext n
    dsimp only
    rw [show n-w-u = n-u-w by omega]
    omega

/-- Sums are killed by the concatenation of the two lists of steps. -/
theorem Stable.add (h : Stable f) (k : Stable g) : Stable (fun n => f n + g n) := by
  induction h generalizing g with
  | zero => simpa using k
  | @step f w hw _ ih =>
    apply Stable.step w hw
    convert ih (k.diff w) using 1
    funext n
    dsimp only
    omega

/-- Negation preserves the same annihilating differences. -/
theorem Stable.neg (h : Stable f) : Stable (fun n => -f n) := by
  induction h with
  | zero => simpa using Stable.zero
  | @step f w hw _ ih =>
    apply Stable.step w hw
    convert ih using 1
    funext n
    dsimp only
    omega

/-- A stable function vanishing below zero vanishes everywhere. -/
theorem Stable.unique (h : Stable f) (hz : ∀ n, n < 0 → f n = 0) : ∀ n, f n = 0 := by
  induction h with
  | zero => exact fun _ => rfl
  | @step f w hw _ ih =>
    have hd := ih (by intro n hn; dsimp only; rw [hz _ hn, hz (n-w) (by omega), sub_self])
    have eq (n : ℤ) (k : ℕ) : f n = f (n-k*w) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [ih,show n-(↑(k+1 : ℕ))*w = n-k*w-w by push_cast; ring]
        exact sub_eq_zero.mp (hd _)
    intro n
    rw [eq n (n.toNat+1)]
    apply hz
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ w by omega)
      (show 0 ≤ (↑(n.toNat+1 : ℕ) : ℤ) by omega)
    omega

/-- The two cumulative counts have reciprocal degree enumerators
in dimension d when their signed reflection is stable. -/
def Reciprocal (d : ℕ) (f g : ℤ → ℤ) : Prop :=
  Stable (fun n => f n + (-1)^d * g (-1-n))

/-- A zero-dimensional shift and its negative give complementary steps. -/
theorem reciprocal_zero (r : ℤ) : Reciprocal 0
    (fun n => if r ≤ n then 1 else 0) (fun n => if -r ≤ n then 1 else 0) := by
  unfold Reciprocal
  apply Stable.step 1 (by decide)
  convert Stable.zero using 1
  funext n
  simp only [pow_zero,one_mul]
  split_ifs <;> omega

/-- Adding a free gap of cost w to both sides, with the second
mandatory shift larger by w, raises the dimension by one. -/
theorem Reciprocal.step {d : ℕ} {f' g' : ℤ → ℤ} (w : ℤ) (hw : 0 < w)
    (h : Reciprocal d f' g') (hf : ∀ n, f n - f (n-w) = f' n)
    (hg : ∀ n, g (n+w) - g n = g' n) : Reciprocal (d+1) f g := by
  unfold Reciprocal at *
  apply Stable.step w hw
  convert h using 1
  funext n
  rw [← hf,← hg,show -1-(n-w) = -1-n+w by omega,pow_succ]
  ring

/-- A finite sum of reciprocal pairs is reciprocal in the same dimension. -/
theorem Reciprocal.sum {ι : Type} {d : ℕ} (s : Finset ι) (u v : ι → ℤ → ℤ)
    (h : ∀ i ∈ s, Reciprocal d (u i) (v i)) :
    Reciprocal d (fun n => ∑ i ∈ s, u i n) (fun n => ∑ i ∈ s, v i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Reciprocal] using Stable.zero
  | @insert i s hi ih =>
    have hi' := h i (mem_insert_self _ _)
    have hs := ih fun j hj => h j (mem_insert_of_mem hj)
    unfold Reciprocal at *
    convert hi'.add hs using 1
    funext n
    dsimp only
    rw [sum_insert hi,sum_insert hi]
    ring

/-- Cumulative count for d unit gaps, with an arbitrary integral shift. -/
def bin (d : ℕ) (r n : ℤ) : ℤ := if r ≤ n then ((n-r).toNat + d).choose d else 0

/-- Pascal's identity removes one unit gap. -/
theorem bin_diff (d : ℕ) (r n : ℤ) : bin (d+1) r n - bin (d+1) r (n-1) = bin d r n := by
  unfold bin
  by_cases h : r ≤ n-1
  · rw [ite_eq_left (by omega : r ≤ n),ite_eq_left h]
    rw [show (n-r).toNat + (d+1) = ((n-r).toNat + d).succ by omega,Nat.choose_succ_succ,
      show (n-1-r).toNat + (d+1) = (n-r).toNat + d by omega]
    simp [Nat.succ_eq_add_one, show r ≤ n by omega]
  rw [ite_eq_right h]
  by_cases e : r = n
  · subst r; simp
  simp [show ¬ r ≤ n by omega]

/-- For d unit gaps, complementary shifts have reciprocal counts. -/
theorem bin_reciprocal (d : ℕ) (r : ℤ) :
    Reciprocal d (bin d r) (bin d (d-r)) := by
  induction d with
  | zero => simpa [Reciprocal,bin] using reciprocal_zero r
  | succ d ih =>
    apply Reciprocal.step 1 (by decide) ih (bin_diff _ _)
    intro n
    have sh (m : ℤ) : bin (d+1) (↑(d+1 : ℕ)-r) (m+1) = bin (d+1) (d-r) m := by
      unfold bin
      rw [show m+1-(↑(d+1 : ℕ)-r) = m-(↑d-r) by omega]
      split_ifs <;> first | rfl | omega
    rw [sh,show bin (d+1) (↑(d+1 : ℕ)-r) n = bin (d+1) (d-r) (n-1) by
      simpa using sh (n-1)]
    exact bin_diff _ _ _


variable {ι : Type}

/-- Two reciprocal partners of one series agree if both vanish at negative indices. -/
theorem Reciprocal.unique {d : ℕ} {u : ℤ → ℤ} (h : Reciprocal d f g)
    (k : Reciprocal d u g) (hf : ∀ n, n < 0 → f n = 0)
    (hu : ∀ n, n < 0 → u n = 0) : ∀ n, f n = u n := by
  unfold Reciprocal at h k
  have hs : Stable (fun n => f n - u n) := by
    convert h.add k.neg using 1
    funext n
    omega
  exact fun n => sub_eq_zero.mp (hs.unique (fun m hm => by rw [hf m hm,hu m hm,sub_self]) n)

/-- Removing all d unit gaps recovers the cumulative distribution of the shifts. -/
theorem bin_cancel (s : Finset ι) (d : ℕ) (u v : ι → ℤ)
    (h : ∀ n, ∑ i ∈ s, bin d (u i) n = ∑ i ∈ s, bin d (v i) n) :
    ∀ n, ∑ i ∈ s, bin 0 (u i) n = ∑ i ∈ s, bin 0 (v i) n := by
  induction d with
  | zero => exact h
  | succ d ih =>
    apply ih
    intro n
    simp only [← bin_diff d, sum_sub_distrib,h]

/-- Summing the distribution function up to a common bound counts the
distance of a shift from that bound. -/
theorem step_sum (N r : ℕ) (h : r ≤ N) :
    ∑ i ∈ range N, bin 0 r i = (N : ℤ) - r := by
  induction N, h using Nat.le_induction with
  | base =>
    rw [sub_self]
    exact sum_eq_zero fun i hi => by simp [bin, (mem_range.mp hi).not_ge]
  | succ N h ih =>
    rw [sum_range_succ,ih]
    simp [bin,h]
    omega

/-- Equal cumulative binomial counts imply equal first moments. -/
theorem sum_shifts (s : Finset ι) (d N : ℕ) (u v : ι → ℕ)
    (hu : ∀ i ∈ s, u i ≤ N) (hv : ∀ i ∈ s, v i ≤ N)
    (h : ∀ n, ∑ i ∈ s, bin d (u i) n = ∑ i ∈ s, bin d (v i) n) :
    ∑ i ∈ s, u i = ∑ i ∈ s, v i := by
  have he := sum_congr (rfl : range N = _) (fun i _ =>
    bin_cancel s d (fun j => u j) (fun j => v j) h (i : ℤ))
  rw [sum_comm, sum_comm (s := range N) (t := s)] at he
  rw [sum_congr rfl (fun i hi => step_sum _ _ (hu i hi)),
      sum_congr rfl (fun i hi => step_sum _ _ (hv i hi)),
      sum_sub_distrib,sum_sub_distrib] at he
  have eq := sub_right_inj.mp he
  exact_mod_cast eq

/-- The prefix moment follows from reciprocity with strict translation cost L. -/
theorem moment (s : Finset ι) (d L D : ℕ) (r : ι → ℕ) (hD : d = L + D)
    (hr : ∀ i ∈ s, r i ≤ d)
    (h : Reciprocal d (fun n => ∑ i ∈ s, bin d (r i) (n-L))
                      (fun n => ∑ i ∈ s, bin d (r i) n)) :
    D * s.card = 2 * ∑ i ∈ s, r i := by
  have k : Reciprocal d (fun n => ∑ i ∈ s, bin d (↑d-r i) n)
      (fun n => ∑ i ∈ s, bin d (r i) n) := by
    apply Reciprocal.sum
    intro i _
    simpa only [sub_sub_cancel] using bin_reciprocal d ((d : ℤ)-r i)
  have eq := h.unique k
    (by intro n hn; exact sum_eq_zero fun i _ => by simp [bin, show ¬ (r i : ℤ) ≤ n-L by omega])
    (by intro n hn; exact sum_eq_zero fun i hi => by
          have := hr i hi
          simp [bin, show ¬ (↑d : ℤ)-r i ≤ n by omega])
  have e : ∑ i ∈ s, (r i + L) = ∑ i ∈ s, (d-r i) := by
    apply sum_shifts s d (d+L) _ _ (fun i hi => by have := hr i hi; omega) (by intros; omega)
    intro n
    refine Eq.trans ?_ ((eq n).trans ?_)
    · refine sum_congr rfl fun i _ => ?_
      dsimp only [bin]
      rw [show n-↑(r i + L) = n-L-r i by omega]
      split_ifs <;> first | rfl | omega
    · exact sum_congr rfl fun i hi => by rw [Nat.cast_sub (hr i hi)]
  rw [sum_add_distrib,sum_const,smul_eq_mul] at e
  have t := sum_congr (rfl : s = _) (fun i hi => Nat.sub_add_cancel (hr i hi))
  rw [sum_add_distrib,sum_const,smul_eq_mul,← e,hD, mul_add] at t
  rw [mul_comm D]
  omega

end SymFun.HookRibbon.Circular.PrefixMoment
