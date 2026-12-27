import StanleyConj.HookRibbonLiftIntervals
import StanleyConj.HookRibbonLiftCut

/-!
# The crossing diagram meets all the prescribed interval bounds

We combine the necessity argument of Lemma 6 with equation (8) in
*Interval bounds and changes of matching in the hook degeneration*,
unpublished `bdd_circular_intervals.md` at `52e4bc7`, §§4–5.
We retain both extra slots as in GPT Astra 6.3, *A Boolean interval
partition of the residual circular complex*, unpublished
`residual_tour.md` at `786eebf`, §4,
Lemma 5. All cuts below refer to physical letters.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv Connected

variable {p a b i j k t : ℕ} {S T P : Finset (LSite p)} {E : Perm ℕ}

/-- Physical arcs from row `s` or later to a target strictly before
row `v`. The shift by one leaves both extra positions outside. -/
noncomputable def physicalScore (p a : ℕ) (E : Perm ℕ) (c : Bool) (s v : ℕ) :=
  intervalScore p a E c (2*(s+1)+c.toNat) (2*(v+1)+(!c).toNat)

/-- The prefix bounds on both colours, using the complement of the
right suffix. The first summand subtracts the omitted right slots
from the total `p-s` physical inputs in the source suffix. -/
def IntervalBounds (P : Finset (LSite p)) (a : ℕ) (E : Perm ℕ) : Prop :=
  ∀ c s v t, t ≤ p → p-s ≤ countGE (exits P c) (p+s) (2*p-t) +
    countGE (exits P (!c)) (p+v) t + physicalScore p a E c s v

/-- All blank X inputs give zero contribution in physical intervals,
so fixed blanks may be included when summing over a grid permutation. -/
theorem physicalScore_sum (p a : ℕ) (E : Perm ℕ) (c : Bool) (s v : ℕ) :
    physicalScore p a E c s v =
      ∑ x ∈ range (2*p), arcScore c (2*(s+1)+c.toNat) (2*(v+1)+(!c).toNat)
        (Xcoord p x) (Ycoord p (E x)) := by
  unfold physicalScore intervalScore
  have sub : extendedInputs p a ⊆ range (2*p) := fun _ hx => mem_range.mpr (mem_extendedInputs.mp hx).1
  apply sum_subset sub
  intro x hx h
  rw [mem_extendedInputs] at h
  have := mem_range.mp hx
  unfold onLine at h
  cases c <;> simp only [arcScore,Xcoord,Ycoord,Bool.false_eq_true,ite_true,ite_false] <;>
    exact ite_eq_right (by omega)

/-- Input on the X side at a simultaneous target index. X is read
backwards for an X source and forwards for a Y source. -/
def slotX (S : Finset (LSite p)) (c : Bool) (t : ℕ) :=
  (exits S false).symm (if c then t else 2*p-1-t)

/-- Distinct common target indices use distinct X inputs. -/
theorem slotX_inj (S : Finset (LSite p)) (c : Bool) (ht : t ≤ p) :
    Set.InjOn (slotX S c) (↑(range t) : Set ℕ) := by
  intro x hx y hy eq
  have := mem_range.mp hx
  have := mem_range.mp hy
  unfold slotX at eq
  have e := (exits S false).symm.injective eq
  split at e <;> omega

/-- If an incoming source in the suffix meets an outgoing top letter
below the target threshold, the joined arc contributes to the
physical interval. This also excludes an exposed target. -/
theorem slot_score (hs : S ∈ supports p a b) (c : Bool) (s v : ℕ) (ht : t < p)
    (src : p+s ≤ (exits S c).symm (2*p-1-t)) (dst : (exits S (!c)).symm t < p+v) :
    arcScore c (2*(s+1)+c.toNat) (2*(v+1)+(!c).toNat)
      (Xcoord p (slotX S c t)) (Ycoord p (exitPos S (slotX S c t))) = 1 := by
  let x := slotX S c t
  let y := (exits S true).symm (if c then 2*p-1-t else t)
  have hx : x < 2*p := by
    unfold x slotX
    rw [← finish_support hs]
    exact finish_input_lt _ _ (by split <;> omega)
  have meet : exitPos S x + y + 1 = 2*p := by
    apply (join_iff S hx _).mpr
    rw [(support_equality_general hs).2.2.1,(support_equality_general hs).2.2.1]
    unfold x slotX y
    rw [apply_symm_apply,apply_symm_apply]
    split <;> omega
  have line : onLine p a x := by
    refine ⟨hx,fun lt => ?_⟩
    by_contra ne
    have fixed := fixed_blank_exits_general hs lt ne
    cases c
    · change p+s ≤ x at src; omega
    · change p+s ≤ y at src; omega
  have block := Tours.block_iff hs line
  have atX : exits S false x = if c then t else 2*p-1-t := apply_symm_apply _ _
  change arcScore _ _ _ (Xcoord p x) (Ycoord p (exitPos S x)) = 1
  unfold Xcoord Ycoord at block
  cases c
  · change p+s ≤ x at src
    change y < p+v at dst
    simp only [Bool.false_eq_true,ite_false] at atX
    simp only [arcScore,Bool.false_eq_true,ite_false,Xcoord,Ycoord,
      Bool.not_false,Bool.toNat_false,Bool.toNat_true]
    split <;> omega
  · change p+s ≤ y at src
    change x < p+v at dst
    simp only [ite_true] at atX
    simp only [arcScore,ite_true,Xcoord,Ycoord,Bool.not_true,Bool.toNat_true,Bool.toNat_false]
    split <;> omega

/-- Necessity of the interval test before passing to the greedy
permutations of the prescribed sites. Count incoming letters one
target at a time and charge each deficit to the corresponding arc. -/
theorem exit_interval_bound (hs : S ∈ supports p a b) (c : Bool) (s v : ℕ) (ht : t ≤ p) :
    p-s ≤ countGE (exits S c) (p+s) (2*p-t) + countGE (exits S (!c)) (p+v) t +
      physicalScore p a (exitPos S) c s v := by
  let f := fun x => arcScore c (2*(s+1)+c.toNat) (2*(v+1)+(!c).toNat)
    (Xcoord p x) (Ycoord p (exitPos S x))
  have le : (∑ z ∈ range t, f (slotX S c z)) ≤ physicalScore p a (exitPos S) c s v := by
    rw [physicalScore_sum,← sum_image (slotX_inj S c ht)]
    apply sum_le_sum_of_subset (f := f)
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    have := mem_range.mp hw
    unfold slotX
    rw [mem_range,← finish_support hs]
    exact finish_input_lt _ _ (by split <;> omega)
  apply le_trans _ (Nat.add_le_add_left le _)
  clear le
  induction t with
  | zero =>
    rw [Nat.sub_zero,← finish_support hs,finish_count]
    omega
  | succ t ih =>
    specialize ih (by omega)
    have gap := slot_score hs c s v ht
    change _ → _ → f (slotX S c t) = 1 at gap
    rw [show 2*p-t = 2*p-1-t+1 by omega,countGE_succ] at ih
    rw [show 2*p-(t+1) = 2*p-1-t by omega,countGE_succ,sum_range_succ]
    split_ifs at ih ⊢ <;> omega

/-- **Necessity in Lemma 6** for any available label, in both rank
conventions. Passing to prescribed contacts increases both prefix
capacities by the forward sorting comparison. -/
theorem intervalBounds_of_support (hs : S ∈ supports p a b) (sub : P ⊆ S) :
    IntervalBounds P a (exitPos S) := by
  have dom (c : Bool) (s n : ℕ) :
      countGE (exits S c) (p+s) n ≤ countGE (exits P c) (p+s) n := by
    rw [← finish_support hs]
    exact run_le_sorted (fun t _ => keeps_of_subset sub c t) le_rfl s n
  intro c s v t ht
  exact (exit_interval_bound hs c s v ht).trans
    (Nat.add_le_add (Nat.add_le_add (dom c s _) (dom (!c) v _)) le_rfl)

/-- The three diagrams obtained by retaining one of the diameters
and switching the other two partners. -/
def IsResolution (E D : Perm ℕ) (i j k : ℕ) : Prop :=
  D = (swap i j).trans E ∨ D = (swap i k).trans E ∨ D = (swap j k).trans E

/-- **The crossing diagram meets every prescribed interval bound**
when two distinct resolutions occur above the prescribed sites.
The proof uses neither the other side nor its compatibility test. -/
theorem SixEnds.bounds (h : SixEnds p E i j k)
    (hi : onLine p a i) (hj : onLine p a j) (hk : onLine p a k)
    (hs : S ∈ supports p a b) (ht : T ∈ supports p a b)
    (subS : P ⊆ S) (subT : P ⊆ T) (diff : label S ≠ label T)
    (s : IsResolution E (exitPos S) i j k) (t : IsResolution E (exitPos T) i j k) :
    IntervalBounds P a E := by
  have ne : exitPos S ≠ exitPos T := fun e => diff ((exitPos_eq_iff_label_general hs ht).mp e)
  intro c x v z hz
  have u := intervalBounds_of_support hs subS c x v z hz
  have w := intervalBounds_of_support ht subT c x v z hz
  unfold physicalScore at u w ⊢
  have eq := h.min_scores hi hj hk c (2*(x+1)+c.toNat) (2*(v+1)+(!c).toNat)
  dsimp only at eq
  rcases s with s|s|s <;> rcases t with t|t|t <;> rw [s,t] at ne <;>
    first | exact (ne rfl).elim | (rw [s] at u; rw [t] at w; omega)

end SymFun.HookRibbon.Circular.Tours
