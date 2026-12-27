import StanleyConj.HookRibbonToursInterlace

/-!
# Crossing orders in a repaired word

For the changed-label case of Theorem 2 of GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the
circular complex*, unpublished `mixed_hook_tours.md`, §3 at `6a9e64d`,
we read a crossing in one repair via the input coordinates of its
grid. Reducedness gives both the order at the grid entrance and a
constraint on the two blocks at the join.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a b i j t : ℕ} {F R : Finset (Site p)} {s : Bool} {x : Site p}

/-- The block containing a path at the join is specified by the
order of its two extended endpoints. -/
theorem join_order (hf : lineSupport F s ∈ supports p a b)
    (hi : onLine p a i) :
    p ≤ pos F s (p*p) i ↔ Xcoord p i < Ycoord p (exitPos (lineSupport F s) i) := by
  rw [pos_support,forward_first _ le_rfl,(support_equality_general hf).2.2.1]
  exact block_iff hf hi

/-- The path first in a crossing is first at the input of its grid.
If the paths belong to different blocks at the join, the crossing
also fixes which path belongs to which block. -/
theorem crossing_first (hf : lineSupport F s ∈ supports p a b)
    (hi : onLine p a i) (hj : onLine p a j) (ht : t < length p)
    (pre : pos F s t i < pos F s t j) (post : pos F s (t+1) j < pos F s (t+1) i) :
    crossingOrder (t < p*p) True (Xcoord p i) (Xcoord p j)
      (Ycoord p (exitPos (lineSupport F s) i)) (Ycoord p (exitPos (lineSupport F s) j)) := by
  have ne : i ≠ j := fun e => pre.ne (congrArg _ e)
  constructor
  · intro first
    have ij : i < j := by
      rcases lt_or_gt_of_ne ne with l | g
      · exact l
      have h : pos F s 0 j < pos F s 0 i := g
      exact (post.asymm (line_first_general hf (Nat.zero_le t) (Nat.le_succ _) first h pre)).elim
    have atJoin := line_first_general hf (Nat.le_succ _) first le_rfl pre post
    refine ⟨iff_true_intro ((x_order hi hj).mpr ij),fun _ h => ?_,fun h => (h trivial).elim⟩
    exact (join_order hf hi).mp (le_trans ((join_order hf hj).mpr h) atJoin.le)
  · intro second
    have start := le_of_not_gt second
    have atJoin : pos F s (p*p) i < pos F s (p*p) j := by
      rcases lt_or_gt_of_ne ((pos F s (p*p)).injective.ne ne) with l | g
      · exact l
      exact (post.asymm (line_second_general hf hj.1 hi.1 le_rfl start (Nat.le_succ _) ht g pre)).elim
    have finish := line_second_general hf hi.1 hj.1 start (Nat.le_succ _) ht le_rfl pre post
    rw [pos_support] at finish
    refine ⟨iff_true_intro ((y_order hf hi hj).mpr finish),fun _ h => ?_,fun h => (h trivial).elim⟩
    exact (join_order hf hj).mp (le_trans ((join_order hf hi).mpr h) atJoin.le)

/-- The entry positions before and after a crossing determine the
endpoint constraints in either order of the two inputs. -/
theorem crossing_order (hf : lineSupport F s ∈ supports p a b)
    (hi : onLine p a i) (hj : onLine p a j) (ht : t < length p) (c : Bool)
    (l : pos F s t i = lower p t + c.toNat)
    (r : pos F s t j = lower p t + (!c).toNat)
    (l' : pos F s (t+1) i = lower p t + (!c).toNat)
    (r' : pos F s (t+1) j = lower p t + c.toNat) :
    crossingOrder (t < p*p) (c = false) (Xcoord p i) (Xcoord p j)
      (Ycoord p (exitPos (lineSupport F s) i)) (Ycoord p (exitPos (lineSupport F s) j)) := by
  cases c
  · rw [eq_self]
    exact crossing_first hf hi hj ht (by simp [l,r]) (by simp [l',r'])
  · have rev := crossing_first hf hj hi ht (by simp [l,r]) (by simp [l',r'])
    constructor
    · intro h
      obtain ⟨ord,block,_⟩ := rev.1 h
      exact ⟨iff_of_false (ord.mpr trivial).not_gt (by decide),fun e => (by cases e),
        fun _ => block trivial⟩
    · intro h
      obtain ⟨ord,block,_⟩ := rev.2 h
      exact ⟨iff_of_false (ord.mpr trivial).not_gt (by decide),fun e => (by cases e),
        fun _ => block trivial⟩

/-- Transfer a crossing on the ridge to a repair that agrees with
both paths at the two consecutive times, after relabelling them. -/
theorem crossing_of_pos (hf : lineSupport F s ∈ supports p a b)
    (hi : onLine p a i) (hj : onLine p a j) (hx : x ∉ R) (hs : side x = s) (c : Bool)
    (paths : ∀ q, time (localSite x) ≤ q → q ≤ time (localSite x)+1 →
      pos F s q i = pos R s q (entry R x c) ∧ pos F s q j = pos R s q (entry R x (!c))) :
    crossingOrder (time (localSite x) < p*p) (c = false) (Xcoord p i) (Xcoord p j)
      (Ycoord p (exitPos (lineSupport F s) i)) (Ycoord p (exitPos (lineSupport F s) j)) := by
  subst s
  obtain ⟨l,r⟩ := paths _ le_rfl (Nat.le_succ _)
  obtain ⟨l',r'⟩ := paths _ (Nat.le_succ _) le_rfl
  apply crossing_order hf hi hj (time_lt (localSite x)) c
  · rw [l,pos_entry]
  · rw [r,pos_entry]
  · rw [l',pos_after_cross hx]
  · rw [r',pos_after_cross hx,Bool.not_not]

/-- A repair transposes the two entries in either order. -/
theorem changeAt_pair {c : Bool} (l : entry R x c = i) (r : entry R x (!c) = j) :
    changeAt R x = swap i j := by
  subst i j
  cases c
  · rfl
  · exact swap_comm _ _

/-- Successive inputs to one switch are distinct. -/
theorem entries_ne_not (R : Finset (Site p)) (x : Site p) (c : Bool) :
    entry R x c ≠ entry R x (!c) := by
  cases c
  · exact entries_ne R x
  · exact (entries_ne R x).symm

/-- The block of an input on the ridge can be read off from either
repair. A first-grid switch changes the X position used to read this
block, while a second-grid switch changes its Y position. -/
theorem repair_block (hf : lineSupport F s ∈ supports p a b)
    (hx : x ∈ F) (hr : F.erase x = R) (hs : side x = s)
    (hi : onLine p a i) (hj : onLine p a j) (e : changeAt R x i = j) :
    p ≤ pos R s (p*p) i ↔
      (if time (localSite x) < p*p then Xcoord p j < Ycoord p (pos R s (length p) i)
        else Xcoord p i < Ycoord p (pos R s (length p) j)) := by
  by_cases ht : time (localSite x) < p*p
  · have back : changeAt R x j = i := by rw [← e]; simp [changeAt]
    have test := block_iff hf hj
    rw [repair_join hf hx hs,repair_exit hx hs,hr,ite_eq_left ht,back] at test
    rwa [ite_eq_left ht]
  · have test := block_iff hf hi
    rw [repair_join hf hx hs,repair_exit hx hs,hr,ite_eq_right ht,e] at test
    rwa [ite_eq_right ht]

end SymFun.HookRibbon.Circular.Tours
