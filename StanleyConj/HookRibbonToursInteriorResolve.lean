import StanleyConj.HookRibbonToursInteriorTriangle

/-!
# Resolving any two interleaving paths

In Lemma 3 of GPT Astra 6.3, *A Boolean interval partition of the
residual circular complex*, unpublished `residual_tour.md` at
`8709e14`, §3, the three resolutions are constructed by deleting
inversions. We give the order test for any two interleaving chords,
independently of the location of the other chords.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv Connected

variable {p a b i j k t : ℕ} {R : Finset (Site p)} {s : Bool}

/-- For interleaving chords there is a reversal in one of the two
grids such that switching the outputs preserves the order test.
A reversal in the first square also interchanges the blocks. -/
theorem resolving_grid {x y u v m n : ℕ}
    (xy : x ≠ y) (uv : u ≠ v) (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v)
    (mn : m ≠ n) (l : p ≤ m ↔ x < u) (r : p ≤ n ↔ y < v)
    (c : ¬ uncrossed x u y v) :
    ((x < y ↔ n < m) ∧ (p ≤ n ↔ x < v) ∧ (p ≤ m ↔ y < u)) ∨
    ((m < n ↔ u < v) ∧ (p ≤ m ↔ x < v) ∧ (p ≤ n ↔ y < u)) := by
  unfold uncrossed insideArc at c
  omega

/-- Any reversal between two times identifies a crossing of the two
inputs in that interval. Either initial order is allowed. -/
theorem find_crossing {l r : ℕ} (le : l ≤ r) (ne : i ≠ j)
    (e : pos R s l i < pos R s l j ↔ pos R s r j < pos R s r i) :
    ∃ t, l ≤ t ∧ t < r ∧ (swap i j).trans (pos R s (t+1)) = pos R s t := by
  rcases lt_or_gt_of_ne ((pos R s l).injective.ne ne) with h|h
  · obtain ⟨t,ht,b,a,c⟩ := reversal_between le h (e.mp h)
    exact ⟨t,ht,b,reversal_step a c⟩
  · have f := (pos R s r).injective.ne ne
    obtain ⟨t,ht,b,a,c⟩ := reversal_between le h
      (show pos R s r i < pos R s r j by omega)
    exact ⟨t,ht,b,by rw [swap_comm]; exact reversal_step a c⟩

/-- The order of the Y endpoints is opposite the joined exit order
also for the word of a ridge. -/
theorem OrderedEnds.reverse_order (h : OrderedEnds p a (pos R s))
    (hi : onLine p a i) (hj : onLine p a j) :
    Ycoord p (pos R s (length p) i) < Ycoord p (pos R s (length p) j) ↔
    pos R s (length p) j < pos R s (length p) i := by
  have := h.extra (runs_pos R s) hi
  have := h.extra (runs_pos R s) hj
  unfold Ycoord
  omega

/-- A stopped crossing has the correct endpoint and half tests
whenever the two new arcs have their prescribed orientations. -/
theorem stopped_order (h : OrderedEnds p a (pos R s))
    (hi : onLine p a i) (hj : onLine p a j) (ht : t < length p)
    (l : p ≤ (if t < p*p then pos R s (p*p) j else pos R s (p*p) i) ↔
      Xcoord p i < Ycoord p (pos R s (length p) j))
    (r : p ≤ (if t < p*p then pos R s (p*p) i else pos R s (p*p) j) ↔
      Xcoord p j < Ycoord p (pos R s (length p) i)) :
    OrderedEnds p a (stopped R s t i j) := by
  have rest (z : ℕ) (zi : z ≠ i) (zj : z ≠ j) (q : ℕ) :
      stopped R s t i j q z = pos R s q z := by
    rw [stopped]; split
    · rw [trans_apply,swap_apply_of_ne_of_ne zi zj]
    · rfl
  constructor
  · intro z hz za
    have zi : z ≠ i := by rintro rfl; exact za (hi.2 hz)
    have zj : z ≠ j := by rintro rfl; exact za (hj.2 hz)
    rw [rest z zi zj,rest z zi zj]
    exact h.fixed z hz za
  intro z hz
  rcases eq_or_ne z i with e|zi
  · subst z
    by_cases b : t < p*p <;> simpa [stopped,ht,b] using l
  rcases eq_or_ne z j with e|zj
  · subst z
    by_cases b : t < p*p <;> simpa [stopped,ht,b] using r
  rw [rest z zi zj,rest z zi zj]
  exact h.block z hz

/-- **Resolution of an interleaving pair.** There is a crossing that
can be omitted while passing the endpoint tests on all paths. -/
theorem resolve_interleaving (h : OrderedEnds p a (pos R s))
    (hi : onLine p a i) (hj : onLine p a j) (ne : i ≠ j)
    (c : Interleaves R s i j) :
    ∃ t, t < length p ∧ (swap i j).trans (pos R s (t+1)) = pos R s t ∧
      OrderedEnds p a (stopped R s t i j) := by
  have cut : p*p ≤ length p := by unfold length; omega
  have uv : Ycoord p (pos R s (length p) i) ≠ Ycoord p (pos R s (length p) j) := by
    rcases lt_or_gt_of_ne ((pos R s (length p)).injective.ne ne) with lt|lt
    · exact ((h.reverse_order hj hi).mpr lt).ne'
    · exact ((h.reverse_order hi hj).mpr lt).ne
  rcases resolving_grid (x_ne hi hj ne) uv xy_ne xy_ne xy_ne xy_ne
      ((pos R s (p*p)).injective.ne ne) (h.block _ hi) (h.block _ hj) c with
      ⟨ord,l,r⟩ | ⟨ord,l,r⟩
  · rw [x_order hi hj] at ord
    obtain ⟨t,_,ht,e⟩ := find_crossing (R := R) (s := s) (Nat.zero_le (p*p)) ne ord
    refine ⟨t,ht.trans_le cut,e,stopped_order h hi hj (ht.trans_le cut) ?_ ?_⟩ <;>
      rwa [ite_eq_left ht]
  · rw [h.reverse_order hi hj] at ord
    obtain ⟨t,lo,ht,e⟩ := find_crossing cut ne ord
    refine ⟨t,ht,e,stopped_order h hi hj ht ?_ ?_⟩ <;>
      rwa [ite_eq_right lo.not_gt]

end SymFun.HookRibbon.Circular.Tours
