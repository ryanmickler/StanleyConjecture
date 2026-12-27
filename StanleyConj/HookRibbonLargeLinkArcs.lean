import StanleyConj.HookRibbonLargeLinkQuarter
import StanleyConj.HookRibbonLargeLinkTriple
import StanleyConj.HookRibbonToursInteriorFixed
import StanleyConj.HookRibbonToursPlanar

/-!
# The inactive arcs and the six named ends on one disk

In the two-disk argument of GPT Astra 6.3, *Integral mixed differences
for every hook by a shelling of the circular complex*,
`mixed_hook_tours.md` at `6a9e64d`, §6, and *A Boolean interval partition
of the residual circular complex*, `residual_tour.md` at `559f43b`, §5
(unpublished), every inactive chord is present in all three repairs.
Comparing with the three possible partners of each named input gives
the gap condition on the six ends.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink.Triple

open Finset Equiv Boundary

variable {p a b : ℕ} {s : Bool} {T : Finset (Site p)} (H : Triple T s a b)

/-- The extended input positions indexed by paths. -/
def inputs (p a : ℕ) := (range (2*p)).filter fun i => i < p → i = a

/-- Membership in the input list is the extended-line condition. -/
theorem mem_inputs {i : ℕ} : i ∈ inputs p a ↔ onLine p a i := by
  simp only [inputs, mem_filter,mem_range,onLine]

/-- Inactive arcs are indexed by inputs other than the three names. -/
def arcs := inputs p a \ univ.image H.idx

/-- An inactive input lies on the extended line and avoids the names. -/
theorem mem_arcs {i : ℕ} : i ∈ H.arcs ↔ onLine p a i ∧ ∀ k, i ≠ H.idx k := by
  simp [arcs,mem_inputs,ne_comm]

/-- Output position of an arc in the word before the switch. -/
def Y (T : Finset (Site p)) (s : Bool) (i : ℕ) := Ycoord p (out T s i)

/-- A repaired word leaves the output of each inactive input unchanged. -/
theorem unchanged {i : ℕ} (hi : ∀ k, i ≠ H.idx k) (k : Fin 3) :
    exitPos (lineSupport (insert (H.site k) T) s) i = out T s i := by
  rw [repair_exit (mem_insert_self _ _) (H.line k),erase_insert (H.outside _),
    changeAt,H.chain]
  change out T s (swap (H.idx k) (H.idx (Hexagon.next k)) i) = _
  rw [swap_apply_of_ne_of_ne (hi k) (hi (Hexagon.next k))]

/-- The effect of any repair on the three named paths. -/
theorem switched (k j : Fin 3) :
    exitPos (lineSupport (insert (H.site k) T) s) (H.idx j) =
      out T s (H.idx (Hexagon.switch k j)) := by
  rw [repair_exit (mem_insert_self _ _) (H.line k),erase_insert (H.outside _),changeAt,H.chain]
  change out T s (swap (H.idx k) (H.idx (Hexagon.next k)) (H.idx j)) = _
  unfold Hexagon.switch
  split
  · subst j; rw [swap_apply_left]
  split
  · subst j; rw [swap_apply_right]
  · congr 1
    apply swap_apply_of_ne_of_ne <;> exact H.inj.ne (by assumption)

/-- Each comparison gives a positive cyclic order on its two inputs
and their two original outputs. -/
theorem quarter (i : Fin 3) :
    Quarter (Xcoord p (H.idx i)) (Xcoord p (H.idx (Hexagon.next i)))
      (Y T s (H.idx i)) (Y T s (H.idx (Hexagon.next i))) := by
  let j := Hexagon.next i
  let F := insert (H.site i) T
  have hf : lineSupport F (side (H.site i)) ∈ supports p a b := by
    rw [H.line]; exact H.support i
  obtain ⟨ord,pre,post⟩ := forced_orders hf (mem_insert_self _ _) (erase_insert (H.outside i))
    (H.line i) (show entry T (H.site i) false = H.idx i from rfl)
    (show entry T (H.site i) true = H.idx j from H.chain i) (H.no_repair i)
  rw [H.line] at hf
  have li := H.on_line i
  have lj := H.on_line j
  let X := Xcoord p
  let Z := fun z => Ycoord p (exitPos (lineSupport F s) z)
  have half : SameHalf F s (H.idx i) (H.idx j) ↔
      (X (H.idx i) < Z (H.idx i) ↔ X (H.idx j) < Z (H.idx j)) := by
    unfold SameHalf
    rw [← join_order hf li,← join_order hf lj]
    omega
  have block : X (H.idx i) < Z (H.idx i) → X (H.idx j) < Z (H.idx j) :=
    fun e => (join_order hf lj).mp (((join_order hf li).mpr e).trans ord.le)
  have q : Quarter (X (H.idx i)) (X (H.idx j)) (Z (H.idx j)) (Z (H.idx i)) := by
    apply quarter_of_join (early := time (localSite (H.site i)) < p*p) xy_ne xy_ne block
    · exact fun h => (x_order li lj).mpr (pre (h.imp_right half.mpr))
    · intro h
      have e := post (h.imp le_of_not_gt half.mpr)
      rw [pos_support] at e
      exact (y_order hf lj li).mpr e
  have e : ∀ u, Hexagon.switch u u = Hexagon.next u ∧
      Hexagon.switch u (Hexagon.next u) = u := by decide +kernel
  unfold Z F at q
  rw [H.switched i j,H.switched i i,(e i).2,(e i).1] at q
  exact q


/-- On a repaired line, comparison with the two ends of another chord
gives the same difference. -/
theorem difference {i j : ℕ} (k : Fin 3) (hi : i ∈ H.arcs) (hj : onLine p a j) (ne : i ≠ j) :
    Boundary.cmp (Xcoord p i) (Xcoord p j) - Boundary.cmp (Y T s i) (Xcoord p j) =
      Boundary.cmp (Xcoord p i) (Ycoord p (exitPos (lineSupport (insert (H.site k) T) s) j)) -
      Boundary.cmp (Y T s i) (Ycoord p (exitPos (lineSupport (insert (H.site k) T) s) j)) := by
  obtain ⟨li,ni⟩ := H.mem_arcs.mp hi
  unfold Y
  rw [← H.unchanged ni k]
  exact same_diff (x_ne li hj ne) xy_ne xy_ne.symm (y_ne (H.support k) li hj ne)
    (extended_uncrossed (H.support k) li hj ne)

/-- The inactive chords are mutually noncrossing, expressed by comparison
differences. The identity also holds for the chord itself. -/
theorem planar {i j : ℕ} (hi : i ∈ H.arcs) (hj : j ∈ H.arcs) :
    Boundary.cmp (Xcoord p i) (Xcoord p j) - Boundary.cmp (Y T s i) (Xcoord p j) =
      Boundary.cmp (Xcoord p i) (Y T s j) - Boundary.cmp (Y T s i) (Y T s j) := by
  rcases eq_or_ne i j with rfl | ne
  · have := skew (Xcoord p i) (Y T s i)
    have := skew (Xcoord p i) (Xcoord p i)
    have := skew (Y T s i) (Y T s i)
    omega
  obtain ⟨lj,nj⟩ := H.mem_arcs.mp hj
  have h := H.difference 0 hi lj ne
  rw [H.unchanged nj] at h
  exact h

/-- Any named input can be joined to any named output without crossing
the given inactive arc. -/
theorem gap {i : ℕ} (hi : i ∈ H.arcs) (j l : Fin 3) :
    Boundary.cmp (Xcoord p i) (Xcoord p (H.idx j)) - Boundary.cmp (Y T s i) (Xcoord p (H.idx j)) =
      Boundary.cmp (Xcoord p i) (Y T s (H.idx l)) - Boundary.cmp (Y T s i) (Y T s (H.idx l)) := by
  have all : ∀ u v, ∃ k, Hexagon.switch k u = v := by decide +kernel
  obtain ⟨k,hk⟩ := all j l
  have h := H.difference k hi (H.on_line j) ((H.mem_arcs.mp hi).2 j)
  rw [H.switched,hk] at h
  exact h

end SymFun.HookRibbon.Circular.Tours.LargeLink.Triple
