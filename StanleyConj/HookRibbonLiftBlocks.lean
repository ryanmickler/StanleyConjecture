import StanleyConj.HookRibbonLiftRows

/-!
# The two blocks of a crossing diagram

We derive the block sizes needed in *Interval bounds and changes of matching in the
hook degeneration*, unpublished `bdd_circular_intervals.md` at `52e4bc7`, §5. The cut
follows GPT Astra 6.3, *A Boolean interval partition of the residual circular
complex*, unpublished `residual_tour.md` at `786eebf`, §4, Lemma 5. The colour of a
block is the colour of its right letters.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a b i j k : ℕ} {S : Finset (LSite p)} {E D : Perm ℕ}

/-- The colour of the incoming right letter of a joined pair,
including the specified block of each fixed blank. -/
def incoming (p a : ℕ) (E : Perm ℕ) (i : ℕ) : Bool :=
  if i < p ∧ i ≠ a then decide (i < a)
  else decide (Ycoord p (E i) < Xcoord p i)

/-- The inputs giving right letters of the specified colour. -/
def blockInputs (p a : ℕ) (E : Perm ℕ) (c : Bool) :=
  (range (2*p)).filter fun i => incoming p a E i = c

/-- At a nonfixed input the colour is read directly from the pair. -/
theorem incoming_line (hi : onLine p a i) (E : Perm ℕ) :
    incoming p a E i = decide (Ycoord p (E i) < Xcoord p i) :=
  ite_eq_right (fun h => h.2 (hi.2 h.1))

/-- Blocks read from a largest support agree with its actual forward
exit positions, including the case of paired extras. -/
theorem incoming_support (hs : S ∈ supports p a b) (hi : i < 2*p) :
    incoming p a (exitPos S) i = decide (exits S false i < p) := by
  by_cases fixed : i < p ∧ i ≠ a
  · unfold incoming
    simp only [ite_eq_left fixed,decide_eq_decide]
    rw [Connected.blank_top_iff _ _ fixed.1,(support_equality_general hs).1]
  have line : onLine p a i := ⟨hi,fun _ => by omega⟩
  rw [incoming_line line,decide_eq_decide]
  have := Tours.block_iff hs line
  have := xy_ne (p := p) (i := i) (j := exitPos S i)
  omega

/-- Interchanging the ends of two crossing chords preserves their
two starting colours as a multiset. -/
theorem switch_colours {x y u v : ℕ}
    (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v)
    (cross : ¬ uncrossed x u y v) :
    ((u < x ↔ v < x) ∧ (v < y ↔ u < y)) ∨
      ((u < x ↔ u < y) ∧ (v < y ↔ v < x)) := by
  unfold uncrossed insideArc at cross
  omega

/-- A switched resolution either uses the same two blocks or
exchanges them. The comparison permutation fixes the exterior. -/
theorem switch_blocks (hi : onLine p a i) (hj : onLine p a j)
    (cross : ¬ uncrossed (Xcoord p i) (Ycoord p (E i)) (Xcoord p j) (Ycoord p (E j))) :
    ∃ π : Perm ℕ, (∀ z, 2*p ≤ z → π z = z) ∧
      ∀ z, incoming p a E z = incoming p a ((swap i j).trans E) (π z) := by
  have rest (z : ℕ) (zi : z ≠ i) (zj : z ≠ j) :
      incoming p a E z = incoming p a ((swap i j).trans E) z := by
    simp only [incoming,trans_apply,swap_apply_of_ne_of_ne zi zj]
  rcases switch_colours xy_ne xy_ne xy_ne cross with h|h
  · refine ⟨Equiv.refl _,fun _ _ => rfl,fun z => ?_⟩
    rw [refl_apply]
    rcases eq_or_ne z i with rfl|zi
    · rw [incoming_line hi,incoming_line hi,trans_apply,swap_apply_left,decide_eq_decide]
      exact h.1
    rcases eq_or_ne z j with rfl|zj
    · rw [incoming_line hj,incoming_line hj,trans_apply,swap_apply_right,decide_eq_decide]
      exact h.2
    exact rest _ zi zj
  · refine ⟨swap i j,fun z hz =>
      swap_apply_of_ne_of_ne (hi.1.trans_le hz).ne' (hj.1.trans_le hz).ne',fun z => ?_⟩
    rcases eq_or_ne z i with rfl|zi
    · rw [swap_apply_left,incoming_line hi,incoming_line hj,trans_apply,swap_apply_right,
        decide_eq_decide]
      exact h.1
    rcases eq_or_ne z j with rfl|zj
    · rw [swap_apply_right,incoming_line hj,incoming_line hi,trans_apply,swap_apply_left,
        decide_eq_decide]
      exact h.2
    rw [swap_apply_of_ne_of_ne zi zj]; exact rest _ zi zj

/-- A permutation of the first `n` letters restricts to a bijection
of the finite range. -/
theorem perm_range {n : ℕ} {π : Perm ℕ} (fix : ∀ z, n ≤ z → π z = z) :
    Set.BijOn π (↑(range n) : Set ℕ) (↑(range n) : Set ℕ) := by
  refine ⟨fun z hz => mem_range.mpr (slot_lt fix (mem_range.mp hz)),π.injective.injOn,?_⟩
  intro z hz
  exact ⟨_,mem_range.mpr (input_lt fix (mem_range.mp hz)),apply_symm_apply _ _⟩

/-- The two halves of the frontier have size `p`. -/
theorem half_card (p : ℕ) (c : Bool) :
    ((range (2*p)).filter (fun z => decide (z < p) = c)).card = p := by
  cases c
  · have e : ((range (2*p)).filter (fun z => decide (z < p) = false)) = Ico p (2*p) := by
      ext z; simp; omega
    rw [e,Nat.card_Ico]; omega
  · have e : ((range (2*p)).filter (fun z => decide (z < p) = true)) = range p := by
      ext z; simp; omega
    rw [e,card_range]

/-- Any one witnessed resolution suffices to prove the block sizes
of the crossing diagram. -/
theorem block_card_of_switch (hs : S ∈ supports p a b) (hi : onLine p a i)
    (hj : onLine p a j)
    (cross : ¬ uncrossed (Xcoord p i) (Ycoord p (E i)) (Xcoord p j) (Ycoord p (E j)))
    (e : exitPos S = (swap i j).trans E) (c : Bool) :
    (blockInputs p a E c).card = p := by
  obtain ⟨π,fix,h⟩ := switch_blocks hi hj cross
  have ext (z : ℕ) (hz : 2*p ≤ z) : (π.trans (exits S false)) z = z := by
    rw [trans_apply,fix _ hz]
    exact sorted_fixed _ _ le_rfl hz
  let test := fun z => decide (z < p) = c
  have eq : blockInputs p a E c =
      (range (2*p)).filter fun z => test ((π.trans (exits S false)) z) := by
    apply filter_congr
    intro z hz
    rw [h,← e,incoming_support hs (slot_lt fix (mem_range.mp hz))]
    rfl
  rw [eq,card_filter_bij (perm_range ext) test]
  exact half_card p c

/-- **Block sizes on both colours**, including when the witness
is a perfect physical label. -/
theorem SixEnds.block_card (h : SixEnds p E i j k)
    (hi : onLine p a i) (hj : onLine p a j) (hk : onLine p a k)
    (hs : S ∈ supports p a b) (s : IsResolution E (exitPos S) i j k) (c : Bool) :
    (blockInputs p a E c).card = p := by
  obtain ⟨x,y,z⟩ := h.crossings
  rcases s with e|e|e
  · exact block_card_of_switch hs hi hj x e c
  · exact block_card_of_switch hs hi hk y e c
  · exact block_card_of_switch hs hj hk z e c

end SymFun.HookRibbon.Circular.Tours
