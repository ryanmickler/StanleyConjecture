import StanleyConj.HookRibbonToursRidgeEntries
import StanleyConj.HookRibbonConnectedLabels

/-!
# Sorting bounds for positive contacts with a fixed path

Theorem 3 in GPT Astra 6.3, *Integral mixed differences for every hook
by a shelling of the circular complex*, unpublished `mixed_hook_tours.md`,
§§3–4 at `6a9e64d`, uses prefix counts of marked blanks. Here the path
of the last marked blank itself bounds every possible marked position.
The reversed bound starts at the other end of the joined word. The
proof includes the residual convention of `residual_tour.md`, §3,
Lemma 4, unpublished at `8709e14`.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a b i j t : ℕ} {F G H : Finset (Site p)} {s : Bool} {x : Site p}

/-- A blank never moves left in a forward grid of a largest support. -/
theorem blank_monotone {S : Finset (LSite p)} (h : S ∈ supports p a b)
    (c : Bool) (hi : i < p) (ht : t < p*p) :
    forward S c t i ≤ forward S c (t+1) i := by
  rw [forward_prefix_general h c ht.le,forward_prefix_general h c ht,sorted]
  unfold compareAt
  split_ifs with hc hs
  · exact le_rfl
  · have ne : sorted S c t i ≠ lower p t+1 := by
      intro e
      have le := hs.1
      rw [← e,symm_apply_apply] at le
      omega
    simp only [trans_apply,swap_apply_def]
    split_ifs <;> omega
  · exact le_rfl

/-- The exit position of a fixed path in the full word of its line. -/
theorem fixed_end (hf : lineSupport F s ∈ supports p a b) (hi : i < p) (ne : i ≠ a) :
    pos F s (length p) i = p+i := by
  rw [pos_support]
  exact fixed_blank_exits_general hf hi ne

/-- The first group of fixed paths uses the top half. The last group
uses the right half. -/
theorem blank_join (hf : lineSupport F s ∈ supports p a b) (hi : i < p) :
    pos F s (p*p) i < p ↔ i < a := by
  rw [pos_support,forward_first _ le_rfl,(support_equality_general hf).2.2.1,
    Connected.blank_top_iff _ _ hi,(support_equality_general hf).1]

/-- A fixed path moves only right throughout the joined word. Reversing
both time and list order preserves this condition in the second grid. -/
theorem fixed_monotone (hf : lineSupport F s ∈ supports p a b)
    (hi : i < p) (ne : i ≠ a) (ht : t < length p) :
    pos F s t i ≤ pos F s (t+1) i := by
  rw [pos_support,pos_support F s (t+1)]
  by_cases h : t < p*p
  · rw [forward_first _ h.le,forward_first _ h]
    exact blank_monotone hf false hi h
  let u := length p - (t+1)
  have hu : u < p*p := by unfold u length; unfold length at ht; omega
  have e : exitPos (lineSupport F s) i + (p-1-i) + 1 = 2*p := by
    rw [fixed_blank_exits_general hf hi ne]
    omega
  have l := forward_second _ _ _ e hu.le
  have r := forward_second _ _ _ e (t := u+1) hu
  rw [show length p - u = t+1 by unfold u; omega] at l
  rw [show length p - (u+1) = t by unfold u; omega] at r
  have := blank_monotone hf true (show p-1-i < p by omega) hu
  omega

/-- Contacts of a line that compare an early fixed path on the left
or a late fixed path on the right must be kept. Each such comparison
has strictly positive charge difference in the tour order. -/
def KeepsPositive (F H : Finset (Site p)) (s : Bool) (a : ℕ) : Prop :=
  ∀ x ∈ F, side x = s →
    ((entry F x false < a ∧ entry F x false < p) ∨
      (a < entry F x true ∧ entry F x true < p)) → x ∈ H

/-- A comparison is either stationary or exchanges the two adjacent positions. -/
theorem move_cases (F : Finset (Site p)) (s : Bool) (t : ℕ) :
    move F s t = Equiv.refl _ ∨ move F s t = swap (lower p t) (lower p t+1) := by
  unfold move
  split
  · split <;> simp
  · exact .inr rfl

/-- Each path moves at most one position in a single comparison. -/
theorem pos_step_bounds (F : Finset (Site p)) (s : Bool) (t i : ℕ) :
    pos F s t i ≤ pos F s (t+1) i + 1 ∧ pos F s (t+1) i ≤ pos F s t i + 1 := by
  rw [pos,trans_apply]
  rcases move_cases F s t with h | h
  · simp [h]
  · rw [h,swap_apply_def]; split_ifs <;> omega

/-- If a path moves right, it must be in the earlier position. -/
theorem step_right (h : pos H s t j < pos H s (t+1) j) :
    pos H s t j = lower p t := by
  rw [pos,trans_apply] at h
  rcases move_cases H s t with e | e
  · simp [e] at h
  · rw [e,swap_apply_def] at h; split_ifs at h <;> omega

/-- Staying at an active position requires a contact there. -/
theorem step_stays (e : pos F s t i = pos F s (t+1) i)
    (k : pos F s t i = lower p t ∨ pos F s t i = lower p t+1) :
    ∃ x ∈ F, siteAt p s t = some x := by
  rw [pos,trans_apply] at e
  simp only [move] at e
  cases h : siteAt p s t with
  | none =>
    rw [h] at e
    rcases k with k|k <;> simp [k] at e
  | some x =>
    refine ⟨x,?_,rfl⟩
    by_contra hn
    rcases k with k|k <;> simp [h,hn,k] at e

/-- A contact at time `t` identifies the earlier and later inputs by
inverting the position permutation. -/
theorem entry_of_lookup (hx : siteAt p s t = some x) (c : Bool)
    (e : pos F s t i = lower p t + c.toNat) : entry F x c = i := by
  obtain ⟨rfl,rfl⟩ := of_siteAt hx
  exact (pos F _ _).injective ((pos_entry F x c).trans e.symm)

/-- The path of an early fixed blank in the witness bounds the positions
of all the blanks up to it in any word retaining the positive comparisons. -/
theorem KeepsPositive.upper (keep : KeepsPositive F H s a)
    (hf : lineSupport F s ∈ supports p a b) (hi : i < p) (ha : i < a)
    (hj : j ≤ i) (ht : t ≤ length p) : pos H s t j ≤ pos F s t i := by
  induction t with
  | zero => exact hj
  | succ t ih =>
    have before := ih (by omega)
    have mono := fixed_monotone hf hi ha.ne ht
    have lim := pos_step_bounds H s t j
    by_contra! bad
    have low := step_right (show pos H s t j < pos H s (t+1) j by omega)
    have fl : pos F s t i = lower p t := by omega
    obtain ⟨x,hx,e⟩ := step_stays (show pos F s t i = pos F s (t+1) i by omega) (.inl fl)
    have ent := entry_of_lookup e false (by simpa using fl : pos F s t i = _)
    have hx' := keep x hx (of_siteAt e).1 (.inl (by rw [ent]; exact ⟨ha,hi⟩))
    simp [pos,move,e,hx',hx] at bad
    omega

/-- For a late fixed blank the lower bound holds backwards from the
terminal position, including at the join. -/
theorem KeepsPositive.lowerBound (keep : KeepsPositive F H s a)
    (hf : lineSupport F s ∈ supports p a b) (hi : i < p) (ha : a < i)
    (hj : p+i ≤ pos H s (length p) j) (ht : t ≤ length p) :
    pos F s t i ≤ pos H s t j := by
  induction ht using Nat.decreasingInduction with
  | self => rwa [fixed_end hf hi ha.ne']
  | of_succ t ht ih =>
    have mono := fixed_monotone hf hi ha.ne' ht
    have lim := pos_step_bounds H s t j
    by_contra! bad
    have low := step_right (show pos H s t j < pos H s (t+1) j by omega)
    have fl : pos F s t i = lower p t+1 := by omega
    obtain ⟨x,hx,e⟩ := step_stays (show pos F s t i = pos F s (t+1) i by omega) (.inr fl)
    have ent := entry_of_lookup e true (by simpa using fl : pos F s t i = _)
    have hx' := keep x hx (of_siteAt e).1 (.inr (by rw [ent]; exact ⟨ha,hi⟩))
    simp [pos,move,e,hx',hx] at ih
    omega

end SymFun.HookRibbon.Circular.Tours
