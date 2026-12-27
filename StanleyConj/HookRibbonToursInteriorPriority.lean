import StanleyConj.HookRibbonToursInteriorBounds

/-!
# Tour order of fixed paths

For §3 of GPT Astra 6.3, *Integral mixed differences for every hook
by a shelling of the circular complex*, unpublished `mixed_hook_tours.md`
at `6a9e64d`, we assign a number to each path. Early fixed paths
come first, all nonfixed paths have a common intermediate number, and
late fixed paths come last. These numbers are monotone until the
tour returns to its starting point.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a b i j t : ℕ} {F : Finset (Site p)} {s : Bool} {x : Site p}

/-- Fixed paths keep their relative order, since their order agrees
at both ends and at the join and neither grid repeats a crossing. -/
theorem fixed_order (hf : lineSupport F s ∈ supports p a b)
    (ij : i < j) (pj : j < p) (ia : i ≠ a) (ja : j ≠ a)
    (ht : t ≤ length p) : pos F s t i < pos F s t j := by
  have atJoin : pos F s (p*p) i < pos F s (p*p) j := by
    rw [pos_support,forward_first _ le_rfl,forward_prefix_general hf _ le_rfl]
    exact sorted_blanks _ _ _ ij pj
  rcases lt_or_gt_of_ne ((pos F s t).injective.ne ij.ne) with l|l
  · exact l
  by_cases cut : t ≤ p*p
  · exact (atJoin.asymm (line_first_general hf (Nat.zero_le t) cut le_rfl
      (show pos F s 0 i < pos F s 0 j from ij) l)).elim
  have rev := line_second_general hf (by omega) (by omega) le_rfl (le_of_not_ge cut) ht
    le_rfl atJoin l
  rw [fixed_end hf pj ja,fixed_end hf (ij.trans pj) ia] at rev
  omega

/-- Priority of a starting slot. The same formula works for both rank
sums. The physical and extra inputs are tied. -/
def priority (p a b : ℕ) (w : Bool × ℕ) : ℕ :=
  if w.2 < p ∧ w.2 ≠ (if w.1 then b else a) then
    if w.1 then if w.2 < b then a+w.2 else p+w.2
    else if w.2 < a then w.2 else b+1+w.2
  else a+b

/-- Under either rank convention every comparison counted by
`KeepsPositive` is in strictly increasing priority order. -/
theorem priority_lt (hp : a+b ≤ p)
    (hf : lineSupport F (side x) ∈ supports p (if side x then b else a)
      (if side x then a else b))
    (h : (entry F x false < (if side x then b else a) ∧ entry F x false < p) ∨
      ((if side x then b else a) < entry F x true ∧ entry F x true < p)) :
    priority p a b (side x,entry F x false) < priority p a b (side x,entry F x true) := by
  have order (lt : entry F x true < entry F x false) (pi : entry F x false < p)
      (ne : entry F x true ≠ (if side x then b else a))
      (ne' : entry F x false ≠ (if side x then b else a)) : False := by
    have := fixed_order hf lt pi ne ne' (time_lt (localSite x)).le
    simp [pos_entry] at this
  unfold priority
  cases hs : side x <;> simp only [hs,Bool.false_eq_true,ite_false,ite_true] at order h ⊢
  all_goals
    have n := entries_ne F x
    by_contra! bad
    split_ifs at bad <;> first | omega | exact order (by omega) (by omega) (by omega) (by omega)

/-- The priority of the incoming path at a state, read by inverting
its position permutation. Time is truncated at the end of the word. -/
def statePriority (a b : ℕ) (F : Finset (Site p)) (z : State) :=
  priority p a b (z.1,(pos F z.1 (min z.2.1 (length p))).symm z.2.2)

/-- A monotone state function before return to the initial state
orders the two visits to any site in a complete traversal. -/
theorem Machine.Visits.monotone {M : Machine (Site p) State} {N : ℕ} {c : Bool}
    (v : M.Visits F x c N i j) (f : State → ℕ)
    (mono : ∀ z, M.step F z ≠ M.start → f z ≤ f (M.step F z)) :
    f (M.run F i) ≤ f (M.run F j) := by
  suffices ∀ t, i ≤ t → t ≤ j → f (M.run F i) ≤ f (M.run F t) from this _ v.lt.le le_rfl
  intro t hit
  induction t, hit using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ t _ ih =>
    intro ht
    rw [Machine.run_succ]
    apply le_trans (ih (by omega))
    apply mono
    intro e
    have eq : M.run F j = M.run F (j-(t+1)) := by
      conv => lhs; rw [← Nat.sub_add_cancel ht,Machine.run,Function.iterate_add_apply]
      rw [← Machine.run,Machine.run_succ,e]
      rfl
    have vis := v.second
    unfold Machine.visit at vis
    rw [eq] at vis
    have := v.time_eq (lt_of_le_of_lt (Nat.sub_le _ _) v.bound) v.bound vis v.second
    omega

/-- A traversal with increasing priority at reconnections has
`KeepsPositive` for any set including all its nonnegative contacts. -/
theorem keeps_of_priority {M : Machine (Site p) State} {H : Finset (Site p)}
    (hp : a+b ≤ p)
    (hf : lineSupport F s ∈ supports p (if s then b else a) (if s then a else b))
    (hc : M.Complete F) (inp : M.input = input p)
    (mono : ∀ z, M.step F z ≠ M.start → statePriority a b F z ≤ statePriority a b F (M.step F z))
    (keep : ∀ x ∈ F, ¬ M.Negative F x → x ∈ H) :
    KeepsPositive F H s (if s then b else a) := by
  intro x hx hs h
  apply keep x hx
  intro neg
  subst s
  have ord := priority_lt hp hf h
  obtain ⟨c,N,k,l,v⟩ := hc.visits x
  have e := v.negative_iff.mp neg
  subst c
  have first := v.first
  have second := v.second
  rw [Machine.visit,inp,input_iff] at first second
  have bound := v.monotone (statePriority a b F) mono
  rw [first,second] at bound
  simp only [statePriority,port,Nat.min_eq_left (time_lt _).le,Bool.not_true] at bound
  exact ord.not_ge bound

end SymFun.HookRibbon.Circular.Tours
