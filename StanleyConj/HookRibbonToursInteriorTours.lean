import StanleyConj.HookRibbonToursInteriorPriority

/-!
# The ordinary positive contacts include all positive fixed-path comparisons

We verify the path order of GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the circular
complex*, unpublished `mixed_hook_tours.md`, §3 at `6a9e64d`. The
argument up to the reconnection rule is independent of the rank sum.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a b i : ℕ} {F : Finset (Site p)} {s : Bool}

/-- Read a path's priority from its output. The only exceptional
priorities are those of fixed blanks, whose partners are prescribed. -/
theorem priority_end
    (hf : lineSupport F s ∈ supports p (if s then b else a) (if s then a else b))
    (f : ℕ) :
    priority p a b (s,(pos F s (length p)).symm f) =
      if f < p then a+b else priority p a b (s,f-p) := by
  let i := (pos F s (length p)).symm f
  let u := if s then b else a
  have fixed (k : ℕ) (lt : k < p) (ne : k ≠ u) : i = k ↔ f = p+k := by
    unfold i
    rw [Equiv.symm_apply_eq,fixed_end hf lt ne]
  change priority p a b (s,i) = _
  by_cases hi : i < p ∧ i ≠ u
  · have e : f = p+i := (fixed i hi.1 hi.2).mp rfl
    rw [e,ite_eq_right (by omega : ¬p+i < p),Nat.add_sub_cancel_left]
  have left : priority p a b (s,i) = a+b := ite_eq_right hi
  rw [left]
  split
  · rfl
  next h =>
    symm
    apply ite_eq_right
    intro k
    have eq := (fixed (f-p) k.1 k.2).mpr (by omega)
    exact hi (eq.symm ▸ k)

/-- The priority is unchanged during any joined grid step, regardless
of whether the two paths cross. -/
theorem priority_move (a b : ℕ) (F : Finset (Site p)) (s : Bool) (t l : ℕ)
    (ht : t < length p) :
    statePriority a b F (s,t,l) = statePriority a b F (s,t+1,move F s t l) := by
  simp [statePriority, Nat.min_eq_left ht.le,Nat.min_eq_left (show t+1 ≤ length p from ht),pos]

/-- An ordinary blank successor preserves the order of priorities
except at the return to the initial blank. -/
theorem priority_next (a b : ℕ) (s : Bool) (i : ℕ)
    (ne : nextBlank a b s i ≠ firstBlank a) :
    priority (a+b+1) a b (s,i) ≤ priority (a+b+1) a b (nextBlank a b s i) := by
  cases s <;> simp only [nextBlank,Bool.false_eq_true,ite_false,ite_true] at ne ⊢
  all_goals
    split_ifs at ne ⊢ <;> try exact (ne rfl).elim
    all_goals
      simp only [priority,Bool.false_eq_true,ite_false,ite_true]
      split_ifs <;> omega

/-- The ordinary connection is increasing in priority before the
tour returns to its initial blank. The two extras have equal priority. -/
theorem priority_connect (a b : ℕ) (s : Bool) (f : ℕ)
    (ne : connect a b s f ≠ firstBlank a) :
    (if f < a+b+1 then a+b else priority (a+b+1) a b (s,f-(a+b+1))) ≤
      priority (a+b+1) a b (connect a b s f) := by
  simp only [connect] at ne ⊢
  by_cases lt : f < a+b+1
  · simp [lt,priority]; split_ifs <;> omega
  rw [ite_eq_right lt] at ne
  rw [ite_eq_right lt,ite_eq_right lt]
  by_cases e : f-(a+b+1) = (if s then b else a)
  · rw [ite_eq_left e] at ne ⊢
    apply le_trans _ (priority_next _ _ _ _ ne)
    rw [e]
    cases s <;> simp [priority]
  · rw [ite_eq_right e] at ne ⊢
    exact priority_next _ _ _ _ ne

/-- Along the ordinary tour, priority can decrease only at the start. -/
theorem ordinary_priority {F : Finset (Site (a+b+1))}
    (hf : F ∈ circularFacets a b) (z : State)
    (ne : (grid a b).step F z ≠ (grid a b).start) :
    statePriority a b F z ≤ statePriority a b F ((grid a b).step F z) := by
  obtain ⟨s,t,l⟩ := z
  by_cases ht : t < length (a+b+1)
  · rw [step_grid _ _ ht]
    exact (priority_move a b F s t l ht).le
  have step : (grid a b).step F (s,t,l) = startAt (connect a b s l) := by
    simp [Machine.step,grid,input,siteAt,ht]
  rw [step] at ne ⊢
  simp only [statePriority,Nat.min_eq_right (le_of_not_gt ht),priority_end (facet_line hf s),
    startAt,Nat.zero_min,pos,refl_symm,refl_apply,Prod.mk.eta]
  exact priority_connect _ _ s l (fun e => ne (congrArg startAt e))

/-- The positive comparisons with fixed paths on either line belong
to any set containing the positive contacts of the ordinary tour. -/
theorem ordinary_keeps {F H : Finset (Site (a+b+1))} (hf : F ∈ circularFacets a b)
    (keep : ∀ x ∈ F, ¬ (grid a b).Negative F x → x ∈ H) (s : Bool) :
    KeepsPositive F H s (if s then b else a) :=
  keeps_of_priority (Nat.le_succ _) (facet_line hf s) (complete_of_facet hf)
    rfl (ordinary_priority hf) keep

end SymFun.HookRibbon.Circular.Tours
