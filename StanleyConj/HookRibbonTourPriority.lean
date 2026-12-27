import StanleyConj.HookRibbonTourSegment

/-!
# Incoming path orders on both squares of a joined line

We identify the priority test for the grid count in §6 of
`mixed_hook_tours.md` at `6a9e64d`. In the second square the time
and the position index must both be reflected. The resulting order
is exactly the order of the two inputs used by the tour, with the
same comparison direction on both squares.
-/

namespace SymFun.HookRibbon.Circular.Connected

open Tours Words Words.TourHecke Equiv Finset

variable {n t : ℕ} {P T : Finset (LSite (n+1))} {π : Fin (n+1+n+1) ↪ ℕ}

/-- The prefix of the first square is read in forward order. -/
theorem reads_first (hp : P ⊆ T) (ht : t ≤ (n+1)*(n+1)) :
    ReadsSegment P T π 0 t (trace P (contactAt T) false t) := by
  induction t with
  | zero => exact reads_empty
  | succ t ih =>
    have h : ReadsSegment P T π t (t+1) (cellTrace P T false t (swapIndex n t)) :=
      reads_cell (c := false) (t := t) hp ht (swapIndex_val (t := t) ht)
    have f := (ih (by omega)).append h (by omega) (by omega)
    rw [trace_succ]
    cases e : contactAt P false t <;> simpa [e,cellTrace] using f

/-- The prefix of the second forward square gives a suffix of the
joined line. Its last added letter goes first and the index of its
lower position is reflected in the list of adjacent comparisons. -/
theorem reads_second (hp : P ⊆ T) (ht : t ≤ (n+1)*(n+1)) :
    ReadsSegment P T π (length (n+1) - t) (length (n+1))
      (backward (trace P (contactAt T) true t)) := by
  induction t with
  | zero => exact reads_empty
  | succ t ih =>
    have h₀ : (swapIndex n t).rev.val = lower (n+1) (joinedTime (n+1) true t) := by
      have := lower_reflect (p := n+1) (t := t) ht
      rw [Fin.val_rev,swapIndex_val ht]
      omega
    have h := reads_cell (π := π) hp ht h₀
    have l : t < length (n+1) := by unfold length; omega
    have e : joinedTime (n+1) true t = length (n+1) - (t+1) := by
      simp [joinedTime]; omega
    rw [e,show length (n+1) - (t+1) + 1 = length (n+1) - t by omega] at h
    have f := h.append (ih (by omega)) (by omega) (by omega)
    rw [trace_succ]
    cases b : contactAt P true t <;> simpa [b,cellTrace,backward] using f

/-- **The priority test on the entire line.** A positive trace is
equivalent to increasing order of the incoming names at every site
of T outside P. No condition is imposed at a prescribed site. -/
theorem positiveTrace_iff (hp : P ⊆ T) :
    PositiveTrace P T π ↔
      ∀ z ∈ T, z ∉ P → π (incoming T z false) < π (incoming T z true) := by
  have h₁ := reads_first (π := π) hp (t := (n+1)*(n+1)) le_rfl
  have h₂ := reads_second (π := π) hp (t := (n+1)*(n+1)) le_rfl
  rw [show length (n+1) - (n+1)*(n+1) = (n+1)*(n+1) by unfold length; omega] at h₂
  have h := h₁.append h₂ (Nat.zero_le _) (by unfold length; omega)
  have f := (h 1 (fun _ => rfl)).2
  rw [ordered_append,one_mul] at f
  unfold PositiveTrace
  rw [lineWords_eq P (contactAt T)]
  change Ordered π 1 (joinedTrace P T).1 ∧
    Ordered π (out (joinedTrace P T).1) (joinedTrace P T).2 ↔ _
  exact f.trans ⟨fun a z hz he => a z hz he (Nat.zero_le _) (time_lt z),
    fun a z hz he _ _ => a z hz he⟩

end SymFun.HookRibbon.Circular.Connected
