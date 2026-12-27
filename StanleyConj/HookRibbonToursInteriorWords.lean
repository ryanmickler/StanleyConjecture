import StanleyConj.HookRibbonToursInteriorBounds

/-!
# Recovering a support after cancelling a crossing

For the exchange in Theorem 3, §4 of GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the
circular complex*, unpublished `mixed_hook_tours.md` at `6a9e64d`,
a crossing can be chosen in the full square. We relate a joined
word with arbitrary decisions to the two forward runs of
`HookRibbonConnectedLabels`. Once the exits and halves agree, the
triangular restriction follows from the mixed chain bound there.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv Connected

variable {p t i j : ℕ} {C : Decisions} {P : ℕ → Perm ℕ}

/-- A position permutation at every time of a joined pair of square
words, with contact decisions indexed by the forward cell times. -/
structure RunsJoined (p : ℕ) (C : Decisions) (P : ℕ → Perm ℕ) : Prop where
  /-- Initial positions are the input labels. -/
  start : P 0 = Equiv.refl _
  /-- A crossing exchanges the adjacent positions in joined order. -/
  step : ∀ c t, t < p*p → let r := joinedTime p c t
    P (r+1) = if C c t then P r else (P r).trans (swap (lower p r) (lower p r+1))

/-- The first square ends at the cut of the joined word. -/
theorem RunsJoined.first (h : RunsJoined p C P) (ht : t ≤ p*p) :
    P t = run p C false t := by
  induction t with
  | zero => exact h.start
  | succ t ih =>
    rw [run,← ih (by omega)]
    exact h.step false t ht

/-- The opposite terminal input runs forward in the second square
when the joined traversal is followed backwards. -/
theorem RunsJoined.second (h : RunsJoined p C P) (e : P (length p) i + j + 1 = 2*p)
    (ht : t ≤ p*p) :
    P (length p-t) i + run p C true t j + 1 = 2*p := by
  induction t with
  | zero => exact e
  | succ t ih =>
    have old := ih (by omega)
    have a : length p - t = joinedTime p true t + 1 := by simp [joinedTime,length]; omega
    have b : length p - (t+1) = joinedTime p true t := by simp [joinedTime]; omega
    rw [a,h.step true t ht] at old
    rw [b,run]
    cases hc : C true t
    · simp only [hc,Bool.false_eq_true,ite_false,trans_apply] at old ⊢
      simpa using swap_reflect (lower_reflect ht) old
    · simpa [hc] using old

/-- The two forward exits are complementary on each paired input. -/
theorem RunsJoined.meet (h : RunsJoined p C P) (e : P (length p) i + j + 1 = 2*p) :
    finish p C false i + finish p C true j + 1 = 2*p := by
  have eq := h.second e le_rfl
  rw [show length p-p*p = p*p by unfold length; omega,h.first le_rfl] at eq
  exact eq

/-- Complementary forward exits identify the second input uniquely. -/
theorem RunsJoined.partner (h : RunsJoined p C P) (hi : P (length p) i < 2*p)
    (e : finish p C false i + finish p C true j + 1 = 2*p) :
    P (length p) i + j + 1 = 2*p := by
  let k := 2*p-1-P (length p) i
  have f := h.meet (show P (length p) i + k + 1 = 2*p by unfold k; omega)
  have eq : j = k := (finish p C true).injective (by omega)
  unfold k at eq
  omega

variable {a b : ℕ} {F : Finset (Site p)} {s : Bool}

/-- Reading the actual contact decisions gives the position permutations
of the specified side. -/
theorem runs_pos (F : Finset (Site p)) (s : Bool) :
    RunsJoined p (contactAt (lineSupport F s)) (pos F s) := by
  refine ⟨rfl,?_⟩
  intro c t ht
  dsimp only
  simp only [pos_support F s]
  rw [pos,move_eq_forward_decision _ c ht]
  split <;> rfl

/-- Equality of the joined pairing and of the first block membership
implies the two forward membership tests and the partner test. -/
theorem RunsJoined.matches (h : RunsJoined p C P) (hf : lineSupport F s ∈ supports p a b)
    (out : P (length p) = pos F s (length p))
    (top : ∀ i, P (p*p) i < p ↔ pos F s (p*p) i < p) :
    Matches (lineSupport F s) C := by
  have ref := runs_pos F s
  have first (i : ℕ) : finish p C false i < p ↔ exits (lineSupport F s) false i < p := by
    rw [← finish_support hf,finish,finish,← h.first le_rfl,← ref.first le_rfl]
    exact top i
  have ends (i j : ℕ) (hi : i < 2*p)
      (e : finish p C false i + finish p C true j + 1 = 2*p) :
      exits (lineSupport F s) false i + exits (lineSupport F s) true j + 1 = 2*p := by
    have bnd : P (length p) i < 2*p := out ▸ pos_lt F s le_rfl hi
    have pair := h.partner bnd e
    rw [out] at pair
    rw [← finish_support hf,← finish_support hf]
    exact ref.meet pair
  constructor
  · intro c j hj
    cases c
    · exact first j
    let i := (pos F s (length p)).symm (2*p-1-j)
    have eq : P (length p) i + j + 1 = 2*p := by
      unfold i
      rw [out,apply_symm_apply]
      omega
    have := h.meet eq
    have := ends i j (entry_lt F s le_rfl (by omega)) this
    have := first i
    omega
  · intro c i j hi hj e
    cases c
    · exact ends i j hi e
    · rw [Nat.add_comm (finish _ _ true _)] at e
      rw [Nat.add_comm (exits _ true _)]
      exact ends j i hj e

end SymFun.HookRibbon.Circular.Tours
