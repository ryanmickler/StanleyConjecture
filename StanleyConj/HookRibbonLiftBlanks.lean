import StanleyConj.HookRibbonLiftLists

/-!
# Order of the blanks for the crossing diagram

We check the assertion on the two block maxima in *Interval bounds and
changes of matching in the hook degeneration*, unpublished
`bdd_circular_intervals.md` at `52e4bc7`, §3. We retain the possibility
that the two extras are paired, as in GPT Astra 6.3, *A Boolean interval
partition of the residual circular complex*, unpublished
`residual_tour.md` at `786eebf`, §4, Lemma 5, step 2.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a i j : ℕ} {E σ τ : Perm ℕ}

/-- If the initial order and terminal order agree within a half,
the common order must agree too. -/
def ShortCut (p : ℕ) (E σ : Perm ℕ) : Prop :=
  ∀ ⦃i j⦄, i < j → j < 2*p → E i < E j → (σ i < p ↔ σ j < p) → σ i < σ j

/-- An input at a blank output is either fixed or paired with the
extra Y. In the latter case only the extra X can use the right block. -/
theorem CutOrders.blank_output (h : CutOrders p a E σ τ) (hi : i < 2*p)
    (blank : p ≤ E i) :
    (i < p ∧ E i = p+i ∧ i ≠ a ∧ (σ i < p ↔ i < a)) ∨
      (E i = p+a ∧ ((i = a ∧ i < p ∧ p ≤ σ i) ∨ (p ≤ i ∧ σ i < p))) := by
  have e := slot_lt h.outside hi
  by_cases ne : E i - p ≠ a
  · obtain ⟨out,top⟩ := h.fixed (E i-p) (by omega) ne
    have eq : E i-p = i := E.injective (by omega)
    exact .inl ⟨by omega,by omega,by omega,by rwa [eq] at top⟩
  have line : onLine p a i := by
    refine ⟨hi,fun low => ?_⟩
    by_contra no
    have := (h.fixed i low no).1
    omega
  have ord := h.block i line
  unfold Xcoord Ycoord at ord
  have := line.2
  right
  omega

/-- Top blanks of the X grid are exactly the initial `a` blanks.
The terminal position of the extra X never exceeds `p+a`. -/
theorem CutOrders.blank_input (h : CutOrders p a E σ τ) (hi : i < p) :
    (σ i < p ↔ i < a) ∧ ((i = a ∧ E i ≤ p+a) ∨ E i = p+i) := by
  by_cases ne : i ≠ a
  · exact ⟨(h.fixed _ hi ne).2,.inr (h.fixed _ hi ne).1⟩
  have ord := h.block i ⟨by omega,fun _ => by omega⟩
  unfold Xcoord Ycoord at ord
  have blank := h.blank_output (show i < 2*p by omega)
  by_cases low : E i < p
  · omega
  have := blank (by omega)
  omega

/-- In the first grid shortest order preserves the input order of
the blanks, even if the first right blank has a physical partner. -/
theorem CutOrders.first_order (h : CutOrders p a E σ τ) (short : ShortCut p E σ)
    (i j : ℕ) (ij : i < j) (hj : j < p) : σ i < σ j := by
  have l := h.blank_input (ij.trans hj)
  have r := h.blank_input hj
  by_cases same : σ i < p ↔ σ j < p
  · exact short ij (by omega) (by omega) same
  omega

/-- Within the blank outputs of the joined diagram the cut order
is increasing. The possible extra output may belong to either half. -/
theorem CutOrders.end_order (h : CutOrders p a E σ τ) (short : ShortCut p E σ)
    (hi : i < 2*p) (hj : j < 2*p) (bl : p ≤ E i) (lt : E i < E j) :
    σ i < σ j := by
  have l := h.blank_output hi bl
  have r := h.blank_output hj (bl.trans lt.le)
  by_cases same : σ i < p ↔ σ j < p
  · exact short (by omega) hj lt same
  omega

/-- The opposite forward order also preserves all its blanks.
Reversing both the terminal and cut positions gives the desired
comparison, including when both extras are paired. -/
theorem CutOrders.second_order (h : CutOrders p a E σ τ) (short : ShortCut p E σ)
    (i j : ℕ) (ij : i < j) (hj : j < p) : τ i < τ j := by
  let x := E.symm (2*p-1-j)
  let y := E.symm (2*p-1-i)
  have ex : E x = 2*p-1-j := apply_symm_apply _ _
  have ey : E y = 2*p-1-i := apply_symm_apply _ _
  have hx : x < 2*p := input_lt h.outside (by omega)
  have hy : y < 2*p := input_lt h.outside (by omega)
  have := h.end_order short hx hy (by omega) (by omega)
  have := (h.meet x hx j).mpr (by omega)
  have := (h.meet y hy i).mpr (by omega)
  omega

end SymFun.HookRibbon.Circular.Tours
