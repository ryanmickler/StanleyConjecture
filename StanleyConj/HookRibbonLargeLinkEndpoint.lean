import StanleyConj.HookRibbonLargeLinkWinning

/-!
# Reduction of both shortest-line sign tests to active patterns

For GPT Astra 6.3, *Integral mixed differences for every hook by a
shelling of the circular complex*, `mixed_hook_tours.md` at `6a9e64d`,
§6, and *A Boolean interval partition of the residual circular complex*,
`residual_tour.md` at `559f43b`, §5 (unpublished). This leaves a test
on two pairs of ordered comparisons on the same four to six active
names, with the exterior return induced by the connection rule. The
test is `ActiveTest`, and `active_of_tests` in
`HookRibbonLargeLinkReduction` reduces it to three statements that are
proved in later modules.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset

variable {p a b k : ℕ} {d : Bool → ℕ → Bool × ℕ} {w : Slot p}
  {M : Machine (Site p) State}

/-- For each shortest large link test the active endpoint data with
its common return. The two candidate patterns need only pass the
necessary tests in `Pattern.Legal` and `Pattern.Wins`. -/
def ActiveTest (p a b : ℕ) (d : Bool → ℕ → Bool × ℕ) : Prop :=
  ∀ (T : Finset (Site p)) (s : Bool), 5 ≤ (vertices (pairedFacets p a b) T).card →
    ShortGrid (pairedFacets p a b) T s (if s then b else a) (if s then a else b) →
    ∀ (z : Slot p) (A : ActiveCut (pairedFacets p a b) T s (if s then b else a) d z),
      let V := active T s (if s then b else a)
      4 ≤ V.card → V.card ≤ 6 → Pattern.Overlap V (Xcoord p) (yEnd T s) A.returnMap A.root

/-- The active overlap test suffices for all shortest links of a
pure paired grid with the given circuit and ridge sign rules. -/
theorem shortest_of_active (pure : ∀ F ∈ pairedFacets p a b, F.card = k)
    (m : SlotMachine M d w) (rule : CircuitRule p a b d)
    (opp : M.Opposite (pairedFacets p a b)) (test : ActiveTest p a b d) :
    M.ShortestLineUnique (pairedFacets p a b) k := by
  intro T ht hi hv s line short F hf G hg pf pg
  have H := shortGrid_of_shortest pure ht hi hv line short
  obtain ⟨A⟩ := H.cut rule.2 w
  cases p with
  | zero =>
    obtain ⟨x,_⟩ := H.nonempty
    have := entry_bound T x false
    omega
  | succ n =>
    exact A.unique_of_overlap H m rule.2 opp (test T s hv H w A H.bounds.1 H.bounds.2) hf hg pf pg

/-- Ordinary shortest links in every rank reduce to the active test. -/
theorem ordinary_shortest_of_active (test : ActiveTest (a+b+1) a b (connect a b)) :
    (grid a b).ShortestLineUnique (circularFacets a b) ((a+b+1)^2-1) :=
  shortest_of_active (fun _ hf => card_facet hf) (ordinary_machine a b)
    (circuitRule a b) (opposite_holds a b) test

/-- Residual shortest links reduce to the active test in positive
ranks. There are no large links at the two extremes. -/
theorem residual_shortest_of_active
    (test : 0 < a → 0 < b → ActiveTest (a+b) a b (residualConnect a b)) :
    (residualGrid a b).ShortestLineUnique (residualFacets a b) ((a+b)^2) := by
  by_cases e : a = 0 ∨ b = 0
  · intro T ht hi hv
    exact (residual_no_large_of_zero e ht hi hv).elim
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  exact shortest_of_active (fun _ hf => residual_card hf) (residual_machine ha)
    (Residual.circuitRule ha hb) (Residual.opposite_holds ha hb) (test ha hb)

end SymFun.HookRibbon.Circular.Tours.LargeLink
