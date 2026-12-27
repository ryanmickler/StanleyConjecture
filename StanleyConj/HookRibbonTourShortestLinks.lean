import StanleyConj.HookRibbonTourOneLine
import StanleyConj.HookRibbonLargeLink
import StanleyConj.HookRibbonResidualCoverage

/-!
# Reduction to shortest one-line links in both rank conventions

For Theorem 7 in `mixed_hook_tours.md` at `6a9e64d`, §6, and
`residual_tour.md` at `559f43b`, §5, combine the split-link
calculation with the nonminimal word argument. This leaves the sign
test on a single line whose word is shortest for its own blocks and
output. We state that test with the original tour signs. It is proved
for both rank conventions in `HookRibbonShortestLine`.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Connected LargeLink Finset

variable {p a b k : ℕ} {X : Finset (Finset (Site p))} {T F G : Finset (Site p)}
  {M : Machine (Site p) State} {s : Bool} {w : Slot p} {d : Bool → ℕ → Bool × ℕ}

/-- Minimum crossing test on a line of arbitrary size. At size zero
there are no comparisons and the empty word is shortest. -/
def shortestLine : {p : ℕ} → Finset (LSite p) → Prop
  | 0,_ => True
  | _+1,P => Shortest P

/-- The sign condition for large interior links on one line. All possible
additions lie on the same line, and crossing at every available
comparison on that line is shortest for its own data. Proved as
`ordinary_shortest_holds` and `residual_shortest_holds` in
`HookRibbonShortestLine`. -/
def Machine.ShortestLineUnique (M : Machine (Site p) State) (X : Finset (Finset (Site p)))
    (k : ℕ) : Prop :=
  ∀ T : Finset (Site p), T.card + 2 = k → Interior X T → 5 ≤ (vertices X T).card →
    ∀ s, (∀ x ∈ vertices X T, side x = s) → shortestLine (lineSupport T s) →
    ∀ F ∈ X, ∀ G ∈ X, M.PositiveOver T F → M.PositiveOver T G → F = G

/-- If all possible additions are on line s, any completion agrees
with the original face on the opposite line. -/
theorem opposite_unchanged (one : ∀ x ∈ vertices X T, side x = s) (hf : F ∈ X) (h : T ⊆ F) :
    lineSupport F (!s) = lineSupport T (!s) := by
  ext z
  simp only [lineSupport,mem_filter,mem_univ,true_and]
  refine ⟨fun hz => ?_,fun hz => h hz⟩
  by_contra hn
  have e := one _ (sdiff_subset_vertices hf h (mem_sdiff.mpr ⟨hz,hn⟩))
  cases s <;> contradiction

/-- **One nonminimal line.** For any slot machine with the given
circuit and ridge rules, the nonminimal case of the sign test holds
even without interiority or a lower bound on the link size. -/
theorem unique_of_nonminimal (m : SlotMachine M d w) (rule : CircuitRule p a b d)
    (opp : M.Opposite (pairedFacets p a b))
    (one : ∀ x ∈ vertices (pairedFacets p a b) T, side x = s)
    (bad : ¬ shortestLine (lineSupport T s)) (ht : T.card + 2 = F.card)
    (hf : F ∈ pairedFacets p a b) (hg : G ∈ pairedFacets p a b)
    (pf : M.PositiveOver T F) (pg : M.PositiveOver T G) : F = G := by
  cases p with
  | zero => exact (bad trivial).elim
  | succ n =>
    have f := withLine_supports s F
    have g := withLine_supports s G
    have t := withLine_supports s T
    rw [opposite_unchanged one hf pf.1] at f
    rw [opposite_unchanged one hg pg.1] at g
    have gap : (lineSupport T s).card + 2 = (lineSupport F s).card := by
      have e := congrArg Finset.card t
      have r := congrArg Finset.card f
      cases s <;> simp only [withLine,ite_true,Bool.false_eq_true,ite_false,card_disjSum] at e r <;>
        omega
    have eq := nonminimal_unique_line (s := s) (O := lineSupport T (!s)) (T := lineSupport G s)
      (P := lineSupport T s) m rule opp bad gap (by rwa [f]) (by rwa [g])
      (by rwa [t,f]) (by rwa [t,g])
    exact f.symm.trans ((congrArg (fun U => withLine s U (lineSupport T (!s))) eq).trans g)

/-- For the ordinary grid it suffices to prove the shortest one-line
case. The split case uses the reversal of the two triples of names. -/
theorem largeLinkSigns_of_shortest
    (short : (grid a b).ShortestLineUnique (circularFacets a b) ((a+b+1)^2-1)) :
    LargeLinkSigns a b := by
  intro T ht hi hv F hf G hg pf pg
  rcases ordinary_line_cases ht hi hv with ⟨s,one⟩|⟨split,_⟩
  · by_cases h : shortestLine (lineSupport T s)
    · exact short T ht hi hv s one h F hf G hg pf pg
    · exact unique_of_nonminimal (ordinary_machine a b) (circuitRule a b) (opposite_holds a b)
        one h (ht.trans (card_facet hf).symm) hf hg pf pg
  · exact ordinary_split_unique ht hi hv split hf hg pf pg

namespace Residual

/-- The large-link test for residual ranks reduces to shortest
one-line links. Endpoint ranks have no large links. -/
theorem largeLinkUnique_of_shortest
    (short : (residualGrid a b).ShortestLineUnique (residualFacets a b) ((a+b)^2)) :
    (residualGrid a b).LargeLinkUnique (residualFacets a b) ((a+b)^2) := by
  intro T ht hi hv F hf G hg pf pg
  by_cases e : a = 0 ∨ b = 0
  · exact (residual_no_large_of_zero e ht hi hv).elim
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  rcases residual_line_cases ha hb ht hi hv with ⟨s,one⟩|⟨split,_⟩
  · by_cases h : shortestLine (lineSupport T s)
    · exact short T ht hi hv s one h F hf G hg pf pg
    · exact unique_of_nonminimal (residual_machine ha) (circuitRule ha hb) (opposite_holds ha hb)
        one h (ht.trans (residual_card hf).symm) hf hg pf pg
  · exact residual_split_unique ht hi hv split hf hg pf pg

/-- **Residual Boolean intervals from connectivity and shortest links.**
When both ranks are positive, require connectivity between pairs of
labels over prescribed sites and uniqueness on shortest one-line
links. The zero ranks require neither hypothesis. -/
theorem intervals_of_connectivity_and_shortest
    (conn : 0 < a → 0 < b → LabelPairsConnected (a+b) a b)
    (short : 0 < a → 0 < b →
      (residualGrid a b).ShortestLineUnique (residualFacets a b) ((a+b)^2)) :
    ResidualIntervals a b :=
  intervals_of_connectivity_and_signs conn fun ha hb => largeLinkUnique_of_shortest (short ha hb)

end Residual

end SymFun.HookRibbon.Circular.Tours
