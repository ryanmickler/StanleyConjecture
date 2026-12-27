import StanleyConj.HookRibbonTourComparison
import StanleyConj.HookRibbonConnectedSites

/-!
# The targets and minimum lengths for the two triangular grids

In the single-line reduction of `mixed_hook_tours.md` at `6a9e64d`,
§6, Theorem 7, the target label fixes the names in the first half
and the completed matching. We recover these data in joined word
coordinates from `Connected.pair`. All statements apply also to the
residual ranks in `residual_tour.md` at `3424741`, §5.
-/

namespace SymFun.HookRibbon.Circular.Connected

open Tours Words Words.TourHecke Equiv Finset

variable {n a b : ℕ} {P S T : Finset (LSite (n+1))}

/-- The available words on a single line of side length `n+1`. The
prescribed contacts `P` are absent. The second square is read from
the join, so both time and numbering are reversed. -/
def lineWords (P : Finset (LSite (n+1))) : Grids (n+1+n) :=
  let q := pair P (contactAt P)
  (q.1.map Prod.fst,(backward q.2).map Prod.fst)

/-- The two target data for a support: membership of the first block
at the join and final permutation in the joined order. -/
def lineTarget (S : Finset (LSite (n+1))) :
    Set (Fin (n+1+n+1)) × Perm (Fin (n+1+n+1)) :=
  let q := pair ∅ (contactAt S)
  (firstBlock (n+1) (out q.1),joinedOut q.1 q.2)

/-- All decisions use the same two lists of available letters,
depending only on the prescribed contacts. -/
theorem lineWords_eq (P : Finset (LSite (n+1))) (C : Decisions) :
    lineWords P = ((pair P C).1.map Prod.fst,(backward (pair P C).2).map Prod.fst) := by
  obtain ⟨a,b⟩ := pair_map P (contactAt P) C
  unfold lineWords
  simp only [backward_map,a,b]

/-- Removing prescribed contacts from the list of available
comparisons leaves the forward outputs unchanged. -/
theorem out_trace_eq (hp : P ⊆ S) (c : Bool) :
    out (trace P (contactAt S) c ((n+1)*(n+1))) =
      out (trace ∅ (contactAt S) c ((n+1)*(n+1))) := by
  apply inv_injective
  ext x : 1
  apply Fin.ext
  rw [trace_out (keeps_of_subset hp) _ _ le_rfl,
    trace_out (keeps_of_subset (empty_subset S)) _ _ le_rfl]

/-- The same target can be computed after removing any prescribed
subset of the support. -/
theorem lineTarget_eq (hp : P ⊆ S) :
    lineTarget S = (firstBlock (n+1) (out (pair P (contactAt S)).1),
      joinedOut (pair P (contactAt S)).1 (pair P (contactAt S)).2) := by
  simp only [lineTarget,pair,joinedOut,out_backward,out_trace_eq hp]

/-- The combined number of available letters is the number of cells
of the two squares less the prescribed sites. -/
theorem lineWords_length (P : Finset (LSite (n+1))) :
    (lineWords P).1.length + (lineWords P).2.length + P.card = 2*((n+1)*(n+1)) := by
  have count (c : Bool) (t : ℕ) :
      (trace P (contactAt P) c t).length = flags (trace P (contactAt P) c t) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [trace_succ]
      cases contactAt P c t <;> simp [ih]
  simpa only [lineWords,pair,backward,List.length_map,List.length_reverse,count]
    using pair_count (P := P) (subset_refl _)

/-- **Every grid target has the required global crossing bound.**
Competitors may use arbitrary words, including words produced by
commuting or braiding letters or moving a letter across the join.
The number of crossings is at least the number of cells outside S. -/
theorem lineTarget_minimum (hs : S ∈ supports (n+1) a b) :
    requiresCrossings (n+1) (lineTarget S).1 1 (lineTarget S).2
      (2*((n+1)*(n+1)) - S.card) := by
  obtain ⟨J,hj⟩ := JoinedWords.exists_fitting (pair ∅ (contactAt S))
  have h := requiresCrossings_of_solution (witness_solution hs (empty_subset _) hj)
  rw [← firstBlock_eq hj.blocks.1] at h
  have count := pair_count (empty_subset S)
  rw [show 2*((n+1)*(n+1)) - S.card =
      flags (pair ∅ (contactAt S)).1 + flags (pair ∅ (contactAt S)).2 by omega]
  exact h

/-- For supports two sites larger than the prescribed face the target
requires at least the length of the word minus two crossings. -/
theorem lineTarget_pair_bound (hs : S ∈ supports (n+1) a b) (h : P.card + 2 = S.card) :
    requiresCrossings (n+1) (lineTarget S).1 1 (lineTarget S).2
      ((lineWords P).1.length + (lineWords P).2.length - 2) := by
  have := lineWords_length P
  rw [show (lineWords P).1.length + (lineWords P).2.length - 2 =
    2*((n+1)*(n+1)) - S.card by omega]
  exact lineTarget_minimum hs

end SymFun.HookRibbon.Circular.Connected
