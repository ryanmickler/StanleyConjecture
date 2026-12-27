import StanleyConj.HookRibbonInitialTraversal
import StanleyConj.HookRibbonLoopParity

/-!
# A closed traversal cuts out a block of the signed representative

Codex, *Exact prefix and circular counts*, §5 at `prefix_count.md` at
`6ea539c` (unpublished). We use `Tours.LoopParity.extend_matching` and
the traversal conventions of `compatible_of_balance`. The cut works for
any union of closed traversals, including a single repeated edge.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Tours Finset

variable {p : ℕ} {S T : Finset (LSite p)} {C : Finset (Fin p)}
    {J : ↥C → Fin p} {σ : Equiv.Perm ↥C} {i j : Fin p}

/-- A physical arc cannot cross from the chosen traversal to its
complement. The local index J on the second side is reversed to
obtain the physical Y index. -/
theorem traversal_cut
    (top : ∀ k : ↥C, arcAt p (label S) k.val.val (J k).val)
    (bot : ∀ k : ↥C, arcAt p (label T) (J k).val (σ k).val.val)
    (h : arcAt p (label S) j.val i.rev.val ∨ arcAt p (label T) i.rev.val j.val) :
    j ∈ C ↔ i ∈ univ.image (fun k => (J k).rev) := by
  obtain ⟨_,hp⟩ := LoopParity.extend_matching (label_matching S)
  obtain ⟨_,hq⟩ := LoopParity.extend_matching (label_matching T)
  exact traversal_cut_of_extensions hp hq top bot h

/-- **Vanishing across the cut.** Both matrix entries between X j
and Y i vanish whenever precisely one endpoint belongs to the
traversal. Only the two lists of arcs and the return permutation
are needed from the hypotheses of `compatible_of_balance`. -/
theorem signedMatching_zero_of_traversal_cut
    (top : ∀ k : ↥C, arcAt p (label S) k.val.val (J k).val)
    (bot : ∀ k : ↥C, arcAt p (label T) (J k).val (σ k).val.val)
    (h : decide (j ∈ C) ≠ decide (i ∈ univ.image fun k => (J k).rev)) :
    signedMatching p (label S) (label T) (.A i j) = 0 ∧
      signedMatching p (label S) (label T) (.B j i) = 0 := by
  constructor
  · by_contra hn
    exact h (decide_eq_decide.mpr (traversal_cut top bot (signedMatching_arc (.inl hn))))
  · by_contra hn
    exact h (decide_eq_decide.mpr (traversal_cut top bot (signedMatching_arc (.inr hn))))

end SymFun.HookRibbon.Circular
