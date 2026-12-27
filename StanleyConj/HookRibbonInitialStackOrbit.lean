import StanleyConj.HookRibbonInitialStackClear

/-!
# The full stack space lies in the matching closure

Codex, `bdd_circular_facets.md` §3, Lemma 4, at 52e4bc7 (unpublished).
Remove one slot of minimum width at a time. Either the slot is
irrelevant or a stack pivot clears it. This proves the closure assertion
on both orientations without generic-rank hypotheses.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix

variable {p a b : ℕ} {S : Finset (LSite p)} {M : LineBlocks p}
  {D : Finset (LocalSlot p)}

/-- Remove a shortest slot without losing closure towards larger widths. -/
theorem WideSlots.erase (h : WideSlots D) {e : LocalSlot p}
    (he : ∀ f ∈ D, slotWidth e ≤ slotWidth f) : WideSlots (D.erase e) := by
  intro x hx y hy
  have hx' := (mem_erase.mp hx).2
  refine mem_erase.mpr ⟨?_,h _ hx' _ hy⟩
  exact fun hh => (he _ hx').not_gt (hh ▸ hy)

/-- Induction on the set of permitted nonmatching entries. -/
theorem StackMask.inMatching (pos : Bool) (hs : LineFace a b S)
    (hw : WideSlots D) (h : StackMask S D M) : InMatching pos (label S) M := by
  induction D using Finset.strongInductionOn generalizing M with
  | _ D ih =>
    by_cases hd : D.Nonempty
    · obtain ⟨⟨t,i,j⟩,hm,hmin⟩ := D.exists_min_image slotWidth hd
      have hi : ∀ N, StackMask S (D.erase (t,i,j)) N → InMatching pos (label S) N :=
        fun N hn => ih _ (erase_ssubset hm) (hw.erase hmin) hn
      by_cases ha : StackAllowed S t i j ∧ localArc t i j ∉ label S
      · obtain ⟨ha,hn⟩ := ha
        obtain ⟨k,hk,hp⟩ | ⟨k,hk,hp⟩ := ha.pivot hs hn
        · exact h.pivot_nonzero hp fun N hN hz =>
            InMatching.undo hk (hi _ (hN.clear_row hw ha hk hp hz))
        · exact h.pivot_nonzero hp fun N hN hz =>
            InMatching.undo hk (hi _ (hN.clear_col hw ha hk hp hz))
      · apply hi M
        intro s x y hxy
        by_cases he : (s,x,y) = (t,i,j)
        · cases he
          have he' := (h _ _ _ hxy).1
          exact ⟨he',Or.inl (of_not_not fun hn => ha ⟨he',hn⟩)⟩
        · exact h.keep hxy he
    · exact inMatching_of_subset pos fun t i j he =>
        (h t i j he).2.resolve_right fun h' => hd ⟨_,h'⟩

/-- **Lemma 4, geometric conclusion.** Every pair sending each
selected column to arbitrary later unselected positions of the other
colour, killing all unselected columns, belongs to the matching
closure. Only the line-face inequalities are assumed. -/
theorem StackSparse.inMatching (pos : Bool) (hs : LineFace a b S)
    (h : StackSparse S M) : InMatching pos (label S) M :=
  StackMask.inMatching (D := univ) pos hs (fun _ _ _ _ => mem_univ _)
    fun t i j he => ⟨h t i j he,Or.inr (mem_univ _)⟩

end SymFun.HookRibbon.Circular
