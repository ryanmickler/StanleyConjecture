import StanleyConj.HookRibbonInitialPatchOrder

/-!
# Square-zero completion by finite elimination

This proves the differential construction for ordered matchings needed
in Codex, `bdd_circular_loops.md` §5 (6)–(8) at 52e4bc7 (unpublished).
Once a potential and a preserved cut have been fixed, the signed seed is
corrected at successively larger positive costs. Finiteness gives a
uniform stopping bound.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PathDiagram

open Finset Matrix

variable {I : Type} (G : PathDiagram I)

/-- The signed seed is allowed. Opposite directions cannot prescribe
the same nonzero entry. -/
theorem exists_allowed : ∃ D, G.Allowed D := by
  classical
  let M : Matrix I I ℂ := Matrix.of fun i j =>
    if G.arc true i j then sign true else if G.arc false i j then sign false else 0
  have ha {i j} (h : M i j ≠ 0) : ∃ s, G.arc s i j := by
    by_contra! hn
    exact h (by simp [M,hn])
  refine ⟨M,?_,?_,?_,?_⟩
  · intro s i j h
    cases s
    · have ht : ¬ G.arc true i j := by
        intro ht
        have := G.reflect false i j
        have := G.forward h
        have := G.forward ht
        simp only [Bool.not_false] at *
        omega
      simp [M,h,ht]
    · simp [M,h]
  · intro i j h
    obtain ⟨s,hs⟩ := ha h
    exact G.odd hs
  · intro i j h
    obtain ⟨s,hs⟩ := ha h
    exact G.closed hs
  · intro i j h t ht
    obtain ⟨s,hs⟩ := ha h
    have hne : s ≠ t := by rintro rfl; contradiction
    have he : t = (!s) := by cases s <;> cases t <;> simp at hne ⊢
    rw [he,← G.cost_arc hs]
    exact G.cost_lt (G.forward hs)

variable [Fintype I]

/-- Arbitrarily high error bounds are attainable without changing
the cost-zero coefficients, colours or cut. -/
theorem solve_to (n : ℕ) : ∃ D, G.Allowed D ∧ G.Bounded D ((n : ℤ)+1) := by
  classical
  induction n with
  | zero =>
    obtain ⟨D,h⟩ := G.exists_allowed
    exact ⟨D,h,by simpa using h.initial⟩
  | succ n ih =>
    obtain ⟨D,h,b⟩ := ih
    rw [Nat.cast_succ]
    exact b.improve h (by omega)

/-- **Filtered completion in arbitrary size.** A signed pair of
noncrossing matchings with the exposure and potential hypotheses
admits a square-zero completion by strictly higher entries. Every
nonzero entry respects the original cut. -/
theorem solve : ∃ D, G.Allowed D ∧ D*D = 0 := by
  classical
  let f (e : I × I) := (G.cost true e.1 e.2).toNat
  obtain ⟨D,h,b⟩ := G.solve_to (univ.sup f)
  refine ⟨D,h,?_⟩
  ext i j
  rw [Matrix.zero_apply]
  by_contra hn
  have hu : (G.cost true i j).toNat ≤ univ.sup f := le_sup (f := f) (mem_univ (i,j))
  have := b hn true
  omega

end SymFun.HookRibbon.Circular.PathDiagram
