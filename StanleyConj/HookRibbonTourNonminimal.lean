import StanleyConj.HookRibbonTourOriginalWord

/-!
# Uniqueness for nonminimal joined words from the original ridges

This proves the word argument in `residual_intervals/progress.md` at
`9732d44`, “Next step for the link argument”. The hypotheses on single
omissions concern only actual deletions from the given word. No
assumptions on the signs at transformed words are necessary.
`HookRibbonTourShortestLinks` applies the result to Theorem 7 of
`mixed_hook_tours.md` at `6a9e64d`, §6.
-/

namespace SymFun.HookRibbon.Words.TourHecke

open Equiv Finset

variable {m k : ℕ} {x y : Grids m} {ι : Type*}
  {I : Finset ι} {B : ι → Set (Fin (m+1))} {τ : ι → Perm (Fin (m+1))}
  {π : ι → Fin (m+1) ↪ ℕ}

/-- A fixed cut order determines its first block as a set of names. -/
theorem firstBlock_eq {D : Set (Fin (m+1))} {σ : Perm (Fin (m+1))}
    (h : HasBlocks k D σ) : firstBlock k σ = D := by
  ext a
  exact h.pos a

/-- With no omissions there is at most one possible target, provided
the target index is determined by the prescribed blocks and output. -/
theorem zero_sum_le_one (k : ℕ) (π : ι → Fin (m+1) ↪ ℕ) (x : Grids m)
    (inj : Set.InjOn (fun h => (B h,τ h)) I) :
    ∑ h ∈ I, (joinedChoices (π h) k (B h) 1 (τ h) x.1 x.2 0).card ≤ 1 := by
  classical
  let P (h : ι) := HasBlocks k (B h) (wordPerm x.1) ∧ wordPerm x.1 * wordPerm x.2 = τ h
  have eq : ∑ h ∈ I, (joinedChoices (π h) k (B h) 1 (τ h) x.1 x.2 0).card =
      (I.filter P).card := by
    rw [Finset.card_filter]
    exact sum_congr rfl fun h _ => zero_count
  rw [eq,card_le_one]
  intro a ha b hb
  obtain ⟨ma,ga,ea⟩ := mem_filter.mp ha
  obtain ⟨mb,gb,eb⟩ := mem_filter.mp hb
  exact inj ma mb (Prod.ext ((firstBlock_eq ga).symm.trans (firstBlock_eq gb)) (ea.symm.trans eb))

/-- If the shorter word is itself nonminimal, a second double
comparison reduces the single-omission count to degree zero.
This case uses no hypothesis on single deletions of the grid. -/
theorem single_nonminimal (π : ι → Fin (m+1) ↪ ℕ)
    (e : Exposes k x y) (inj : Set.InjOn (fun h => (B h,τ h)) I)
    (bound : ∀ h ∈ I, requiresCrossings k (B h) 1 (τ h) (x.1.length + x.2.length - 1)) :
    ∑ h ∈ I, (joinedChoices (π h) k (B h) 1 (τ h) x.1 x.2 1).card ≤ 1 := by
  apply le_trans _ (zero_sum_le_one k π y inj)
  exact le_of_eq (sum_congr rfl fun h hm => e.single (bound h hm))

/-- **One-line reduction for every nonminimal word.** Suppose that
the original joined word is longer than necessary for its full
output and halves. Each admissible target is determined by its
output and halves, and requires all but at most two crossings.
If every literal deletion admits at most one positive completion
by a single further omission, then the original word admits at
most one completion by two positive omissions. Each target can
use a different priority order. -/
theorem nonminimal_unique {D : Set (Fin (m+1))}
    (hu : HasBlocks k D (wordPerm x.1))
    (bad : ¬ requiresCrossings k D 1 (wordPerm x.1 * wordPerm x.2)
      (x.1.length + x.2.length))
    (inj : Set.InjOn (fun h => (B h,τ h)) I)
    (bound : ∀ h ∈ I, requiresCrossings k (B h) 1 (τ h) (x.1.length + x.2.length - 2))
    (ridge : ∀ z, SingleDeletion x z →
      ∑ h ∈ I, (joinedChoices (π h) k (B h) 1 (τ h) z.1 z.2 1).card ≤ 1) :
    ∑ h ∈ I, (joinedChoices (π h) k (B h) 1 (τ h) x.1 x.2 2).card ≤ 1 := by
  obtain ⟨y,e⟩ := expose_double hu bad
  have shorten : ∑ h ∈ I, (joinedChoices (π h) k (B h) 1 (τ h) x.1 x.2 2).card =
      ∑ h ∈ I, (joinedChoices (π h) k (B h) 1 (τ h) y.1 y.2 1).card :=
    sum_congr rfl fun h hm => e.pair (bound h hm)
  rw [shorten]
  let A := firstBlock k (wordPerm y.1)
  have ha : HasBlocks k A (wordPerm y.1) := hasFirstBlock _ _
  by_cases hy : requiresCrossings k A 1 (wordPerm y.1 * wordPerm y.2)
      (y.1.length + y.2.length)
  · obtain ⟨z,hz,move⟩ := e.original_deletion ha hy
    apply le_trans _ (ridge z hz)
    exact le_of_eq (sum_congr rfl fun _ _ => move.card _ _ _ _ _)
  · obtain ⟨z,ez⟩ := expose_double ha hy
    apply single_nonminimal π ez inj
    have len := e.length_eq
    change y.1.length + y.2.length + 1 = x.1.length + x.2.length at len
    rw [show y.1.length + y.2.length - 1 = x.1.length + x.2.length - 2 by omega]
    exact bound

end SymFun.HookRibbon.Words.TourHecke
