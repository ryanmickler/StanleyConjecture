import StanleyConj.HookRibbonTourJoinedCount

/-!
# Joined word moves preserve all positive counts

In the argument for Theorem 7 of `mixed_hook_tours.md` at `6a9e64d`,
§6, different labels can have different orders of first visit. We
compare the two words separately for each legal output, prescribed
set at the join and order of visits. This proves invariance under
the three allowed moves without requiring one priority for the
entire link.
-/

namespace SymFun.HookRibbon.Words.TourHecke

open Equiv

variable {m : ℕ}

/-- A pair of comparison words, one before and one after the join. -/
abbrev Grids (m : ℕ) := List (Fin m) × List (Fin m)

/-- The elementary changes to a joined word, together with their
inverses and compositions. At cut `k` only comparisons whose two
positions lie in the same block can cross the join. -/
inductive Moves (k : ℕ) : Grids m → Grids m → Prop where
  | leftCommute (u v w : List (Fin m)) (i j : Fin m) (h : i.val + 1 < j.val) :
      Moves k (u ++ i :: j :: v,w) (u ++ j :: i :: v,w)
  | rightCommute (u v w : List (Fin m)) (i j : Fin m) (h : i.val + 1 < j.val) :
      Moves k (w,u ++ i :: j :: v) (w,u ++ j :: i :: v)
  | leftBraid (u v w : List (Fin m)) (i j : Fin m) (h : i.succ = j.castSucc) :
      Moves k (u ++ i :: j :: i :: v,w) (u ++ j :: i :: j :: v,w)
  | rightBraid (u v w : List (Fin m)) (i j : Fin m) (h : i.succ = j.castSucc) :
      Moves k (w,u ++ i :: j :: i :: v) (w,u ++ j :: i :: j :: v)
  | shift (u v : List (Fin m)) (i : Fin m) (h : i.val + 1 ≠ k) :
      Moves k (u ++ [i],v) (u,i :: v)
  | refl (x : Grids m) : Moves k x x
  | symm {x y} : Moves k x y → Moves k y x
  | trans {x y z} : Moves k x y → Moves k y z → Moves k x z

variable {x y : Grids m} {k : ℕ}

/-- **Invariance of the count under all joined word moves.** Keep the
initial state, final output, intermediate halves, priorities and
number of omissions fixed. The two grids can otherwise change under
any sequence of the allowed moves. -/
theorem Moves.card (h : Moves k x y) (π : Fin (m+1) ↪ ℕ) (D : Set (Fin (m+1)))
    (σ τ : Perm (Fin (m+1))) (n : ℕ) :
    (joinedChoices π k D σ τ x.1 x.2 n).card = (joinedChoices π k D σ τ y.1 y.2 n).card := by
  rw [← coeff_joinedEnumerator,← coeff_joinedEnumerator]
  suffices joinedEnumerator π k D σ τ x.1 x.2 = joinedEnumerator π k D σ τ y.1 y.2 by
    rw [this]
  induction h with
  | leftCommute u v w i j e | rightCommute u v w i j e =>
    simp only [joinedEnumerator,joined,word_commute π u v i j _ _ e]
  | leftBraid u v w i j e | rightBraid u v w i j e =>
    simp only [joinedEnumerator,joined,word_braid π u v i j _ _ e]
  | shift u v i e => exact move_join π _ k D _ u v σ i e
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

/-- **Moving to a double swap in either grid.** For a family of
targets with individual priority orders, suppose they all require at
least `d` crossings with their prescribed halves. If moves expose a
double swap in length `d+2`, replace it by a single letter. The total
number of double positives equals the total number of single positives
for the shortened word. No correspondence between individual choices
under the braid is needed. -/
theorem double_positive_sum {ι : Type*} (I : Finset ι)
    (π : ι → Fin (m+1) ↪ ℕ) (D : ι → Set (Fin (m+1)))
    (σ : Perm (Fin (m+1))) (τ : ι → Perm (Fin (m+1)))
    (u v w : List (Fin m)) (i : Fin m)
    (bound : ∀ h ∈ I, requiresCrossings k (D h) σ (τ h) ((u ++ v).length + w.length))
    (moves : (Moves k x (u ++ i :: i :: v,w) ∧ y = (u ++ i :: v,w)) ∨
      (Moves k x (w,u ++ i :: i :: v) ∧ y = (w,u ++ i :: v))) :
    ∑ h ∈ I, (joinedChoices (π h) k (D h) σ (τ h) x.1 x.2 2).card =
      ∑ h ∈ I, (joinedChoices (π h) k (D h) σ (τ h) y.1 y.2 1).card := by
  refine Finset.sum_congr rfl fun h hh => ?_
  rcases moves with ⟨e,rfl⟩ | ⟨e,rfl⟩
  · exact (e.card _ _ _ _ _).trans (double_positive_left _ _ _ _ _ u v w i (bound h hh))
  · exact (e.card _ _ _ _ _).trans (double_positive_right _ _ _ _ _ u v w i
      (by rw [Nat.add_comm]; exact bound h hh))

end SymFun.HookRibbon.Words.TourHecke
