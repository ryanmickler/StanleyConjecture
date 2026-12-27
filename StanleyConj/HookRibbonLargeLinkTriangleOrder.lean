import StanleyConj.HookRibbonLargeLinkTrianglePairs

/-!
# The order of the two triangle switches

For the disconnected case of GPT Astra 6.3, *Integral mixed differences
for every hook by a shelling of the circular complex*,
`mixed_hook_tours.md` at `6a9e64d`, §6 (unpublished), the two halves
after a single switch force its orientation. The other switch
leaves both paths unchanged. Consequently each positive comparison
is read on a directed pair in the original chord order.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Boundary Equiv

variable {V : Finset ℕ} {X Y : ℕ → ℕ} {q : Pattern} {u : Letter}

/-- The half of each input at the join agrees with the prescribed
half of its new partner, after just this omission. -/
def Letter.Halves (u : Letter) (X Y : ℕ → ℕ) :=
  ∀ i ∈ u.pair, X (u.cut i) < Y (u.cut i) ↔ X i < Y (u.flip i)

/-- A disjoint omission leaves both paths of the other switch
unchanged at the join and the exit. -/
theorem Pattern.Legal.halves (h : q.Legal V X Y) (sep : Disjoint q.first.pair q.second.pair) :
    q.first.Halves X Y ∧ q.second.Halves X Y := by
  have sub {v : Letter} (a : v.Allowed V X Y) : v.pair ⊆ V :=
    insert_subset a.left (singleton_subset_iff.mpr a.right)
  constructor
  · intro i hi
    have flip : q.first.flip i ∈ q.first.pair := by
      rw [Letter.flip,swap_apply_def]
      split_ifs
      · exact mem_insert_of_mem (mem_singleton_self _)
      · exact mem_insert_self _ _
      · exact hi
    have cut : q.first.cut i ∈ q.first.pair := by
      rw [Letter.cut]
      split
      · exact flip
      · exact hi
    have e := h.blocks _ (sub h.left hi)
    rw [Pattern.middle,Pattern.act,Letter.away_cut (disjoint_left.mp sep cut),
      Letter.away (disjoint_left.mp sep flip)] at e
    exact e
  · intro i hi
    have e := h.blocks _ (sub h.right hi)
    have n := disjoint_left.mp sep.symm hi
    rw [Pattern.middle,Pattern.act,Letter.away_cut n,Letter.away n] at e
    exact e

/-- The order and the two half requirements orient a disjoint
omission as the positive cyclic sequence X, X, Y, Y. -/
theorem Letter.Halves.quarter (e : u.Halves X Y) (a : u.Allowed V X Y)
    (ne : ∀ i ∈ V, ∀ j ∈ V, X i ≠ Y j) :
    Quarter (X u.lo) (X u.hi) (Y u.lo) (Y u.hi) := by
  have l := e u.lo (mem_insert_self _ _)
  have r := e u.hi (mem_insert_of_mem (mem_singleton_self _))
  simp only [cut,flip,swap_apply_left,swap_apply_right] at l r
  apply quarter_of_join (early := u.early) (ne _ a.left _ a.right) (ne _ a.right _ a.left)
  · by_cases m : u.early
    · simp only [m,ite_true,swap_apply_left,swap_apply_right] at l r
      exact fun h => r.mp (a.before m (l.mpr h))
    · simp only [m] at l r
      exact fun h => r.mp (a.after m (l.mpr h))
  · intro h
    by_cases m : u.early
    · exact a.first (.inl m)
    simp only [m] at l r
    exact a.first (.inr (l.trans ((h.resolve_left m).trans r.symm)))
  · intro h
    by_cases m : u.early
    · simp only [m,ite_true,swap_apply_left,swap_apply_right] at l r
      exact a.last (.inr (r.trans ((h.resolve_left (not_not.mpr m)).symm.trans l.symm)))
    exact a.last (.inl m)

end SymFun.HookRibbon.Circular.Tours.LargeLink
