import StanleyConj.HookRibbonTourMinimum

/-!
# The reduction for a joined word of nonminimal length

For Theorem 7 of `mixed_hook_tours.md` at `6a9e64d`, §6, we use the
first internal descent of the second grid if one exists. Moving that
comparison to the first grid shortens the second. The reduced case
without an internal descent has minimum total length by
`minimum_of_interleaving`. Thus every nonminimal joined word can
expose a double swap, even if its two parts are separately reduced.
-/

namespace SymFun.HookRibbon.Words.TourHecke

open Equiv Finset

variable {m k : ℕ} {D : Set (Fin (m+1))} {u v : List (Fin m)}

/-- A double comparison in one of the two words can be exposed by
the moves that preserve every positive count. The shorter word is
obtained by keeping just one of the two equal comparisons. -/
def Exposes (k : ℕ) (x y : Grids m) :=
  ∃ (r s t : List (Fin m)) (i : Fin m),
    (Moves k x (r ++ i :: i :: s,t) ∧ y = (r ++ i :: s,t)) ∨
    (Moves k x (t,r ++ i :: i :: s) ∧ y = (t,r ++ i :: s))

/-- Each move preserves the combined number of available comparisons. -/
theorem Moves.length_eq {x y : Grids m} (h : Moves k x y) :
    x.1.length + x.2.length = y.1.length + y.2.length := by
  induction h with
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | shift => simp; omega
  | _ => simp

/-- A sequence of preliminary moves may be included in the reduction. -/
theorem Exposes.prepend {x y w : Grids m} (h : Exposes k y w) (e : Moves k x y) :
    Exposes k x w := by
  obtain ⟨r,s,t,i,alt⟩ := h
  refine ⟨r,s,t,i,?_⟩
  exact alt.imp (fun a => ⟨e.trans a.1,a.2⟩) (fun a => ⟨e.trans a.1,a.2⟩)

/-- **Exposing the double comparison.** If the full word does not
minimize length for its own output and halves, commutations, braids
and internal moves across the join expose two equal consecutive
comparisons. The construction is independent of all target labels. -/
theorem expose_double (hu : HasBlocks k D (wordPerm u))
    (bad : ¬ requiresCrossings k D 1 (wordPerm u * wordPerm v) (u.length + v.length)) :
    ∃ y, Exposes k (u,v) y := by
  induction hn : v.length using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    by_cases l : IsReducedWord u
    case neg =>
      obtain ⟨r,i,s,e⟩ := double_of_not_reduced l
      exact ⟨(r ++ i :: s,v),r,s,v,i,.inl ⟨(e.grids k [] v).1,rfl⟩⟩
    by_cases r : IsReducedWord v
    case neg =>
      obtain ⟨a,i,b,e⟩ := double_of_not_reduced r
      exact ⟨(u,a ++ i :: b),a,b,u,i,.inr ⟨(e.grids k [] u).2,rfl⟩⟩
    have descent : ∃ i : Fin m, i.val+1 ≠ k ∧ descends (wordPerm v) i := by
      by_contra no
      exact bad (minimum_of_interleaving l r hu (fun i hi hd => no ⟨i,hi,hd⟩))
    obtain ⟨i,hi,hd⟩ := descent
    obtain ⟨w,e⟩ := front_of_descent r hd
    have left : wordPerm (u ++ [i]) = wordPerm u * adj i := by
      simp [wordPerm,step]
    have blocks : HasBlocks k D (wordPerm (u ++ [i])) := by
      rw [left,internal_blocks k D _ i hi]
      exact hu
    have move : Moves k (u,v) (u ++ [i],w) :=
      (e.grids k [] u).2.trans (Moves.shift u w i hi).symm
    have len : (u ++ [i]).length + w.length = u.length + v.length := move.length_eq.symm
    have shorter : w.length < n := by
      have eq := e.data.1
      rw [List.length_cons] at eq
      omega
    have bad' : ¬ requiresCrossings k D 1 (wordPerm (u ++ [i]) * wordPerm w)
        ((u ++ [i]).length + w.length) := by
      rw [left,mul_assoc,← wordPerm_cons,← e.data.2,len]
      exact bad
    obtain ⟨y,hy⟩ := ih w.length shorter blocks bad' rfl
    exact ⟨y,hy.prepend move⟩

/-- **Two omissions reduce to one for all targets simultaneously.**
Suppose the full joined word has nonminimal length for its own output
and block data. Each target requires all but at most two crossings for
its own final permutation and halves. One shortened word then counts
the positive pairs by single positive omissions, allowing a different
priority order for each target. No bound on the length is imposed. -/
theorem nonminimal_double_positive {ι : Type*} (I : Finset ι)
    (π : ι → Fin (m+1) ↪ ℕ) (B : ι → Set (Fin (m+1))) (τ : ι → Perm (Fin (m+1)))
    (hu : HasBlocks k D (wordPerm u))
    (bad : ¬ requiresCrossings k D 1 (wordPerm u * wordPerm v) (u.length + v.length))
    (bound : ∀ h ∈ I, requiresCrossings k (B h) 1 (τ h) (u.length + v.length - 2)) :
    ∃ y : Grids m, y.1.length + y.2.length + 1 = u.length + v.length ∧
      ∑ h ∈ I, (joinedChoices (π h) k (B h) 1 (τ h) u v 2).card =
      ∑ h ∈ I, (joinedChoices (π h) k (B h) 1 (τ h) y.1 y.2 1).card := by
  obtain ⟨y,r,s,t,i,moves⟩ := expose_double hu bad
  have len : (r ++ s).length + t.length = u.length + v.length - 2 ∧
      y.1.length + y.2.length + 1 = u.length + v.length := by
    rcases moves with ⟨e,rfl⟩ | ⟨e,rfl⟩ <;> have h := e.length_eq <;>
      simp only [List.length_append,List.length_cons] at h ⊢ <;> omega
  refine ⟨y,len.2,double_positive_sum (x := (u,v)) (y := y) (k := k) I π B 1 τ r s t i ?_ moves⟩
  rw [len.1]
  exact bound

end SymFun.HookRibbon.Words.TourHecke
