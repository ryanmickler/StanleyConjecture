import StanleyConj.HookRibbonTourRewrites

/-!
# Exposing consecutive equal swaps

We prove the single-grid reduction of `mixed_hook_tours.md` at
`6a9e64d`, §6, Theorem 7, by induction on the length. A prescribed
descent of a reduced word can be reached by moving it past a
disjoint first letter or reversing a decreasing triple.
-/

namespace SymFun.HookRibbon.Words.TourHecke

open Equiv Equiv.Perm

variable {m : ℕ} {i j : Fin m} {u v w : List (Fin m)} {σ : Perm (Fin (m+1))}

/-- The suffix of a reduced word is reduced, and the first
comparison exchanges two letters inverted in the full output. -/
theorem reduced_tail (h : IsReducedWord (i :: w)) :
    IsReducedWord w ∧ descends (wordPerm (i :: w)) i := by
  have le := (attains_wordPerm w).inv_le
  have e := inv_adj_ite (wordPerm w) i
  simp only [IsReducedWord,wordPerm_cons,List.length_cons] at h
  have ne := ((wordPerm w)⁻¹).injective.ne (show i.castSucc ≠ i.succ by simp [Fin.ext_iff])
  have lt : (wordPerm w)⁻¹ i.castSucc < (wordPerm w)⁻¹ i.succ := by
    by_contra bad
    have d : descends (wordPerm w) i := lt_of_le_of_ne (le_of_not_gt bad) ne.symm
    rw [ite_eq_left d,ite_eq_left d] at e
    omega
  constructor
  · unfold IsReducedWord
    have e' := inv_adj_mul_of_lt lt
    omega
  · simpa only [descends,wordPerm_cons,mul_inv_rev,adj,swap_inv,mul_apply,
      swap_apply_left,swap_apply_right] using lt

/-- When the two descents overlap on three names, undoing one
leaves the other, and undoing both leaves the first one again.
We give both orders at once. -/
theorem adjacent_descents (hi : descends σ i) (hj : descends σ j)
    (e : i.succ = j.castSucc) :
    (descends (adj i * σ) j ∧ descends (adj j * (adj i * σ)) i) ∧
    (descends (adj j * σ) i ∧ descends (adj i * (adj j * σ)) j) := by
  have l₁ : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
  have l₂ : i.succ ≠ j.succ := by rw [e]; simp [Fin.ext_iff]
  have l₃ : i.castSucc ≠ j.succ := by
    have := congrArg Fin.val e
    simp [Fin.ext_iff] at this ⊢
    omega
  simp only [descends,adj,mul_inv_rev,swap_inv,mul_apply,← e,
    swap_apply_left,swap_apply_right,swap_apply_of_ne_of_ne l₁ l₃,
    swap_apply_of_ne_of_ne l₃.symm l₂.symm] at hi hj ⊢
  exact ⟨⟨hj.trans hi,hj⟩,hj.trans hi,hi⟩

/-- A descent on a disjoint pair of positions remains after
undoing the first comparison. -/
theorem disjoint_descent (hj : descends σ j)
    (h : i.val+1 < j.val ∨ j.val+1 < i.val) :
    descends (adj i * σ) j := by
  have e (x : Fin (m+1)) (hx : x = j.castSucc ∨ x = j.succ) :
      swap i.castSucc i.succ x = x := by
    rcases hx with rfl | rfl <;> apply swap_apply_of_ne_of_ne <;>
      simp [Fin.ext_iff] <;> omega
  simp only [descends,mul_inv_rev,adj,swap_inv,mul_apply,e _ (.inl rfl),e _ (.inr rfl)]
  exact hj

/-- A pair of distinct descents can be removed in either order.
For adjacent letters a third removal is then possible. -/
theorem two_descents (hi : descends σ i) (hj : descends σ j) (ne : i ≠ j) :
    descends (adj i * σ) j ∧
      ((i.succ = j.castSucc ∨ j.succ = i.castSucc) → descends (adj j * (adj i * σ)) i) := by
  by_cases e : i.succ = j.castSucc
  · exact ⟨(adjacent_descents hi hj e).1.1,fun _ => (adjacent_descents hi hj e).1.2⟩
  by_cases r : j.succ = i.castSucc
  · exact ⟨(adjacent_descents hj hi r).2.1,fun _ => (adjacent_descents hj hi r).2.2⟩
  refine ⟨disjoint_descent hj ?_,fun h => (h.elim e r).elim⟩
  simp only [ne_eq,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at e r ne
  omega
/-- **Rewriting a reduced word with a specified first letter.**
If the output inverts two consecutive names, a sequence of
commutations and braids puts their comparison first. -/
theorem front_of_descent (red : IsReducedWord w) (hd : descends (wordPerm w) j) :
    ∃ v, Rewrites w (j :: v) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w j with
  | h n ih =>
    cases w with
    | nil =>
      have h : j.succ < j.castSucc := hd
      simp [Fin.lt_def] at h
    | cons i w =>
      rw [List.length_cons] at hn
      by_cases ne : i = j
      · subst i
        exact ⟨w,.refl _⟩
      obtain ⟨tail,hi⟩ := reduced_tail red
      have h := two_descents hi hd ne
      rw [wordPerm_cons,adj_mul_adj_mul] at h
      obtain ⟨v,e⟩ := ih w.length (by omega) tail h.1 rfl
      have first := Rewrites.cons i e
      by_cases adjac : i.succ = j.castSucc ∨ j.succ = i.castSucc
      · have red' : IsReducedWord (j :: v) := by
          unfold IsReducedWord
          rw [← e.data.1,← e.data.2]
          exact tail
        have last := h.2 adjac
        rw [e.data.2,wordPerm_cons,adj_mul_adj_mul] at last
        have len := e.data.1
        rw [List.length_cons] at len
        obtain ⟨u,f⟩ := ih v.length (by omega) (reduced_tail red').1 last rfl
        refine ⟨i :: j :: u,first.trans ((Rewrites.cons i (.cons j f)).trans ?_)⟩
        rcases adjac with a | a
        · exact .braid i j u a
        · exact (Rewrites.braid j i u a).symm
      · have sep : i.val+1 < j.val ∨ j.val+1 < i.val := by
          simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at adjac
          omega
        refine ⟨i :: v,first.trans ?_⟩
        rcases sep with a | a
        · exact .commute i j v a
        · exact (Rewrites.commute j i v a).symm

/-- **Exposing a double swap in a nonreduced grid.** Rewrite the
suffix if it is nonreduced. Otherwise the initial step removes an
inversion of that suffix and can be made its first comparison. -/
theorem double_of_not_reduced (h : ¬ IsReducedWord w) :
    ∃ u i v, Rewrites w (u ++ i :: i :: v) := by
  induction w with
  | nil => exact (h inv_one).elim
  | cons i w ih =>
    by_cases red : IsReducedWord w
    · have d : descends (wordPerm w) i := by
        by_contra no
        have e := inv_adj_ite (wordPerm w) i
        rw [ite_eq_right no,ite_eq_right no] at e
        apply h
        unfold IsReducedWord at *
        rw [wordPerm_cons,List.length_cons,← red]
        simpa using e
      obtain ⟨v,e⟩ := front_of_descent red d
      exact ⟨[],i,v,.cons i e⟩
    · obtain ⟨u,j,v,e⟩ := ih red
      exact ⟨i :: u,j,v,.cons i e⟩

/-- Two reduced words for the same output give the same operator
by a sequence of single-grid rewrites. -/
theorem rewrites_of_reduced (hu : IsReducedWord u) (hv : IsReducedWord v)
    (he : wordPerm u = wordPerm v) : Rewrites u v := by
  induction v generalizing u with
  | nil =>
    have l : u.length = 0 := by
      rw [← hu,he]
      exact inv_one
    rw [List.length_eq_zero_iff.mp l]
    exact .refl _
  | cons i v ih =>
    obtain ⟨red,d⟩ := reduced_tail hv
    rw [← he] at d
    obtain ⟨w,e⟩ := front_of_descent hu d
    have h : IsReducedWord (i :: w) := by
      unfold IsReducedWord
      rw [← e.data.1,← e.data.2]
      exact hu
    rw [e.data.2,wordPerm_cons,wordPerm_cons] at he
    exact e.trans (.cons i (ih (reduced_tail h).1 red (mul_left_cancel he)))

end SymFun.HookRibbon.Words.TourHecke
