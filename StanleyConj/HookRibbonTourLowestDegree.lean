import StanleyConj.HookRibbonTourNormalForm

/-!
# The lowest degrees after exposing a double comparison

For the one-line case of `mixed_hook_tours.md` at `6a9e64d`, §6,
Theorem 7, we compare degree one as well as degree two. A target
requiring at least all but one crossing has a positive single
omission precisely when the shortened word realizes that target
with no omissions. This selects a comparison of the original word
before any commutations or braids.
-/

namespace SymFun.HookRibbon.Words.TourHecke

open Equiv Finset Polynomial

variable {m k : ℕ} {x y : Grids m} {u v : List (Fin m)}
  {D : Set (Fin (m+1))} {σ τ : Perm (Fin (m+1))} {π : Fin (m+1) ↪ ℕ}

/-- At degree zero every letter acts by its adjacent permutation. -/
theorem word_zero (f : Perm (Fin (m+1)) → ℕ[X]) :
    (word π X f u σ).coeff 0 = (f (σ * wordPerm u)).coeff 0 := by
  induction u generalizing σ with
  | nil => simp [word]
  | cons i w ih =>
    rw [word,op,coeff_add,ih]
    split <;> simp [adj,mul_assoc]

open scoped Classical in
/-- The zero-omission count is the indicator of the full output
and the set of names in the first block. -/
theorem zero_count :
    (joinedChoices π k D 1 τ u v 0).card =
      if HasBlocks k D (wordPerm u) ∧ wordPerm u * wordPerm v = τ then 1 else 0 := by
  rw [← coeff_joinedEnumerator]
  unfold joinedEnumerator joined
  rw [word_zero,one_mul]
  unfold select
  split
  next h =>
    rw [word_zero]
    by_cases e : wordPerm u * wordPerm v = τ <;> simp [e,h]
  next h => simp [h]

/-- There is no positive single omission when the target requires
at least the entire length. This also covers an unattainable target. -/
theorem single_zero (h : requiresCrossings k D 1 τ (u.length + v.length)) :
    (joinedEnumerator π k D 1 τ u v).coeff 1 = 0 := by
  classical
  rw [coeff_joinedEnumerator,card_eq_zero]
  apply eq_empty_of_forall_notMem
  rintro ⟨L,R⟩ m
  obtain ⟨hp,hb,he,hs⟩ := mem_filter.mp m
  obtain ⟨hL,hR⟩ := mem_sigma.mp hp
  have le₁ : flags L ≤ u.length := by
    rw [← show L.length = u.length by simpa using congrArg List.length (positive_word π u 1 hL)]
    exact List.countP_le_length
  have le₂ : flags R ≤ v.length := by
    rw [← show R.length = v.length by
      simpa using congrArg List.length (positive_word π v (1 * out L) hR)]
    exact List.countP_le_length
  have := h L R hb he
  change u.length - flags L + (v.length - flags R) = 1 at hs
  omega

/-- Replacing the consecutive equal comparisons by one comparison
reduces the total length by exactly one. -/
theorem Exposes.length_eq (e : Exposes k x y) :
    y.1.length + y.2.length + 1 = x.1.length + x.2.length := by
  obtain ⟨r,s,t,i,h⟩ := e
  rcases h with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> have len := a.length_eq <;>
    simp only [List.length_append,List.length_cons] at len ⊢ <;> omega

/-- **Degree one of the double swap identity.** A positive single
omission of the original word is counted by degree zero in the
shortened word, provided each target requires all but at most one
of the original comparisons. -/
theorem Exposes.single (e : Exposes k x y)
    (h : requiresCrossings k D 1 τ (x.1.length + x.2.length - 1)) :
    (joinedChoices π k D 1 τ x.1 x.2 1).card = (joinedChoices π k D 1 τ y.1 y.2 0).card := by
  obtain ⟨r,s,t,i,alt⟩ := e
  rcases alt with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · have len := a.length_eq
    have b : requiresCrossings k D 1 τ ((r ++ s).length + t.length) := by
      intro L R hl he
      have := h L R hl he
      simp only [List.length_append,List.length_cons] at len ⊢
      omega
    have z := single_zero (π := π) b
    rw [a.card,← coeff_joinedEnumerator,← coeff_joinedEnumerator]
    unfold joinedEnumerator at z ⊢
    change (joined π X k D _ (r ++ i :: i :: s) t 1).coeff 1 = _
    rw [joined_double_left,coeff_add,z,zero_add,coeff_X_mul _ 0]
  · have len := a.length_eq
    have b : requiresCrossings k D 1 τ (t.length + (r ++ s).length) := by
      intro L R hl he
      have := h L R hl he
      simp only [List.length_append,List.length_cons] at len ⊢
      omega
    have z := single_zero (π := π) b
    rw [a.card,← coeff_joinedEnumerator,← coeff_joinedEnumerator]
    unfold joinedEnumerator at z ⊢
    change (joined π X k D _ t (r ++ i :: i :: s) 1).coeff 1 = _
    rw [joined_double_right,coeff_add,z,zero_add,coeff_X_mul _ 0]

/-- The degree-two reduction applies to the same shortened word as
the degree-one reduction, for each target individually. -/
theorem Exposes.pair (e : Exposes k x y)
    (h : requiresCrossings k D 1 τ (x.1.length + x.2.length - 2)) :
    (joinedChoices π k D 1 τ x.1 x.2 2).card = (joinedChoices π k D 1 τ y.1 y.2 1).card := by
  obtain ⟨r,s,t,i,alt⟩ := e
  rcases alt with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · refine (a.card _ _ _ _ _).trans (double_positive_left _ _ _ _ _ r s t i ?_)
    have len := a.length_eq
    simp only [List.length_append,List.length_cons] at len ⊢
    rw [← show x.1.length + x.2.length - 2 = r.length+s.length+t.length by omega]
    exact h
  · refine (a.card _ _ _ _ _).trans (double_positive_right _ _ _ _ _ r s t i ?_)
    have len := a.length_eq
    simp only [List.length_append,List.length_cons] at len ⊢
    rw [← show x.1.length + x.2.length - 2 = t.length+(r.length+s.length) by omega]
    exact h

end SymFun.HookRibbon.Words.TourHecke
