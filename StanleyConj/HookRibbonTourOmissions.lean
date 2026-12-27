import StanleyConj.HookRibbonTourHecke
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Counting positive subwords by their number of omissions

In the comparison of one grid in `mixed_hook_tours.md` at `6a9e64d`,
§6, keep the input priorities fixed and allow the rest of the diagram
to depend on the output. The resulting polynomial counts flagged
words with positive comparisons at every omitted crossing. Extracting
degree two in the Hecke quadratic relation replaces the local
double swap by a shorter word and a single-omission contribution.
-/

namespace SymFun.HookRibbon.Words.TourHecke

open Equiv Finset Polynomial

variable {m : ℕ} {K : Type*} [CommSemiring K]

/-- Evaluate the word from left to right, paying `z` for each omitted
comparison. The function `f` evaluates the state at the end. -/
def word (π : Fin (m+1) ↪ ℕ) (z : K) (f : Perm (Fin (m+1)) → K) :
    List (Fin m) → Perm (Fin (m+1)) → K
  | [] => f
  | i :: w => op π z i.castSucc i.succ (word π z f w)

variable (π : Fin (m+1) ↪ ℕ) (z : K) (f g : Perm (Fin (m+1)) → K)
  (u v : List (Fin m)) (σ : Perm (Fin (m+1))) (i : Fin m)

/-- The suffix of a concatenation supplies the output function for
the prefix. In particular a word move may occur at any depth. -/
theorem word_append : word π z f (u ++ v) = word π z (word π z f v) u := by
  induction u with
  | nil => rfl
  | cons j w ih => rw [List.cons_append,word,word,ih]

/-- The contribution is linear in the function evaluating the output. -/
theorem word_linear :
    word π z (fun τ => f τ + z * g τ) u σ = word π z f u σ + z * word π z g u σ := by
  induction u generalizing σ with
  | nil => rfl
  | cons j w ih =>
    simp only [word,op,ih]
    split <;> ring

/-- Two consecutive equal swaps may be removed or replaced by a single
swap together with one extra factor of the omission variable. -/
theorem word_double :
    word π z f (u ++ i :: i :: v) σ =
      word π z f (u ++ v) σ + z * word π z f (u ++ i :: v) σ := by
  have h : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
  have e : word π z f (i :: i :: v) =
      fun τ => word π z f v τ + z * word π z f (i :: v) τ := by
    funext τ
    exact quadratic π z (word π z f v) τ h
  rw [word_append,word_append π z f u v,word_append π z f u (i :: v),e,word_linear]

/-- The flagged subwords for which every omitted step compares the two
names in increasing priority order. The initial state need not be the
identity. Distinct sets of omissions give distinct flagged words. -/
def positive (π : Fin (m+1) ↪ ℕ) :
    List (Fin m) → Perm (Fin (m+1)) → Finset (List (Fin m × Bool))
  | [], _ => {[]}
  | i :: w, τ =>
    (positive π w (τ * adj i)).image (List.cons (i,true)) ∪
      if π (τ i.castSucc) < π (τ i.succ) then
        (positive π w τ).image (List.cons (i,false))
      else ∅

/-- Each flagged word counted by `positive` is a flagging of the
original comparisons, in exactly their original order. -/
theorem positive_word {L : List (Fin m × Bool)} (h : L ∈ positive π u σ) :
    L.map Prod.fst = u := by
  induction u generalizing σ L with
  | nil => simp [positive] at h; simp [h]
  | cons j w ih =>
    rw [positive,mem_union] at h
    rcases h with h | h
    · obtain ⟨B,hb,rfl⟩ := mem_image.mp h
      simp [ih _ hb]
    · split at h
      · obtain ⟨B,hb,rfl⟩ := mem_image.mp h
        simp [ih _ hb]
      · simp at h

/-- **Subword interpretation of the operators.** The exponent is the
number of omitted letters. The final permutation uses the same `out`
and `flags` conventions as the connectivity proof. -/
theorem word_sum :
    word π z f u σ =
      ∑ L ∈ positive π u σ, z ^ (u.length - flags L) * f (σ * out L) := by
  induction u generalizing σ with
  | nil => simp [word,positive]
  | cons j w ih =>
    rw [word,op,positive,sum_union]
    · rw [sum_image (by intro x _ y _ h; exact (List.cons.inj h).2)]
      have hstep (B : List (Fin m × Bool)) :
          (j :: w).length - flags ((j,true) :: B) = w.length - flags B := by
        simp
      simp only [hstep,out_cons,step,ite_true,← mul_assoc,adj,ih]
      split
      · rw [sum_image (by intro x _ y _ h; exact (List.cons.inj h).2),mul_sum]
        apply congrArg (_ + ·)
        refine sum_congr rfl fun L hL => ?_
        have le : flags L ≤ w.length := by
          have e := congrArg List.length (positive_word π w σ hL)
          rw [List.length_map] at e
          rw [← e]
          exact List.countP_le_length
        have d : w.length + 1 - flags L = (w.length - flags L) + 1 := by omega
        simp [d,step,pow_succ',mul_assoc]
      · simp
    · rw [disjoint_left]
      intro L hl hr
      obtain ⟨B,_,rfl⟩ := mem_image.mp hl
      split at hr <;> simp at hr

end SymFun.HookRibbon.Words.TourHecke
