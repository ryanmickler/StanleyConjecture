import StanleyConj.HookRibbonTourOmissions

/-!
# Counting two positive omissions after a double swap

This proves the word identities needed in `mixed_hook_tours.md` at
`6a9e64d`, §6, Theorem 7, for a fixed output of a line and fixed
priorities. We give the count before summing over compatible outputs.
Each target may use its own order of visits. Whenever a target requires
at least the full length minus two crossings, the Hecke relation reduces
its double-positive count to the count for a single omission.
-/

namespace SymFun.HookRibbon.Words.TourHecke

open Equiv Finset Polynomial

variable {m : ℕ} (π : Fin (m+1) ↪ ℕ) (σ τ : Perm (Fin (m+1)))
  (u v : List (Fin m)) (i j : Fin m) (n : ℕ)

/-- Positive flaggings with exactly `n` omitted comparisons and final
state `τ`, starting in state `σ`. -/
def choices (π : Fin (m+1) ↪ ℕ) (σ τ : Perm (Fin (m+1))) (w : List (Fin m)) (n : ℕ) :=
  (positive π w σ).filter (fun L => w.length - flags L = n ∧ σ * out L = τ)

/-- Evaluate the comparison word, retaining just the specified output. -/
noncomputable def enumerator (π : Fin (m+1) ↪ ℕ) (σ τ : Perm (Fin (m+1))) (w : List (Fin m)) : ℕ[X] :=
  word π X (fun ρ => if ρ = τ then 1 else 0) w σ

/-- The coefficient of degree `n` counts the actual sets of omissions.
Equal outputs of different choices contribute separately. -/
theorem coeff_enumerator :
    (enumerator π σ τ u).coeff n = (choices π σ τ u n).card := by
  unfold enumerator choices
  rw [word_sum,finsetSum_coeff,Finset.card_filter]
  refine sum_congr rfl fun L _ => ?_
  by_cases h : σ * out L = τ
  · simp [h,coeff_X_pow,eq_comm]
  · simp [h]

variable {K : Type*} [CommSemiring K] (z : K) (f : Perm (Fin (m+1)) → K)

/-- A braid preserves the whole operator, even if the output
function checks a condition on the intermediate blocks. -/
theorem word_braid (h : i.succ = j.castSucc) :
    word π z f (u ++ i :: j :: i :: v) = word π z f (u ++ j :: i :: j :: v) := by
  have hi : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
  have hj : i.succ ≠ j.succ := by rw [h]; simp [Fin.ext_iff]
  have hk : i.castSucc ≠ j.succ := by
    have e := congrArg Fin.val h
    simp [Fin.ext_iff] at e ⊢
    omega
  rw [word_append,word_append π z f u (j :: i :: j :: v)]
  have e :
      word π z f (i :: j :: i :: v) = word π z f (j :: i :: j :: v) := by
    funext ρ
    simp only [word,← h]
    exact braid π z _ ρ hi hk hj
  rw [e]

/-- Disjoint comparisons can be commuted anywhere in a word. -/
theorem word_commute (h : i.val + 1 < j.val) :
    word π z f (u ++ i :: j :: v) = word π z f (u ++ j :: i :: v) := by
  rw [word_append,word_append π z f u (j :: i :: v)]
  have e :
      word π z f (i :: j :: v) = word π z f (j :: i :: v) := by
    funext ρ
    simp only [word]
    apply commute <;> simp only [ne_eq,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] <;> omega
  rw [e]

/-- A braid inside the word preserves the number of positive choices
for every output and every degree. -/
theorem choices_braid (h : i.succ = j.castSucc) :
    (choices π σ τ (u ++ i :: j :: i :: v) n).card =
      (choices π σ τ (u ++ j :: i :: j :: v) n).card := by
  rw [← coeff_enumerator,← coeff_enumerator]
  unfold enumerator
  rw [word_braid π u v i j _ _ h]

/-- Commuting disjoint adjacent comparisons preserves all positive
choice counts, even when the prefix and suffix are prescribed. -/
theorem choices_commute (h : i.val + 1 < j.val) :
    (choices π σ τ (u ++ i :: j :: v) n).card =
      (choices π σ τ (u ++ j :: i :: v) n).card := by
  rw [← coeff_enumerator,← coeff_enumerator]
  unfold enumerator
  rw [word_commute π u v i j _ _ h]

/-- For a double swap the contribution at degree `n+1` is the sum
of the same degree after deleting both copies and degree `n` after
deleting only one. This identity does not need reducedness. -/
theorem choices_double :
    (choices π σ τ (u ++ i :: i :: v) (n+1)).card =
      (choices π σ τ (u ++ v) (n+1)).card + (choices π σ τ (u ++ i :: v) n).card := by
  simp only [← coeff_enumerator,enumerator,word_double,coeff_add,coeff_X_mul]

/-- **Reduction of the two-omission count.** If the target requires
at least `u.length + v.length` crossings, its positive two-omission
count in `u i i v` equals its positive one-omission count in `u i v`.
The minimum-length condition applies only to the chosen target. -/
theorem double_positive_eq_single
    (bound : ∀ L : List (Fin m × Bool), σ * out L = τ → (u ++ v).length ≤ flags L) :
    (choices π σ τ (u ++ i :: i :: v) 2).card =
      (choices π σ τ (u ++ i :: v) 1).card := by
  have h : choices π σ τ (u ++ v) 2 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro L hL
    obtain ⟨-,e,he⟩ := mem_filter.mp hL
    have := bound L he
    omega
  rw [choices_double π σ τ u v i 1,h,card_empty,zero_add]

end SymFun.HookRibbon.Words.TourHecke
