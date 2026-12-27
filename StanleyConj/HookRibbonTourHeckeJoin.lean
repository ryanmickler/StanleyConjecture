import StanleyConj.HookRibbonTourDoubleSwap
import StanleyConj.HookRibbonConnectedBlocks

/-!
# Positive omission counts with a prescribed set at the join

The word of one line in `mixed_hook_tours.md` at `6a9e64d`, Theorem 7,
§6, has two parts. Its target specifies both a final permutation and
the set of names in each half at the join. We insert that condition
between the two operator products. Moving a comparison within a half
across the join leaves the polynomial unchanged. A double swap in
either grid satisfies the same recurrence as in a single word.
-/

noncomputable section

namespace SymFun.HookRibbon.Words.TourHecke

open Equiv Finset Polynomial

variable {m : ℕ} {K : Type*} [CommSemiring K]
  (π : Fin (m+1) ↪ ℕ) (z : K) (k : ℕ) (D : Set (Fin (m+1)))
  (f g : Perm (Fin (m+1)) → K) (u v w : List (Fin m)) (σ τ : Perm (Fin (m+1))) (i : Fin m)

open scoped Classical in
/-- Keep precisely the states in which the letters in the first `k`
positions form the prescribed set `D`. -/
def select (k : ℕ) (D : Set (Fin (m+1))) (f : Perm (Fin (m+1)) → K)
    (σ : Perm (Fin (m+1))) := if HasBlocks k D σ then f σ else 0

/-- Count positive choices on two consecutive words subject to the
intermediate block condition. The final function may select a target
or give the weight of a further word. -/
def joined (π : Fin (m+1) ↪ ℕ) (z : K) (k : ℕ) (D : Set (Fin (m+1)))
    (f : Perm (Fin (m+1)) → K) (u v : List (Fin m)) (σ : Perm (Fin (m+1))) :=
  word π z (select k D (word π z f v)) u σ

/-- An internal adjacent transposition preserves the prescribed blocks
in both directions. -/
theorem internal_blocks (hi : i.val + 1 ≠ k) :
    HasBlocks k D (σ * adj i) ↔ HasBlocks k D σ := by
  have eq (x : Fin (m+1)) : (adj i x).val < k ↔ x.val < k := by
    rw [adj_val]
    split_ifs <;> omega
  constructor
  · intro h x
    simpa only [Perm.mul_apply,adj_adj,eq] using h (adj i x)
  · intro h x
    rw [Perm.mul_apply,h,eq]

/-- **Moving the join.** A comparison within either half may be made
on either side of the intermediate block test. -/
theorem move_join (hi : i.val + 1 ≠ k) :
    joined π z k D f (u ++ [i]) v σ = joined π z k D f u (i :: v) σ := by
  unfold joined
  rw [word_append]
  have e (g : Perm (Fin (m+1)) → K) :
      word π z (select k D g) [i] = select k D (word π z g [i]) := by
    funext ρ
    have hb := internal_blocks k D ρ i hi
    unfold adj at hb
    by_cases h : HasBlocks k D ρ
    · simp [word,op,select,h,hb.mpr h]
    · have no := mt hb.mp h
      simp [word,op,select,h,no]
  rw [e]
  rfl

/-- Two equal comparisons in the first word obey the Hecke quadratic
relation with the second word and the prescribed halves fixed. -/
theorem joined_double_left :
    joined π z k D f (u ++ i :: i :: v) w σ =
      joined π z k D f (u ++ v) w σ + z * joined π z k D f (u ++ i :: v) w σ :=
  word_double π z _ u v σ i

/-- Two equal comparisons in the second word obey the same relation
after applying the first word and the block test. -/
theorem joined_double_right :
    joined π z k D f w (u ++ i :: i :: v) σ =
      joined π z k D f w (u ++ v) σ + z * joined π z k D f w (u ++ i :: v) σ := by
  unfold joined
  rw [← word_linear]
  have e : select k D (word π z f (u ++ i :: i :: v)) =
      fun ρ => select k D (word π z f (u ++ v)) ρ +
        z * select k D (word π z f (u ++ i :: v)) ρ := by
    funext ρ
    simp only [select,word_double]
    split <;> simp
  rw [e]

/-- The two-word enumeration at a fixed final permutation, including
the intermediate test on the halves. -/
def joinedEnumerator (π : Fin (m+1) ↪ ℕ) (k : ℕ) (D : Set (Fin (m+1)))
    (σ τ : Perm (Fin (m+1))) (u v : List (Fin m)) : ℕ[X] :=
  joined π X k D (fun ρ => if ρ = τ then 1 else 0) u v σ

end SymFun.HookRibbon.Words.TourHecke
