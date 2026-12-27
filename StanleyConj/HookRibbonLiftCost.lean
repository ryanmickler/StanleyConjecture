import StanleyConj.HookRibbonLiftBlanks

/-!
# Counting both forward lengths by pairs of joined inputs

We implement the pair comparison preceding equation (1) in GPT Astra 6.3,
*A Boolean interval partition of the residual circular complex*,
unpublished `residual_tour.md` at `786eebf`, §1, Lemma 1. The two
directions of each pair are summed separately.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a n : ℕ} {E σ τ : Perm ℕ}

/-- Inversions reindexed by the paths of a second permutation
enumerating the inputs. -/
theorem inversions_pairs (out : ∀ i, i < n → σ i < n) (fix : ∀ i, n ≤ i → E i = i) :
    inversions σ n = ∑ i ∈ range n, ∑ j ∈ range n,
      if E i < E j ∧ σ (E j) < σ (E i) then 1 else 0 := by
  have maps : Set.MapsTo (E.trans σ) (↑(range n) : Set ℕ) (↑(range n) : Set ℕ) :=
    fun _ hi => mem_range.mpr (out _ (slot_lt fix (mem_range.mp hi)))
  have perm := ((range n).finite_toSet.injOn_iff_bijOn_of_mapsTo maps).mp
    (E.trans σ).injective.injOn
  unfold inversions
  rw [← reindex_rows perm (fun z => countGE σ (σ.symm z+1) z)]
  apply sum_congr rfl
  intro i hi
  simp only [trans_apply,symm_apply_apply]
  have bound := out _ (slot_lt fix (mem_range.mp hi))
  let f := fun z => if E i < σ.symm z ∧ z < σ (E i) then 1 else 0
  have small : countGE σ (E i+1) (σ (E i)) = ∑ z ∈ range (σ (E i)), f z := by
    apply sum_congr rfl
    intro z hz
    have := mem_range.mp hz
    unfold f
    split_ifs <;> omega
  have big : (∑ z ∈ range (σ (E i)), f z) = ∑ z ∈ range n, f z := by
    apply sum_subset (range_mono bound.le)
    intro z _ hz
    exact ite_eq_right (fun h => hz (mem_range.mpr h.2))
  rw [small,big,← reindex_rows perm f]
  simp only [f,trans_apply,symm_apply_apply]

/-- Directed contribution to the inversion sum. When `i` is after
`j` at the join, count the ends at which `i` precedes `j`. -/
def directedCost (E σ : Perm ℕ) (i j : ℕ) :=
  (if i < j ∧ σ j < σ i then 1 else 0) +
  (if E i < E j ∧ σ j < σ i then 1 else 0)

/-- The contribution of one unordered pair, evaluated in both orders. -/
def pairCost (E σ : Perm ℕ) (i j : ℕ) := directedCost E σ i j + directedCost E σ j i

/-- The unordered pair cost is symmetric. -/
theorem pairCost_symm (E σ : Perm ℕ) (i j : ℕ) : pairCost E σ i j = pairCost E σ j i :=
  Nat.add_comm _ _

/-- The opposite letter of each joined input meets it at the
complementary position. -/
theorem CutOrders.joined (h : CutOrders p a E σ τ) (i : ℕ) (hi : i < 2*p) :
    σ i + τ (letter p E true i) + 1 = 2*p := by
  apply (h.meet _ hi _).mpr
  have := slot_lt h.outside hi
  simp [letter,turn,this]
  omega

/-- The two inversion counts sum to the total directed cost.
The partner equation ensures both lists permute the frontier. -/
theorem inversion_cost (h : CutOrders p a E σ τ) :
    inversions σ (2*p) + inversions τ (2*p) =
      ∑ i ∈ range (2*p), ∑ j ∈ range (2*p), directedCost E σ i j := by
  have left (i : ℕ) (hi : i < 2*p) : σ i < 2*p := by
    have := h.joined i hi
    omega
  have right (j : ℕ) (hj : j < 2*p) : τ j < 2*p := by
    have lt := input_lt h.outside (show 2*p-1-j < 2*p by omega)
    have := (h.meet _ lt j).mpr (by rw [apply_symm_apply]; omega)
    omega
  rw [inversions_pairs (E := Equiv.refl _) left (fun _ _ => rfl),
    inversions_pairs right (letter_fixed h.outside true)]
  conv => lhs; rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have ei := slot_lt h.outside (mem_range.mp hi)
  have ej := slot_lt h.outside (mem_range.mp hj)
  have rev : letter p E true j < letter p E true i ↔ E i < E j := by
    simp [letter,turn,ei,ej]
    omega
  have := h.joined i (mem_range.mp hi)
  have := h.joined j (mem_range.mp hj)
  have rev' : τ (letter p E true i) < τ (letter p E true j) ↔ σ j < σ i := by omega
  simp only [directedCost,refl_apply,rev,rev']
  rfl

/-- The double sum of the symmetric costs counts both forward
inversion numbers twice. -/
theorem pairCost_sum (h : CutOrders p a E σ τ) :
    (∑ i ∈ range (2*p), ∑ j ∈ range (2*p), pairCost E σ i j) =
      2*(inversions σ (2*p) + inversions τ (2*p)) := by
  rw [two_mul (inversions σ _ + _),inversion_cost h]
  simp only [pairCost,sum_add_distrib]
  congr 1
  exact sum_comm

end SymFun.HookRibbon.Circular.Tours
