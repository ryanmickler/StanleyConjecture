import StanleyConj.HookRibbonLiftFixed

/-!
# Summing the opening correction

We count the X and Y endpoints strictly before each opening as in GPT
Astra 6.3, *A Boolean interval partition of the residual circular
complex*, unpublished `residual_tour.md` at `786eebf`, §1, Lemma 1,
equation (1). The common range of endpoint indices includes index zero
exactly when the extra slots exist.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a i j : ℕ} {R : Finset (LSite p)} {E D : Perm ℕ}

/-- The sum of the shifted corrections at one opening is the number
of available indices of one colour, plus one for a Y opening. -/
theorem opening_row (ord : OrderedEnds p a (pos (R.disjSum R) false)) (hi : onLine p a i) :
    (∑ j ∈ extendedInputs p a, openingAt p (exitPos R) i j) =
      (endpointRange p a).card + (incoming p a (exitPos R) i).toNat := by
  let X := fun z => z+1-p
  let Y := fun z => p-exitPos R z
  have hx := x_index p a
  have hy : Set.BijOn Y (↑(extendedInputs p a) : Set ℕ) (↑(endpointRange p a) : Set ℕ) :=
    y_index ord
  rw [incoming_line hi]
  change (∑ j ∈ extendedInputs p a, opening (2*X i) (2*Y i+1) (2*X j) (2*Y j+1)) =
    _ + (decide (2*Y i+1 < 2*X i)).toNat
  by_cases e : 2*X i < 2*Y i+1
  · have no : ¬ 2*Y i+1 < 2*X i := by omega
    simp only [opening,e,ite_true,decide_eq_false no,Bool.toNat_false,Nat.add_zero,
      sum_add_distrib]
    rw [reindex_rows hy (fun k => if 2*k+1 < 2*X i then 1 else 0),
      reindex_rows hx (fun k => if 2*X i ≤ 2*k then 1 else 0),← sum_add_distrib]
    have eq : (endpointRange p a).card = ∑ _k ∈ endpointRange p a, (1 : ℕ) := by simp
    rw [eq]
    apply sum_congr rfl
    intro k _
    split_ifs <;> omega
  · have yes : 2*Y i+1 < 2*X i := by omega
    simp only [opening,e,ite_false,decide_eq_true yes,Bool.toNat_true,sum_add_distrib]
    rw [reindex_rows hx (fun k => if 2*k < 2*Y i+1 then 1 else 0),
      reindex_rows hy (fun k => if 2*Y i+1 ≤ 2*k+1 then 1 else 0),← sum_add_distrib]
    have mem : Y i ∈ endpointRange p a := hy.1 (mem_extendedInputs.mpr hi)
    have eq : (endpointRange p a).card + 1 =
        ∑ k ∈ endpointRange p a, (1 + if k = Y i then 1 else 0 : ℕ) := by
      rw [sum_add_distrib]
      simp [mem]
    rw [eq]
    apply sum_congr rfl
    intro k _
    split_ifs <;> omega

/-- Permuting the block choices preserves the number of Y starts on
the extended line. Fixed inputs have identical choices on both sides. -/
theorem incoming_sum {π : Perm ℕ} (fix : ∀ z, 2*p ≤ z → π z = z)
    (h : ∀ z, incoming p a E z = incoming p a D (π z)) :
    (∑ i ∈ extendedInputs p a, (incoming p a E i).toNat) =
      ∑ i ∈ extendedInputs p a, (incoming p a D i).toNat := by
  have sub : extendedInputs p a ⊆ range (2*p) :=
    fun _ hi => mem_range.mpr (mem_extendedInputs.mp hi).1
  have eq : (∑ i ∈ range (2*p), (incoming p a E i).toNat) =
      ∑ i ∈ range (2*p), (incoming p a D i).toNat := by
    simp_rw [h]
    exact reindex_rows (perm_range fix) (fun i => (incoming p a D i).toNat)
  have same : (∑ i ∈ range (2*p) \ extendedInputs p a, (incoming p a E i).toNat) =
      ∑ i ∈ range (2*p) \ extendedInputs p a, (incoming p a D i).toNat := by
    apply sum_congr rfl
    intro z hz
    simp only [mem_sdiff,mem_range,mem_extendedInputs,onLine] at hz
    have low : z < p ∧ z ≠ a := by omega
    simp [incoming,low]
  rw [← sum_sdiff sub,← sum_sdiff sub (f := fun i => (incoming p a D i).toNat),same] at eq
  exact Nat.add_left_cancel eq

/-- Summing all corrections depends only on the starting-colour
counts. In particular every witnessed resolution has the same sum
as the crossing diagram. -/
theorem opening_total {S : Finset (LSite p)}
    (ord : OrderedEnds p a (pos (R.disjSum R) false))
    (ref : OrderedEnds p a (pos (S.disjSum S) false))
    (hi : onLine p a i) (hj : onLine p a j)
    (cross : ¬uncrossed (Xcoord p i) (Ycoord p (exitPos R i))
      (Xcoord p j) (Ycoord p (exitPos R j)))
    (e : (swap i j).trans (exitPos R) = exitPos S) :
    (∑ x ∈ extendedInputs p a, ∑ y ∈ extendedInputs p a, openingAt p (exitPos R) x y) =
      ∑ x ∈ extendedInputs p a, ∑ y ∈ extendedInputs p a, openingAt p (exitPos S) x y := by
  obtain ⟨π,fix,eq⟩ := switch_blocks hi hj cross
  rw [e] at eq
  have sum (T : Finset (LSite p)) (o : OrderedEnds p a (pos (T.disjSum T) false)) :=
    sum_congr (s₁ := extendedInputs p a) rfl
      (fun z hz => opening_row o (mem_extendedInputs.mp hz))
  rw [sum _ ord,sum _ ref,sum_add_distrib,sum_add_distrib,incoming_sum fix eq]

end SymFun.HookRibbon.Circular.Tours
