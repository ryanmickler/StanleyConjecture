import StanleyConj.HookRibbonInitialRankProduct

/-!
# Rank-one substitutions for an antichain

An alternative to the single-rectangle tableau count in Codex,
`bdd_circular_facets.md` §2, proof of Lemma 3 at 52e4bc7 (unpublished).
In a diagonal order the four corners of a square satisfy the Monge
inequality with the main diagonal larger. For each row cut of an
antichain choose a separating column. Combining the two-row inequalities
gives separable exponents bounded by the variable exponents up to a
common translation, with equality at every cell of the antichain.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset
open scoped MonomialOrder

variable {E : Type} {p n : ℕ} {m : MonomialOrder E}

/-- Four-cell inequality with the increasing diagonal larger. -/
def DiagMonge (m : MonomialOrder E) (X : Fin p → Fin p → E →₀ ℕ) : Prop :=
  ∀ i i' j j', i ≤ i' → j ≤ j' → X i j' + X i' j ≼[m] X i j + X i' j'

/-- An antichain in the strict product order. -/
def GridAntichain (A : Fin p → Fin p → Prop) : Prop :=
  ∀ i j i' j', A i j → A i' j' → i < i' → j' ≤ j

/-- Each horizontal cut separates the two sets of marked columns. -/
theorem GridAntichain.cuts {A : Fin (n+1) → Fin (n+1) → Prop} (ha : GridAntichain A) :
    ∃ k : Fin n → Fin (n+1), ∀ h i j, A i j →
      (h.castSucc < i → j ≤ k h) ∧ (i ≤ h.castSucc → k h ≤ j) := by
  classical
  let B (h : Fin n) := insert (0 : Fin (n+1))
    (univ.filter fun j => ∃ i, h.castSucc < i ∧ A i j)
  have hn (h : Fin n) : (B h).Nonempty := ⟨0,mem_insert_self _ _⟩
  refine ⟨fun h => (B h).max' (hn h),?_⟩
  intro h i j hj
  constructor
  · exact fun hi => le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,i,hi,hj⟩))
  · intro hi
    apply max'_le
    intro a ha'
    rcases mem_insert.mp ha' with rfl|he
    · exact Fin.zero_le _
    obtain ⟨b,hb,hba⟩ := (mem_filter.mp he).2
    exact ha _ _ _ _ hj hba (hi.trans_lt hb)

/-- At a cut, use the upper of the two consecutive row indices
precisely when the marked row is above the cut. -/
def cutRow (h : Fin n) (i : Fin (n+1)) := if h.castSucc < i then h.succ else h.castSucc

/-- The chosen rows have the same multiset as all but the last
row, with the marked row replacing row zero. -/
theorem sum_cutRow {M : Type} [AddCommMonoid M] [IsCancelAdd M] (f : Fin (n+1) → M) (i : Fin (n+1)) :
    f 0 + (∑ h, f (cutRow h i)) = f i + ∑ h : Fin n, f h.castSucc := by
  induction i using Fin.induction with
  | zero => simp [cutRow]
  | succ i ih =>
    have he : (∑ h ∈ univ.erase i, f (cutRow h i.succ)) =
        ∑ h ∈ univ.erase i, f (cutRow h i.castSucc) := by
      apply sum_congr rfl
      intro h hh
      have hn := (mem_erase.mp hh).1
      have hh' : h.castSucc < i.succ ↔ h.castSucc < i.castSucc := by
        simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ]
        omega
      simp only [cutRow,hh']
    rw [← add_sum_erase _ (fun h => f (cutRow h i.castSucc)) (mem_univ i),
      show cutRow i i.castSucc = i.castSucc by simp [cutRow],add_left_comm] at ih
    rw [← add_sum_erase _ (fun h => f (cutRow h i.succ)) (mem_univ i),he,
      show cutRow i i.succ = i.succ from ite_eq_left Fin.castSucc_lt_succ,add_left_comm,
      add_left_cancel ih]

/-- At one cut the lower of two column costs gives the desired
upper bound for either row. -/
def cutCol (X : Fin (n+1) → Fin (n+1) → E →₀ ℕ)
    (h : Fin n) (k j : Fin (n+1)) :=
  if j ≤ k then X h.castSucc k + X h.succ j else X h.succ k + X h.castSucc j

/-- The two-row inequality. -/
theorem DiagMonge.cut {X : Fin (n+1) → Fin (n+1) → E →₀ ℕ} (hm : DiagMonge m X)
    (h : Fin n) (i k j : Fin (n+1)) :
    X (cutRow h i) k + cutCol X h k j ≼[m]
      (X h.castSucc k + X h.succ k) + X (cutRow h i) j := by
  have hs : h.castSucc ≤ h.succ := Fin.castSucc_lt_succ.le
  unfold cutRow cutCol
  split <;> split
  · exact le_of_eq (congrArg m.toSyn (by ac_rfl))
  · rename_i _ hj
    simp only [map_add]
    have he := hm _ _ _ _ hs (le_of_not_ge hj)
    simp only [map_add] at he
    exact le_trans (le_of_eq (by ac_rfl : _ = m.toSyn (X h.succ k) +
      (m.toSyn (X h.castSucc j) + m.toSyn (X h.succ k)))) (le_trans (add_le_add_right he _)
        (le_of_eq (by ac_rfl)))
  · rename_i _ hj
    have he := hm _ _ _ _ hs hj
    simp only [map_add] at he ⊢
    exact le_trans (add_le_add_right he _) (le_of_eq (by ac_rfl))
  · exact le_of_eq (congrArg m.toSyn (by ac_rfl))

/-- On marked cells the separating column gives exact equality
already in the exponent monoid. -/
theorem cut_eq (X : Fin (n+1) → Fin (n+1) → E →₀ ℕ)
    (h : Fin n) (i k j : Fin (n+1))
    (hc : (h.castSucc < i → j ≤ k) ∧ (i ≤ h.castSucc → k ≤ j)) :
    X (cutRow h i) k + cutCol X h k j =
      (X h.castSucc k + X h.succ k) + X (cutRow h i) j := by
  unfold cutRow cutCol
  split
  next hi => rw [ite_eq_left (hc.1 hi)]; ac_rfl
  next hi =>
    split
    next hj => rw [le_antisymm hj (hc.2 (le_of_not_gt hi))]; ac_rfl
    next => ac_rfl

end SymFun.HookRibbon.Circular
