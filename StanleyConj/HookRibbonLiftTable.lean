import StanleyConj.HookRibbonLiftBlocks

/-!
# The physical row lists of a joined diagram

This proves the row counts in equation (7) of *Interval bounds and
changes of matching in the hook degeneration*, unpublished
`bdd_circular_intervals.md` at `52e4bc7`, §4. As in GPT Astra 6.3,
*A Boolean interval partition of the residual circular complex*,
unpublished `residual_tour.md` at `786eebf`,
§4, Lemma 5, a pair of extra blanks is allowed.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a i j k : ℕ} {E : Perm ℕ} {S P : Finset (LSite p)} {c : Bool}

/-- Reversal inside the first `n` letters, extended by the identity. -/
def turn (n : ℕ) : Perm ℕ :=
  let f := fun i => if i < n then n-1-i else i
  let h : Function.Involutive f := by
    intro x
    unfold f
    split_ifs <;> omega
  ⟨f,f,h,h⟩

/-- The forward input of a given colour on a joined path. -/
def letter (p : ℕ) (E : Perm ℕ) (c : Bool) : Perm ℕ :=
  if c then E.trans (turn (2*p)) else Equiv.refl _

/-- The rows of the two forward letters, with blanks tied at zero. -/
def pairRow (p : ℕ) (E : Perm ℕ) (c : Bool) (i : ℕ) :=
  letter p E c i + 1 - p

/-- Both letter permutations act only on frontier inputs. -/
theorem letter_fixed (fix : ∀ i, 2*p ≤ i → E i = i) (c : Bool) (z : ℕ) (hz : 2*p ≤ z) :
    letter p E c z = z := by
  cases c <;> simp [letter,turn,fix z hz,hz.not_gt]

/-- The two numerical row indices corresponding to a joined path. -/
theorem pairRow_values (hi : E i < 2*p) :
    pairRow p E false i = i+1-p ∧ pairRow p E true i = p-E i := by
  refine ⟨rfl,?_⟩
  simp [pairRow,letter,turn,hi]
  omega

/-- Reindex a finite sum along the displayed bijection. -/
theorem reindex_rows {w : ℕ → ℕ} {D F : Finset ℕ}
    (h : Set.BijOn w (↑D : Set ℕ) (↑F : Set ℕ)) (f : ℕ → ℕ) :
    (∑ i ∈ D, f (w i)) = ∑ j ∈ F, f j := by
  refine sum_bij (fun i _ => w i) (fun _ hi => h.1 hi)
    (fun _ hi _ hj e => h.2.1 hi hj e) ?_ (fun _ _ => rfl)
  intro j hj
  obtain ⟨i,hi,e⟩ := h.2.2 hj
  exact ⟨i,hi,e⟩

/-- Every row above a threshold occurs with its usual multiplicity
among all the letters of one colour. -/
theorem pairRow_full (fix : ∀ i, 2*p ≤ i → E i = i) (c : Bool) (v : ℕ) :
    (∑ i ∈ range (2*p), if v+1 ≤ pairRow p E c i then 1 else 0) = p-v := by
  have e := reindex_rows (perm_range (letter_fixed fix c))
    (fun z => if v+1 ≤ z+1-p then 1 else 0)
  unfold pairRow
  rw [e]
  have bound : (∑ z ∈ range (2*p), if v+1 ≤ z+1-p then 1 else 0) =
      countGE (Equiv.refl _) (p+v) (2*p) := by
    apply sum_congr rfl
    intro i hi
    rw [show (Equiv.refl ℕ).symm i = i from rfl]
    split_ifs <;> omega
  rw [bound,countGE_refl]
  omega

/-- The contribution from one pair to the physical row count.
On a fixed path both letters are blanks, so the block choice there
has no effect on this count. -/
theorem row_entry (_hi : i < 2*p) (ei : E i < 2*p)
    (fixed : i < p → i ≠ a → E i = p+i) (c : Bool) (s v : ℕ) :
    arcScore c (2*(s+1)+c.toNat) (2*(v+1)+(!c).toNat)
        (Xcoord p i) (Ycoord p (E i)) =
      if incoming p a E i = c then
        if s < pairRow p E c i ∧ pairRow p E (!c) i ≤ v then 1 else 0
      else 0 := by
  obtain ⟨l,r⟩ := pairRow_values ei
  by_cases f : i < p ∧ i ≠ a
  · have := fixed f.1 f.2
    cases c <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false,
      arcScore,Bool.false_eq_true,ite_false,ite_true,l,r,Xcoord,Ycoord] <;> split_ifs <;> omega
  have line : onLine p a i := ⟨_hi,fun _ => by omega⟩
  have ht : incoming p a E i = true ↔ p-E i < i+1-p := by
    rw [incoming_line line,decide_eq_true_eq]
    unfold Xcoord Ycoord
    omega
  cases e : incoming p a E i <;> cases c <;>
    simp only [e,Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false,
      arcScore,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,l,r,
      Xcoord,Ycoord,false_iff,true_iff] at ht ⊢ <;> split_ifs <;> omega

/-- A row of the target colour is either on top in this block or
the start of an arc in the opposite block. -/
theorem row_complement_entry (hi : i < 2*p) (ei : E i < 2*p)
    (fixed : i < p → i ≠ a → E i = p+i) (c : Bool) (v : ℕ) :
    (if v+1 ≤ pairRow p E (!c) i then 1 else 0 : ℕ) =
      (if incoming p a E i = c then if v+1 ≤ pairRow p E (!c) i then 1 else 0 else 0) +
      arcScore (!c) (2*(v+1)+(!c).toNat) (2*(p+1)+c.toNat)
        (Xcoord p i) (Ycoord p (E i)) := by
  have e := row_entry hi ei fixed (!c) v p
  rw [Bool.not_not] at e
  rw [e]
  have bound : pairRow p E c i ≤ p := by
    obtain ⟨l,r⟩ := pairRow_values ei
    cases c <;> omega
  cases c <;> cases incoming p a E i <;> simp [bound]

/-- Enumerating the block by any bijection gives exactly the
interval counts of its physical pairs. -/
theorem row_table {w : ℕ → ℕ} (fix : ∀ i, 2*p ≤ i → E i = i)
    (fixed : ∀ i < p, i ≠ a → E i = p+i)
    (enum : Set.BijOn w (↑(range p) : Set ℕ) (↑(blockInputs p a E c) : Set ℕ)) :
    let X := pairRow p E (!c) ∘ w
    let Y := pairRow p E c ∘ w
    (∀ s v, physicalScore p a E c s v = rowCount X Y p s v) ∧
    (∀ v, hits X (v+1) p + physicalScore p a E (!c) v p = p-v) := by
  constructor
  · intro s v
    rw [physicalScore_sum]
    have eq := reindex_rows enum (fun i =>
      if s < pairRow p E c i ∧ pairRow p E (!c) i ≤ v then 1 else 0)
    unfold blockInputs at eq
    rw [sum_filter] at eq
    refine Eq.trans ?_ eq.symm
    apply sum_congr rfl
    intro i hi
    exact row_entry (mem_range.mp hi) (slot_lt fix (mem_range.mp hi)) (fixed i) c s v
  · intro v
    have eq := reindex_rows enum (fun i => if v+1 ≤ pairRow p E (!c) i then 1 else 0)
    unfold blockInputs at eq
    rw [sum_filter] at eq
    simp only [hits,Function.comp_apply,eq,physicalScore_sum,Bool.not_not]
    rw [← sum_add_distrib,← pairRow_full fix (!c) v]
    apply sum_congr rfl
    intro i hi
    exact (row_complement_entry (mem_range.mp hi) (slot_lt fix (mem_range.mp hi))
      (fixed i) c v).symm

end SymFun.HookRibbon.Circular.Tours
