import StanleyConj.MacdonaldFlowVerticalState

/-!
# Admissible paths of the difference operator

A horizontal step reverses a shift of the fixed column alphabet.
If the proposed heights violate weak decrease, two consecutive
physical columns force a zero cross factor in the operator.
This is the boundary case of the comparison in
`e8b6749:notes/bdd_shifts.md`, §2.
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun YoungDiagram MacDual

namespace MacdonaldFlow.Strip

variable {n : ℕ} {ν lam σ ρ : YoungDiagram}

open Classical

variable {a : Fin (growingColumns ν lam) → ℕ} {I : Finset (Fin (growingColumns ν lam))}

/-- At any prescribed height the shifted physical node depends only
on the new height and the column index. -/
theorem shifted_node (i : Fin (growingColumns ν lam)) {p : ℕ}
    (he : a i + p = lam.colLen (column ν lam i)) :
    u ^ a i * Xnode ν lam i = macT ^ p / macQ ^ column ν lam i := by
  rw [u, Xnode, ← he, pow_add, inv_pow]
  field_simp [macT_ne_zero, macQ_ne_zero]

/-- A horizontal step in a valid state gives the corresponding
weighted shift coefficient. -/
theorem State.shift (ha : State ν lam a ρ) (hs : Step (column ν lam) σ ρ I) :
    shiftCoeff (Xnode ν lam) a I =
      hPieriCoeff σ ρ * (boundary (column ν lam) ρ / boundary (column ν lam) σ) :=
  hs.shiftCoeff_eq fun i => shifted_node i (ha.eq i)

/-- The cross factor vanishes if the right column is selected, the
left is unselected and their proposed heights increase by one. -/
theorem shift_zero {l r : Fin (growingColumns ν lam)} {d : ℕ}
    (hl : l ∉ I) (hr : r ∈ I) (hadj : column ν lam r = column ν lam l + 1)
    (he : a l + d = lam.colLen (column ν lam l))
    (hf : a r + (d+1) = lam.colLen (column ν lam r)) :
    shiftCoeff (Xnode ν lam) a I = 0 := by
  rw [shiftCoeff]
  refine mul_eq_zero_of_right _ (prod_eq_zero hr (prod_eq_zero (mem_compl.mpr hl) ?_))
  have heq : u ^ a l * Xnode ν lam l = beta * (u ^ a r * Xnode ν lam r) := by
    rw [shifted_node l he, shifted_node r hf, hadj, beta, pow_succ, pow_succ]
    field_simp [macT_ne_zero, macQ_ne_zero]
  dsimp only
  rw [heq, sub_self, zero_div]

/-- Adding the selected cells to the state after a nonzero shift
constructs the preceding state. -/
theorem State.before (ha : State ν lam (advance a I) σ)
    (hn : shiftCoeff (Xnode ν lam) a I ≠ 0) :
    ∃ ρ, State ν lam a ρ ∧ Step (column ν lam) σ ρ I := by
  let c := column ν lam
  let p (j : ℕ) := σ.colLen j + if j ∈ I.image c then 1 else 0
  have hp (j : ℕ) : σ.colLen j ≤ p j := Nat.le_add_right _ _
  have he (i : Fin (growingColumns ν lam)) :
      p (c i) = σ.colLen (c i) + if i ∈ I then 1 else 0 := by
    simp only [p, mem_image, c.injective.eq_iff, exists_eq_right]
  have hf (i : Fin (growingColumns ν lam)) : a i + p (c i) = lam.colLen (c i) := by
    rw [he]
    have hi : advance a I i + σ.colLen (c i) = lam.colLen (c i) := ha.eq i
    unfold advance at hi
    omega
  have hu (j : ℕ) : p j ≤ lam.colLen j := by
    by_cases hg : j ∈ I.image c
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
      have := hf i
      omega
    · simpa only [p, ite_eq_right hg, add_zero] using colLen_mono ha.upper j
  have hm (j : ℕ) : p (j+1) ≤ p j := by
    by_contra! hg
    have ht := σ.colLen_anti j (j+1) (by omega)
    have hr : j+1 ∈ I.image c := by
      by_contra hh
      have := hp j
      simp only [p, ite_eq_right hh, add_zero] at hg this
      omega
    have hl : j ∉ I.image c := by
      intro hh
      simp only [p, ite_eq_left hh, ite_eq_left hr] at hg
      omega
    have hd : p (j+1) = p j + 1 := by
      simp only [p, ite_eq_right hl, ite_eq_left hr] at hg ⊢
      omega
    have hj := (colLen_mono ha.lower j).trans (hp j)
    have hk := (hu (j+1)).trans (lam.colLen_anti j (j+1) (by omega))
    obtain ⟨l, el⟩ := (covers_column ν lam) j (hj.trans_lt (hg.trans_le hk))
    obtain ⟨r, hir, er⟩ := mem_image.mp hr
    have hil : l ∉ I := fun h => hl (mem_image.mpr ⟨l,h,el⟩)
    change c l = j at el
    apply hn
    apply shift_zero (d := p j) hil hir (er.trans (congrArg Nat.succ el.symm))
    · rw [← el]
      exact hf l
    · rw [← hd, ← er]
      exact hf r
  obtain ⟨ρ, hσ, hρ, ht⟩ := exists_diagram p hp hu hm
  exact ⟨ρ, ⟨ha.lower.trans hσ, hρ, fun i => by rw [ht]; exact hf i⟩,
    hσ, (covers_column ν lam).mono ha.lower hρ, fun i => by rw [ht]; exact he i⟩

/-- The size of a step is the number of selected letters. -/
theorem Step.size {c : Fin n ↪o ℕ} {S : Finset (Fin n)}
    (hs : Step c σ ρ S) : σ.size + S.card = ρ.size := by
  have he (i : Fin n) : ρ.colLen (c i) - σ.colLen (c i) = if i ∈ S then 1 else 0 := by
    rw [hs.change, Nat.add_sub_cancel_left]
  have ht := hs.covers.size hs.le
  simp only [he, ← sum_filter, sum_const, smul_eq_mul, mul_one] at ht
  simpa [add_comm] using ht

/-- A recorded step with d letters belongs to the horizontal Pieri sum. -/
theorem Step.mem {c : Fin n ↪o ℕ} {S : Finset (Fin n)}
    (hs : Step c σ ρ S) : ρ ∈ hStrips σ S.card := by
  rw [hStrips, mem_filter, PairForm.mem_partitionsOf]
  exact ⟨hs.size.symm, hs.le, hstrip_of_colLen_le_succ hs.col_le⟩

/-- Removing a horizontal strip within the input interval records
a subset of letters and gives a valid shifted state. -/
theorem State.after {d : ℕ} (ha : State ν lam a ρ) (hν : ν ≤ σ) (hs : ρ ∈ hStrips σ d) :
    ∃ I ∈ (univ : Finset (Fin (growingColumns ν lam))).powersetCard d,
      State ν lam (advance a I) σ ∧ Step (column ν lam) σ ρ I := by
  let c := column ν lam
  let I := univ.filter fun i => σ.colLen (c i) < ρ.colLen (c i)
  rw [hStrips, mem_filter, PairForm.mem_partitionsOf] at hs
  have ht : Step c σ ρ I := by
    refine ⟨hs.2.1, (covers_column ν lam).mono hν ha.upper, fun i => ?_⟩
    have := colLen_mono hs.2.1 (c i)
    have := colLen_le_succ_of_hstrip hs.2.2 (c i)
    simp only [I, mem_filter, mem_univ, true_and]
    split <;> omega
  refine ⟨I, mem_powersetCard.mpr ⟨subset_univ _, Nat.add_left_cancel
    (ht.size.trans hs.1)⟩, ⟨hν, hs.2.1.trans ha.upper, fun i => ?_⟩, ht⟩
  have he : a i + ρ.colLen (c i) = lam.colLen (c i) := ha.eq i
  rw [ht.change] at he
  change advance a I i + σ.colLen (c i) = lam.colLen (c i)
  unfold advance
  omega

/-- For fixed initial and final shift vectors a step has at most one
choice of letters. -/
theorem State.letters {J : Finset (Fin (growingColumns ν lam))}
    (hi : State ν lam (advance a I) σ) (hj : State ν lam (advance a J) σ) : I = J := by
  ext i
  have he := Nat.add_right_cancel ((hi.eq i).trans (hj.eq i).symm)
  by_cases h1 : i ∈ I <;> by_cases h2 : i ∈ J <;> simp [advance, h1, h2] at he ⊢
end MacdonaldFlow.Strip
