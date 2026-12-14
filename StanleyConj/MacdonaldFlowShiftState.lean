import StanleyConj.MacdonaldFlowVerticalState

/-!
# Shift steps and horizontal strips

A path of the difference operators starts at the zero shift vector, which represents λ, and each
step adds one to the coordinates of a set I of growing columns. This module matches such steps
with horizontal strips. If the shift vector a represents ρ and the next vector represents σ, then
ρ/σ is the horizontal strip that adds one cell to each column c_i with i ∈ I, and the shift
coefficient is φ_{ρ/σ} · D_c(ρ)/D_c(σ) (`MacdonaldFlow.Strip.State.shift`). Conversely, if the
shifted vector represents σ and the shift coefficient is nonzero, then a represents a diagram ρ
and ρ/σ is such a horizontal strip (`MacdonaldFlow.Strip.State.before`). The coefficient is zero
when a selected column has an unselected left neighbour and the heights given by a increase by one
from the neighbour to it (`MacdonaldFlow.Strip.shift_zero`).

## Main results

* `MacdonaldFlow.Strip.State.shift`: at a state, the shift coefficient of a horizontal step is
  φ_{ρ/σ} · D_c(ρ)/D_c(σ).
* `MacdonaldFlow.Strip.shift_zero`: the shift coefficient is zero if a selected column has an
  unselected left neighbour and the heights given by a increase from the neighbour to it.
* `MacdonaldFlow.Strip.State.before`: if the vector after a step represents σ and the shift
  coefficient is nonzero, the vector before the step represents a diagram ρ and the step from σ to ρ
  is horizontal.
* `MacdonaldFlow.Strip.State.after`: if a represents ρ and ρ/σ is a horizontal strip with
  ν ⊆ σ, the strip comes from a step with a unique set of letters
  (`MacdonaldFlow.Strip.State.letters`).

## Notation

Columns are numbered from zero and ρ′_j is the height of column j of ρ. The growing columns
c_0 < ⋯ < c_{n−1} of λ/ν have heights L_i in λ and source nodes X_i := t^{L_i} q^{−c_i}
(`MacdonaldFlow.Xnode`). A shift vector a represents ρ if ν ⊆ ρ ⊆ λ and a_i + ρ′(c_i) = L_i
(`MacdonaldFlow.Strip.State`). A horizontal step from σ to ρ with letters I adds one cell to each
column c_i with i ∈ I and changes no other column (`MacdonaldFlow.Strip.Step`). The vector after
the step is a + 1_I, which adds one to the entries of a in I (`MacdonaldFlow.advance`). With
u := t⁻¹, β := q/t and y_j := u^{a_j} X_j, the shift coefficient at a for I
(`MacdonaldFlow.shiftCoeff`) is

  β^{binom(|I|, 2)} ∏_{j ∈ I} ∏_{l ∉ I} (y_l − β y_j)/(y_l − y_j).

φ_{ρ/σ} is the horizontal Pieri coefficient (`SymFun.hPieriCoeff`) and D_c is the boundary factor
of `StanleyConj.MacdonaldFlowStripBoundary` (`MacdonaldFlow.Strip.boundary`). The diagrams ρ such
that ρ/σ is a horizontal strip of size d form the set `SymFun.hStrips σ d`.

## Sources

The comparison of the operator with the horizontal Pieri rule, including the vanishing at the first
violation, is in the note `bdd_shifts.md`, §2, on the unpushed branch `codex/bdd-circular-lattice`
(commit `e8b6749`). The proof is outlined in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section "The strip shift and the
cone".
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun YoungDiagram MacDual

namespace MacdonaldFlow.Strip

variable {n : ℕ} {ν lam σ ρ : YoungDiagram}

open Classical

variable {a : Fin (growingColumns ν lam) → ℕ} {I : Finset (Fin (growingColumns ν lam))}

/-- If a_i + p = L_i, then u^{a_i} X_i = t^p / q^{c_i}, the node of column c_i at height
p. -/
theorem shifted_node (i : Fin (growingColumns ν lam)) {p : ℕ}
    (he : a i + p = lam.colLen (column ν lam i)) :
    u ^ a i * Xnode ν lam i = macT ^ p / macQ ^ column ν lam i := by
  rw [u, Xnode, ← he, pow_add, inv_pow]
  field_simp [macT_ne_zero, macQ_ne_zero]

/-- If a represents ρ and σ to ρ is a horizontal step with letters I for the growing columns,
then the shift coefficient at a is φ_{ρ/σ} · D_c(ρ)/D_c(σ). This is
`MacdonaldFlow.Strip.Step.shiftCoeff_eq`, since the shifted nodes are the nodes of ρ by
`MacdonaldFlow.Strip.shifted_node`. -/
theorem State.shift (ha : State ν lam a ρ) (hs : Step (column ν lam) σ ρ I) :
    shiftCoeff (Xnode ν lam) a I =
      hPieriCoeff σ ρ * (boundary (column ν lam) ρ / boundary (column ν lam) σ) :=
  hs.shiftCoeff_eq fun i => shifted_node i (ha.eq i)

/-- Let l ∉ I and r ∈ I with c_r = c_l + 1. Suppose that the heights given by a are d in
column c_l and d + 1 in column c_r, that is a_l + d = L_l and a_r + d + 1 = L_r. Then the
shift coefficient at a for I is zero, because the shifted values satisfy y_l = β y_r, so the
factor y_l − β y_r of the pair (r, l) vanishes. -/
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

/-- Suppose a + 1_I represents σ and the shift coefficient at a for I is nonzero. Then a
represents a diagram ρ, obtained from σ by adding one cell to each column c_i with i ∈ I, and σ to
ρ is a horizontal step with letters I. The heights given by a are weakly
decreasing, since an increase at adjacent columns would make the coefficient zero by
`MacdonaldFlow.Strip.shift_zero`, so they are the heights of a diagram. -/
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

/-- A horizontal step from σ to ρ with letters S has |ρ| = |σ| + |S|. -/
theorem Step.size {c : Fin n ↪o ℕ} {S : Finset (Fin n)}
    (hs : Step c σ ρ S) : σ.size + S.card = ρ.size := by
  have he (i : Fin n) : ρ.colLen (c i) - σ.colLen (c i) = if i ∈ S then 1 else 0 := by
    rw [hs.change, Nat.add_sub_cancel_left]
  have ht := hs.covers.size hs.le
  simp only [he, ← sum_filter, sum_const, smul_eq_mul, mul_one] at ht
  simpa [add_comm] using ht

/-- If σ to ρ is a horizontal step with letters S, then ρ/σ is a horizontal strip of size |S|
(`SymFun.hStrips`). -/
theorem Step.mem {c : Fin n ↪o ℕ} {S : Finset (Fin n)}
    (hs : Step c σ ρ S) : ρ ∈ hStrips σ S.card := by
  rw [hStrips, mem_filter, PairForm.mem_partitionsOf]
  exact ⟨hs.size.symm, hs.le, hstrip_of_colLen_le_succ hs.col_le⟩

/-- Let a represent ρ, let ν ⊆ σ and let ρ/σ be a horizontal strip of size d. Then there is
a set I of d letters such that a + 1_I represents σ and σ to ρ is a horizontal step with letters
I. The set I consists of the growing columns that are taller in ρ
than in σ. -/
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

/-- If a + 1_I and a + 1_J both represent σ, then I = J. -/
theorem State.letters {J : Finset (Fin (growingColumns ν lam))}
    (hi : State ν lam (advance a I) σ) (hj : State ν lam (advance a J) σ) : I = J := by
  ext i
  have he := Nat.add_right_cancel ((hi.eq i).trans (hj.eq i).symm)
  by_cases h1 : i ∈ I <;> by_cases h2 : i ∈ J <;> simp [advance, h1, h2] at he ⊢
end MacdonaldFlow.Strip
