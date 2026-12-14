import StanleyConj.MacdonaldFlowVerticalSegment

/-!
# Shift vectors and the diagrams they represent

A shift vector a assigns to each growing column c_i of λ/ν a number a_i of cells removed
from the top of that column of λ. If the resulting heights are those of a diagram ρ with
ν ⊆ ρ ⊆ λ, the vector represents ρ (`MacdonaldFlow.Strip.State`). This module proves that a shift
vector with nonzero residual strip product represents a diagram ρ for which ρ/ν is a vertical
strip (`MacdonaldFlow.Strip.exists_vertical_state`). For such a state the residual strip product is
ψ′_{ρ/ν} · D_c(ρ)/D_c(ν) (`MacdonaldFlow.Strip.State.stripProduct`). Together these evaluate the
terminal factor of every path in the strip-shift identity: it is zero unless the path ends at a
diagram ρ with ρ/ν a vertical strip, and then it is the vertical Pieri coefficient times a
boundary ratio.

## Main results

* `MacdonaldFlow.Strip.State.stripProduct`: if a represents ρ and ρ/ν is a vertical strip, then
  the residual strip product at a is ψ′_{ρ/ν} · D_c(ρ)/D_c(ν).
* `MacdonaldFlow.Strip.exists_vertical_state`: for ν ⊆ λ, if the residual strip product at a is
  nonzero, then a represents a diagram ρ with ρ/ν a vertical strip.
* `MacdonaldFlow.Strip.State.unique`: a shift vector represents at most one diagram.

## Notation

Columns and rows are numbered from zero, and ρ′_j and ρ_r are the height of column j and the
length of row r of ρ. ρ/ν is a vertical strip if ρ_r ≤ ν_r + 1 for every row r. The growing
columns c_0 < ⋯ < c_{n−1} of λ/ν are the columns that are taller in λ than in ν
(`MacdonaldFlow.column`). V_i and L_i are the heights of column c_i in ν and λ, and
h_i := L_i − V_i. Write u := t⁻¹ and β := q/t, and let X_j and Z_i be the source and sink nodes
(`MacdonaldFlow.Xnode`, `MacdonaldFlow.Znode`). If a_j ≤ h_j for every j, the residual strip
product at a is

  ∏_i ∏_j ∏_{a_j ≤ p < h_j} (1 − u^p Z_i X_j)/(1 − u^p Z_i X_j/β),

and otherwise it is zero (`MacdonaldFlow.stripProduct`). ψ′_{ρ/ν} is the vertical Pieri
coefficient (`SymFun.vPieriCoeff`), and D_c is the boundary factor (`MacdonaldFlow.Strip.boundary`)
with c the growing columns of λ/ν.

## Sources

The residual strip and the vanishing at an overshoot or a violation of the strip condition are in
the note `bdd_triple_kernel.md`, §5, on the unpushed branch `codex/bdd-circular-lattice` (commit
`f8eca6e`). The proof is outlined in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section "The strip shift and the
cone".
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun YoungDiagram MacDual

namespace MacdonaldFlow.Strip

variable {n : ℕ} {ν lam σ ρ : YoungDiagram}

/-- If every column of σ is at most as tall as the same column of ρ, then σ ⊆ ρ. -/
theorem le_of_columns (h : ∀ j, σ.colLen j ≤ ρ.colLen j) : σ ≤ ρ := by
  rintro ⟨r,j⟩ hr
  exact mem_iff_lt_colLen.mpr ((mem_iff_lt_colLen.mp hr).trans_le (h j))

/-- Let p be a weakly decreasing sequence with ν′_j ≤ p_j ≤ λ′_j for every column j. Then
there is a diagram ρ with ν ⊆ ρ ⊆ λ whose column heights are ρ′_j = p_j. -/
theorem exists_diagram (p : ℕ → ℕ) (h1 : ∀ j, ν.colLen j ≤ p j)
    (h2 : ∀ j, p j ≤ lam.colLen j) (h3 : ∀ j, p (j+1) ≤ p j) :
    ∃ ρ : YoungDiagram, ν ≤ ρ ∧ ρ ≤ lam ∧ ∀ j, ρ.colLen j = p j := by
  have hm := antitone_nat_of_succ_le h3
  let ρ : YoungDiagram := {
    cells := lam.cells.filter fun a => a.1 < p a.2
    isLowerSet := by
      rintro ⟨r,j⟩ ⟨s,k⟩ he ha
      have ht := mem_filter.mp ha
      exact mem_filter.mpr ⟨lam.isLowerSet he ht.1, lt_of_le_of_lt he.1 (ht.2.trans_le (hm he.2))⟩ }
  have hc (j : ℕ) (r : ℕ) : r < ρ.colLen j ↔ r < p j := by
    rw [← mem_iff_lt_colLen]
    exact ⟨fun h => (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨mem_iff_lt_colLen.mpr (h.trans_le (h2 _)),h⟩⟩
  have ht (j : ℕ) : ρ.colLen j = p j := by
    have := hc j (ρ.colLen j)
    have := hc j (p j)
    omega
  exact ⟨ρ, le_of_columns fun j => (h1 j).trans (ht j).ge,
    le_of_columns fun j => (ht j).le.trans (h2 j), ht⟩

/-- Let σ ⊆ ρ and let c cover the step from σ to ρ. Then
|ρ| = |σ| + ∑_i (ρ′(c_i) − σ′(c_i)). -/
theorem Covers.size {c : Fin n ↪o ℕ} (hc : Covers c σ ρ) (h : σ ≤ ρ) :
    (∑ i, (ρ.colLen (c i) - σ.colLen (c i))) + σ.size = ρ.size := by
  have hp : (∑ _a ∈ skew σ ρ, 1 : ℕ) =
      ∑ i, ∑ _r ∈ Ico (σ.colLen (c i)) (ρ.colLen (c i)), 1 := by
    rw [sum_finset_product_right _ (univ.image c) (fun j => Ico (σ.colLen j) (ρ.colLen j)) ?_,
      sum_image (fun _ _ _ _ e => c.injective e)]
    rintro ⟨r,j⟩
    simp only [mem_skew_col, mem_image, mem_univ, true_and, mem_Ico]
    exact ⟨fun ht => ⟨hc j (ht.1.trans_lt ht.2), ht⟩, And.right⟩
  have hs : σ.cells ⊆ ρ.cells := h
  simp only [sum_const, Nat.card_Ico, smul_eq_mul, mul_one, skew, card_sdiff_of_subset hs] at hp
  rw [← hp, YoungDiagram.size, YoungDiagram.size, Nat.sub_add_cancel (card_le_card hs)]

/-- The shift vector a represents the diagram ρ if ν ⊆ ρ ⊆ λ and a_i + ρ′(c_i) = L_i for every
growing column c_i of λ/ν. The zero vector represents λ. Adding one to a coordinate removes a
cell from the top of that column. A general shift vector does not represent a diagram. -/
structure State (ν lam : YoungDiagram) (a : Fin (growingColumns ν lam) → ℕ)
    (ρ : YoungDiagram) : Prop where
  /-- ν is contained in ρ. -/
  lower : ν ≤ ρ
  /-- ρ is contained in λ. -/
  upper : ρ ≤ lam
  /-- The coordinate a_i is the number of cells of column c_i of λ that are not in ρ. -/
  eq : ∀ i, a i + ρ.colLen (column ν lam i) = lam.colLen (column ν lam i)

variable {a : Fin (growingColumns ν lam) → ℕ}

/-- If a represents ρ, then ∑_i a_i + |ρ| = |λ|. -/
theorem State.size (ha : State ν lam a ρ) : (∑ i, a i) + ρ.size = lam.size := by
  have hc := ((covers_column ν lam).mono ha.lower (le_refl lam)).size ha.upper
  have he (i : Fin (growingColumns ν lam)) :
      lam.colLen (column ν lam i) - ρ.colLen (column ν lam i) = a i := by
    have := ha.eq i
    omega
  simpa only [he] using hc

/-- A shift vector represents at most one diagram. The heights of the growing columns are fixed by
a, and every other column of a diagram between ν and λ has the same height in ν and λ. -/
theorem State.unique (hs : State ν lam a σ) (hr : State ν lam a ρ) : σ = ρ := by
  have he (j : ℕ) : σ.colLen j = ρ.colLen j := by
    by_cases hg : ν.colLen j < lam.colLen j
    · obtain ⟨i, rfl⟩ := exists_column hg
      exact Nat.add_left_cancel ((hs.eq i).trans (hr.eq i).symm)
    have := colLen_mono hs.lower j
    have := colLen_mono hs.upper j
    have := colLen_mono hr.lower j
    have := colLen_mono hr.upper j
    omega
  exact le_antisymm (le_of_columns fun j => (he j).le) (le_of_columns fun j => (he j).ge)

/-- If a represents ρ and ρ/ν is a vertical strip, then the residual strip product at a is
ψ′_{ρ/ν} · D_c(ρ)/D_c(ν), with c the growing columns of λ/ν. Each strip box factor is the
segment of the new rows of a column from ν to ρ (`MacdonaldFlow.Strip.physical_segment`), and
`MacdonaldFlow.Strip.Covers.segment_product` evaluates the product of all segments. The list c may
contain columns of λ/ν that have no cell in ρ/ν. -/
theorem State.stripProduct (ha : State ν lam a ρ)
    (hv : ∀ r, ρ.rowLen r ≤ ν.rowLen r + 1) :
    MacdonaldFlow.stripProduct ν lam a =
      vPieriCoeff ν ρ * (boundary (column ν lam) ρ / boundary (column ν lam) ν) := by
  have hc := (covers_column ν lam).mono (le_refl ν) ha.upper
  have hb (j : Fin (growingColumns ν lam)) : a j ≤ height ν lam j := by
    have := ha.eq j
    have := colLen_mono ha.lower (column ν lam j)
    unfold height
    omega
  rw [MacdonaldFlow.stripProduct, ite_eq_left hb, ← hc.segment_product ha.lower hv]
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ =>
    physical_segment i j (ha.eq j) (colLen_mono ha.lower _)

/-- Let ν ⊆ λ. If the residual strip product at a is nonzero, then a represents a diagram ρ
and ρ/ν is a vertical strip. If some a_i exceeds the height h_i of column c_i in λ/ν, the
strip product is zero by definition. Otherwise put p_{c_i} := L_i − a_i for the growing columns
and p_j := ν′_j for the other columns. If p_{j+1} > ν′_j for some column j, then a factor of the
strip product is zero by `MacdonaldFlow.Strip.physical_zero`. Hence p_{j+1} ≤ ν′_j ≤ p_j for every
j, so p is the sequence of column heights of a diagram ρ, and ρ/ν is a vertical strip. In the
expansion of the strip-shift identity this excludes the endpoints that are not valid diagrams. -/
theorem exists_vertical_state (h : ν ≤ lam) (hn : stripProduct ν lam a ≠ 0) :
    ∃ ρ, State ν lam a ρ ∧ ∀ r, ρ.rowLen r ≤ ν.rowLen r + 1 := by
  have hb : ∀ i, a i ≤ height ν lam i := by
    by_contra ht
    exact hn (by rw [stripProduct, ite_eq_right ht])
  rw [stripProduct, ite_eq_left hb] at hn
  let c := column ν lam
  let p := Function.extend c (fun i => lam.colLen (c i) - a i) ν.colLen
  have he (i : Fin (growingColumns ν lam)) : a i + p (c i) = lam.colLen (c i) := by
    have hi := hb i
    change a i ≤ lam.colLen (c i) - ν.colLen (c i) at hi
    unfold p
    rw [c.injective.extend_apply]
    omega
  have hp (j : ℕ) : ν.colLen j ≤ p j ∧ p j ≤ lam.colLen j := by
    by_cases hg : ν.colLen j < lam.colLen j
    · obtain ⟨i, rfl⟩ := (covers_column ν lam) j hg
      have hi := hb i
      change a i ≤ lam.colLen (c i) - ν.colLen (c i) at hi
      change ν.colLen (c i) ≤ p (c i) ∧ p (c i) ≤ lam.colLen (c i)
      have := he i
      have hg' : ν.colLen (c i) < lam.colLen (c i) := column_grows ν lam i
      omega
    · have hm : j ∉ Set.range c := by
        rintro ⟨i, rfl⟩
        exact hg (column_grows _ _ i)
      unfold p
      rw [Function.extend_apply' _ _ _ hm]
      exact ⟨le_rfl, colLen_mono h j⟩

  have hv (j : ℕ) : p (j+1) ≤ ν.colLen j := by
    by_contra! hg
    have hj := hg.trans_le (hp _).2
    obtain ⟨l, hl⟩ := (covers_column ν lam) j (hj.trans_le (lam.colLen_anti j (j+1) (by omega)))
    obtain ⟨r, hr⟩ := (covers_column ν lam) (j+1) ((ν.colLen_anti j (j+1) (by omega)).trans_lt hj)
    apply hn
    refine prod_eq_zero (mem_univ l) (prod_eq_zero (mem_univ r) ?_)
    rw [physical_segment l r (he r) (hp _).1]
    change (∏ t ∈ Ico (ν.colLen (column ν lam r)) (p (column ν lam r)),
      linear ν (column ν lam l) (column ν lam r) t) = 0
    rw [hl, hr, physical_zero j _ hg]
  obtain ⟨ρ, hν, hl, ht⟩ := exists_diagram p (fun j => (hp j).1) (fun j => (hp j).2)
    (fun j => (hv j).trans (hp j).1)
  refine ⟨ρ, ⟨hν, hl, fun i => by rw [ht]; exact he i⟩, fun r => ?_⟩
  by_contra! hg
  have hm : (r,ν.rowLen r + 1) ∈ ρ := mem_iff_lt_rowLen.mpr hg
  have hh := mem_iff_lt_colLen.mp hm
  rw [ht] at hh
  exact lt_irrefl _ (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (hh.trans_le (hv _))))
end MacdonaldFlow.Strip
