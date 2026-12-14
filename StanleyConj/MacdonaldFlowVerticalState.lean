import StanleyConj.MacdonaldFlowVerticalSegment

/-!
# Physical shift vectors and intermediate diagrams

A shift a reads each column height downwards from the output diagram.
At a nonzero terminal weight the remaining heights always give a
vertical strip. This includes shifts that have exhausted some columns.
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun YoungDiagram MacDual

namespace MacdonaldFlow.Strip

variable {n : ℕ} {ν lam σ ρ : YoungDiagram}

/-- Column inequalities imply containment. -/
theorem le_of_columns (h : ∀ j, σ.colLen j ≤ ρ.colLen j) : σ ≤ ρ := by
  rintro ⟨r,j⟩ hr
  exact mem_iff_lt_colLen.mpr ((mem_iff_lt_colLen.mp hr).trans_le (h j))

/-- Construct the diagram in a given interval whose column heights
are the specified weakly decreasing sequence. -/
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

/-- The number of cells in a covered interval is the sum of its
column increments on the fixed alphabet. -/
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

/-- A vector a represents a diagram ρ between ν and λ if aᵢ cells have
been removed from the top of column i of the growing alphabet of λ.
Columns outside that fixed list agree by containment. Thus the zero
vector represents λ, and incrementing a coordinate reads one step
backwards from the output. A general vector need not represent a diagram. -/
structure State (ν lam : YoungDiagram) (a : Fin (growingColumns ν lam) → ℕ)
    (ρ : YoungDiagram) : Prop where
  /-- The starting diagram lies in the current one. -/
  lower : ν ≤ ρ
  /-- The current diagram lies in the output. -/
  upper : ρ ≤ lam
  /-- A coordinate is the number of removed cells in this column. -/
  eq : ∀ i, a i + ρ.colLen (column ν lam i) = lam.colLen (column ν lam i)

variable {a : Fin (growingColumns ν lam) → ℕ}

/-- A state has the expected total size. -/
theorem State.size (ha : State ν lam a ρ) : (∑ i, a i) + ρ.size = lam.size := by
  have hc := ((covers_column ν lam).mono ha.lower (le_refl lam)).size ha.upper
  have he (i : Fin (growingColumns ν lam)) :
      lam.colLen (column ν lam i) - ρ.colLen (column ν lam i) = a i := by
    have := ha.eq i
    omega
  simpa only [he] using hc

/-- The state of a shift, if it exists, is unique. -/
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

/-- When a represents ρ and ρ ∖ ν is a vertical strip, the terminal
product is its vertical Pieri coefficient times D_c(ρ)/D_c(ν).
Reflect the levels in each source column to identify them with the
remaining cells of the strip. The fixed list c of columns is that of
λ ∖ ν throughout, including columns already reduced to their initial
heights. -/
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

/-- For ν ⊆ λ, a nonzero terminal strip product forces the shifted
heights to define a diagram ρ between the endpoints with ρ ∖ ν
a vertical strip. A shift beyond the available height gives zero
by definition. A violation at adjacent columns makes a numerator
factor vanish. This implication excludes invalid endpoints when
the terminal product is expanded into Pieri coefficients. -/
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
