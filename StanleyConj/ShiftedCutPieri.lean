import StanleyConj.ShiftedDerivative

/-!
# Vertical Pieri with a common removable box

We compare the Pieri transitions before and after deleting b from
both diagrams. Their quotient is the change of the row correction
between the two endpoints, so the intermediate factors cancel.
-/

open SymFun MvPolynomial Finset UnionCorr.GrojProofs
open scoped Classical

noncomputable section
namespace ShiftedJack

local notation "K" => RatFunc ℚ
local notation "α" => jackAlpha
local notation "J" => jackJ α
variable {μ ν lam η β γ : YoungDiagram} {P : YoungDiagram → SymFun K}

open YoungDiagram SymFun.Jack613Aux
variable {ρ τ : YoungDiagram} {b : ℕ × ℕ} {t j k : ℕ}

/-- A deleted diagram, defined as the original diagram away from
removable positions so it can be used as a map of finite sets. -/
def cutAt (b : ℕ × ℕ) (μ : YoungDiagram) : YoungDiagram :=
  if h : Corner μ b then h.exists_cut.choose else μ

/-- At a corner the total deletion map removes exactly one cell. -/
theorem Corner.cut (h : Corner μ b) : Cut μ (cutAt b μ) b := by
  rw [cutAt,dif_pos h]; exact h.exists_cut.choose_spec

/-- Uniqueness of the smaller shape. -/
theorem Cut.eq (h : Cut μ η b) : cutAt b μ = η :=
  YoungDiagram.ext (h.corner.cut.cells.trans h.cells.symm)

/-- The restored corner and the reduced diagram determine the larger diagram. -/
theorem Cut.ext (h : Cut μ η b) (g : Cut ν β b) (he : η = β) : μ = ν := by
  apply YoungDiagram.ext
  rw [← h.insert,← g.insert,he]

/-- Restoration bijects the two intervals between the endpoints. -/
theorem lift_interval (m : Cut μ η b) (l : Cut lam γ b) (hx : η ≤ τ) (hy : τ ≤ γ) :
    ∃ ρ, Cut ρ τ b ∧ μ ≤ ρ ∧ ρ ≤ lam := by
  have hn : b ∉ τ := fun hb => l.absent (hy hb)
  have H : IsLowerSet (↑(insert b τ.cells) : Set (ℕ × ℕ)) := by
    intro a c hca ha
    rw [mem_coe,mem_insert] at ha ⊢
    rcases ha with rfl|ha
    · by_cases he : c = a
      · exact Or.inl he
      exact Or.inr (hx (m.mem.mpr ⟨he, μ.isLowerSet hca m.corner.mem⟩))
    exact Or.inr (τ.isLowerSet hca ha)
  let ρ : YoungDiagram := ⟨insert b τ.cells,H⟩
  have hu : μ ≤ ρ := by
    change μ.cells ⊆ insert b τ.cells
    rw [← m.insert]
    exact insert_subset_insert b (show η.cells ⊆ τ.cells from hx)
  have hv : ρ ≤ lam := by
    change insert b τ.cells ⊆ lam.cells
    rw [← l.insert]
    exact insert_subset_insert b (show τ.cells ⊆ γ.cells from hy)
  exact ⟨ρ,⟨corner_between m.corner l.corner hu hv, (erase_insert hn).symm⟩,hu,hv⟩

/-- Vertical strips correspond under simultaneous deletion. -/
theorem strip_cut (m : Cut μ η b) (r : Cut ρ τ b) :
    ρ ∈ vStrips μ k ↔ τ ∈ vStrips η k := by
  rcases b with ⟨s,q⟩
  rw [SchurFacts.mem_vStrips_iff,SchurFacts.mem_vStrips_iff,m.size,r.size,m.le_iff r]
  refine and_congr (by omega) (and_congr_right fun _ => forall_congr' fun i => ?_)
  by_cases he : i = s
  · simp [he,m.before.row,r.before.row,m.row,r.row]
  rw [m.row_eq he,r.row_eq he]

/-- The correction in a row cell is the ratio of lower to upper hooks. -/
def rowCell (b : ℕ × ℕ) (μ : YoungDiagram) (c : ℕ × ℕ) : K :=
  if c.1 = b.1 ∧ c ≠ b then jackBox α μ c else 1

/-- Product of row corrections, excluding the corner. -/
def rowProd (b : ℕ × ℕ) (μ : YoungDiagram) := ∏ c ∈ μ.cells, rowCell b μ c

/-- Individual corrections do not vanish at generic alpha. -/
theorem rowCell_ne (b : ℕ × ℕ) (μ : YoungDiagram) (c : ℕ × ℕ) : rowCell b μ c ≠ 0 := by
  unfold rowCell
  split
  · exact JackLimit.jackBox_ne_zero _ _
  exact one_ne_zero

/-- The row correction is invertible. -/
theorem row_ne (b : ℕ × ℕ) (μ : YoungDiagram) : rowProd b μ ≠ 0 :=
  prod_ne_zero_iff.mpr fun c _ => rowCell_ne b μ c

/-- In an interval with constant distinguished row, padding the product
of the smaller shape by ones does not change it. -/
theorem row_pad (h : μ ≤ ρ) (he : μ.rowLen b.1 = ρ.rowLen b.1) :
    rowProd b μ = ∏ c ∈ ρ.cells, rowCell b μ c := by
  apply prod_subset (show μ.cells ⊆ ρ.cells from h)
  intro c hc hn
  have hi : c.1 ≠ b.1 := by
    intro he'
    have H : c.2 < ρ.rowLen c.1 := mem_iff_lt_rowLen.mp hc
    rw [he', ← he,← he'] at H
    exact hn (mem_iff_lt_rowLen.mpr H)
  simp [rowCell,hi]

/-- In a fixed row, the Pieri factor is the quotient of the two box
ratios, including when the column is unchanged. -/
theorem cf_row (h : μ ≤ ρ) (he : μ.rowLen t = ρ.rowLen t) (hc : (t,j) ∈ ρ) :
    cf μ ρ (t,j) = jackBox α ρ (t,j) / jackBox α μ (t,j) := by
  have ht := mem_iff_lt_rowLen.mp hc
  have ht' : j < μ.rowLen t := he.symm ▸ ht
  by_cases hj : μ.colLen j < ρ.colLen j
  · rw [cf,if_pos ((mem_colNotRow _ _).mpr ⟨ht,hj,by omega⟩)]
  have hcol : μ.colLen j = ρ.colLen j := by
    by_contra hn
    exact lt_irrefl _ (mem_iff_lt_colLen.mp
      (h (mem_iff_lt_colLen.mpr (show ρ.colLen j < μ.colLen j by omega))))
  have hb : jackBox α ρ (t,j) = jackBox α μ (t,j) := by
    rw [jackBox_of_lt ρ ht, jackBox_of_lt μ ht', he, hcol]
  simp [cf,mem_colNotRow,hj,hb,div_self (JackLimit.jackBox_ne_zero _ _)]

/-- The quotient of the two local Pieri factors is trivial off the row
and is exactly the row correction on it. -/
theorem cf_cut (m : Cut μ η b) (r : Cut ρ τ b) (h : μ ≤ ρ)
    {c : ℕ × ℕ} (hc : c ∈ τ.cells) :
    cf μ ρ c * (rowCell b μ c / rowCell b ρ c) =
      cf η τ c * (rowCell b η c / rowCell b τ c) := by
  rcases b with ⟨t,j⟩
  rcases c with ⟨i,k⟩
  have hne := (r.mem.mp hc).1
  by_cases hi : i = t
  · subst i
    rw [cf_row h (m.before.row.trans r.before.row.symm) (r.sub hc),
      cf_row ((m.le_iff r).mp h) (m.row.trans r.row.symm) hc]
    have hr (δ : YoungDiagram) : rowCell (t,j) δ (t,k) = jackBox α δ (t,k) :=
      if_pos ⟨rfl,hne⟩
    rw [hr,hr,hr,hr]
    field_simp [JackLimit.jackBox_ne_zero]
  simp only [rowCell, if_neg (show ¬(i=t ∧ (i,k) ≠ (t,j)) from fun e => hi e.1),
    div_one,mul_one]
  by_cases hk : k = j
  · subst k
    simp [cf,mem_colNotRow,m.before.col,r.before.col,m.col,r.col]
  have hb {σ δ : YoungDiagram} (g : Cut σ δ (t,j)) :
      jackBox α σ (i,k) = jackBox α δ (i,k) := by
    simp only [jackBox,mem_cells,g.mem,hne,ne_eq,not_false_eq_true,true_and,
      jackLower,jackUpper,arm,leg,g.row_eq hi,g.col_eq hk]
  simp only [cf,mem_colNotRow,r.row_eq hi,m.row_eq hi,m.col_eq hk,r.col_eq hk,hb m,hb r]

/-- A Pieri transition changes by a ratio of endpoint corrections. -/
theorem pieri_cut (m : Cut μ η b) (r : Cut ρ τ b) (h : μ ≤ ρ) :
    jackVPieriCoeff α μ ρ * (rowProd b μ / rowProd b ρ) =
      jackVPieriCoeff α η τ * (rowProd b η / rowProd b τ) := by
  have H : ∏ c ∈ ρ.cells, cf μ ρ c = ∏ c ∈ τ.cells, cf μ ρ c := by
    have hb : cf μ ρ b = 1 := by
      rcases b with ⟨i,k⟩
      simp [cf,mem_colNotRow,m.before.col,r.before.col]
    conv_lhs => rw [← r.insert,prod_insert r.absent,hb,one_mul]
  have hx := row_pad (b := b) h (m.corner.1.trans r.corner.1.symm)
  have hy := row_pad (b := b) ((m.le_iff r).mp h)
    (by rcases b with ⟨i,k⟩; exact m.row.trans r.row.symm)
  rw [JackWindow.pieri_cf, JackWindow.pieri_cf,H,hx,hy,rowProd,rowProd,
    ← r.insert,prod_insert r.absent,prod_insert r.absent]
  simp only [rowCell,ne_eq,not_true_eq_false,and_false,↓reduceIte,one_mul]
  rw [← prod_div_distrib,← prod_div_distrib,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun _ hc => cf_cut m r h hc

end ShiftedJack
