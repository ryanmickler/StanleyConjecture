import StanleyConj.ShiftedIncidence

/-!
# Directions transverse to the union tangent

At a fixed arm and leg, each prescribed row or column contains at most
one cell of that type. Its chart tangent is detected by the reduction
of the monomial just beyond its row. We test these reductions at a
common addable position in the three diagrams.
-/

open Module YoungDiagram UnionCorr
open UnionCorr.StanleySmooth UnionCorr.StanleySmooth.Honeycomb
open UnionCorr.WGA UnionCorr.KTT
open scoped Classical

noncomputable section
namespace ShiftedJack.Incidence

variable {μ ν lam ρ : YoungDiagram} {T : Honeycomb.Triple} {t j a l : ℕ}

open Finset

/-- Cells of a prescribed arm and leg satisfying a position constraint. -/
def selected (ρ : YoungDiagram) (R : ℕ × ℕ → Prop) (a l : ℕ) : Finset (Cell ρ) :=
  univ.filter fun c => (ρ.arm c.val, ρ.leg c.val) = (a,l) ∧ R c.val

/-- Positions in the given row. -/
def row (t : ℕ) (c : ℕ × ℕ) : Prop := c.1 = t

/-- Positions in the given column. -/
def col (j : ℕ) (c : ℕ × ℕ) : Prop := c.2 = j

/-- The two endpoints of the hook measured from a selected cell. -/
theorem endpoints {R : ℕ × ℕ → Prop} {c : Cell ρ} (h : c ∈ selected ρ R a l) :
    ρ.rowLen c.val.1 = c.val.2 + a + 1 ∧ ρ.colLen c.val.2 = c.val.1 + l + 1 ∧ R c.val := by
  obtain ⟨e,hr⟩ := (mem_filter.mp h).2
  have h₁ : c.val.2 < ρ.rowLen c.val.1 := mem_iff_lt_rowLen.mp c.property
  have h₂ : c.val.1 < ρ.colLen c.val.2 := mem_iff_lt_colLen.mp c.property
  change (ρ.arm c.val, ρ.leg c.val) = (a,l) at e
  simp only [arm,leg,Prod.mk.injEq] at e
  exact ⟨by omega,by omega,hr⟩

/-- A single row or column determines the cell of a given type. -/
theorem unique {R : ℕ × ℕ → Prop} (hR : (∃ t, R = row t) ∨ (∃ j, R = col j))
    {c d : Cell ρ} (hc : c ∈ selected ρ R a l) (hd : d ∈ selected ρ R a l) : c = d := by
  obtain ⟨h₁,h₂,r⟩ := endpoints hc
  obtain ⟨h₃,h₄,s⟩ := endpoints hd
  apply Subtype.ext
  rcases hR with ⟨t,rfl⟩|⟨j,rfl⟩
  · unfold row at r s
    rw [r] at h₁
    rw [s] at h₃
    exact Prod.ext (by omega) (by omega)
  · unfold col at r s
    rw [r] at h₂
    rw [s] at h₄
    exact Prod.ext (by omega) (by omega)

/-- The last cell in the row and the last in the column of a hook
give a border variable taking value one on its column vector. -/
theorem detect {R : ℕ × ℕ → Prop} {c : Cell ρ} (h : c ∈ selected ρ R a l) :
    ∃ d p : Cell ρ, step .x d.val = (c.val.1,ρ.rowLen c.val.1) ∧
      p.val = (c.val.1+l,c.val.2) ∧ ∃ he : step .x d.val ∉ ρ.cells,
        column ρ a l c.val.2 ⟨(.x,p,d),he⟩ = 1 := by
  obtain ⟨hr,hc,-⟩ := endpoints h
  let d : Cell ρ := ⟨(c.val.1,c.val.2+a), mem_iff_lt_rowLen.mpr (by omega)⟩
  let p : Cell ρ := ⟨(c.val.1+l,c.val.2), mem_iff_lt_colLen.mpr (by omega)⟩
  have he : step .x d.val ∉ ρ.cells := fun g => by
    have := mem_iff_lt_rowLen.mp g
    simp only [d] at this
    omega
  refine ⟨d,p,by simp [step,d,hr],rfl,he,?_⟩
  simp [column,moved,step,d,p,add_assoc]

variable {R : ℕ × ℕ → Prop} {k : ℕ}

/-- Use the one column direction when the constraint selects a cell,
and the zero subspace otherwise. -/
def probe (ρ : YoungDiagram) (R : ℕ × ℕ → Prop) (a l k : ℕ) :=
  if (selected ρ R a l).Nonempty then Submodule.span ℂ {column ρ a l k}
  else (⊥ : Submodule ℂ (ChartVar ρ → ℂ))

/-- Each selected cell contributes one dimension in the ambient weight
space, provided its column is k. -/
theorem probe_facts (hR : (∃ t, R = row t) ∨ (∃ j, R = col j))
    (hk : ∀ c ∈ selected ρ R a l, c.val.2 = k) :
    probe ρ R a l k ≤ tanSpace ρ ⊓ wtPiece (chartWt ρ) (lowerWt a l) ∧
      finrank ℂ (probe ρ R a l k) = (selected ρ R a l).card := by
  unfold probe
  by_cases h : (selected ρ R a l).Nonempty
  · rw [if_pos h]
    obtain ⟨c,hc⟩ := h
    rw [← hk c hc]
    obtain ⟨d,p,-,-,he,hu⟩ := detect hc
    have hn : column ρ a l c.val.2 ≠ 0 := fun z => by rw [z] at hu; exact zero_ne_one hu
    obtain ⟨hx,hy,-⟩ := endpoints hc
    have hh : (c.val.1,c.val.2+a) ∈ ρ := mem_iff_lt_rowLen.mpr (by omega)
    have := mem_iff_lt_colLen.mp hh
    rw [finrank_span_singleton hn, Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨⟨column_mem (by omega),column_weight _ _ _ _⟩,
      (card_eq_one.mpr ⟨c,eq_singleton_iff_unique_mem.mpr ⟨hc,fun _ hd => unique hR hd hc⟩⟩).symm⟩
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- A vector in a probe is a multiple of the designated column. -/
theorem multiple {v : ChartVar ρ → ℂ} (h : v ∈ probe ρ R a l k) :
    ∃ x : ℂ, x • column ρ a l k = v := by
  unfold probe at h
  split at h
  · exact Submodule.mem_span_singleton.mp h
  · exact ⟨0,(zero_smul ℂ _).trans (show v = 0 from h).symm⟩

/-- A nonzero probe vector requires a selected cell. -/
theorem hit {v : ChartVar ρ → ℂ} (h : v ∈ probe ρ R a l k) (hv : v ≠ 0) :
    (selected ρ R a l).Nonempty := by
  by_contra he
  rw [probe,if_neg he] at h
  exact hv h

/-- In a row the arm fixes the column of the selected cell. -/
theorem row_index (c : Cell ρ) (h : c ∈ selected ρ (row t) a l) :
    c.val.2 = ρ.rowLen t - 1 - a := by
  obtain ⟨he,-,hr⟩ := endpoints h
  unfold row at hr
  rw [hr] at he
  omega

/-- At the common site the output probe has zero reduction, so the
incidence equation forces the input row probe to vanish. -/
theorem input_zero {ι : ChartVar ρ → TVar μ ν lam} (hι : Input ρ ι)
    (hle : ρ ≤ lam) (hr : ρ.rowLen t = j) (hl : lam.rowLen t = j)
    {v : TVar μ ν lam → ℂ} (hv : v ∈ tanAt (unionIdeal μ ν lam) 0)
    (hi : v ∘ ι ∈ probe ρ (row t) a l (ρ.rowLen t - 1 - a))
    (ho : comp3 v ∈ probe lam (col j) a l j) : v ∘ ι = 0 := by
  by_contra hn
  obtain ⟨c,hc⟩ := hit hi hn
  obtain ⟨d,p,hd,-,he,hu⟩ := detect hc
  obtain ⟨x,hx⟩ := multiple hi
  obtain ⟨y,hy⟩ := multiple ho
  have ht : c.val.1 = t := (endpoints hc).2.2
  rw [ht,hr] at hd
  rw [← row_index c hc] at hx
  let q : Cell lam := ⟨p.val,hle p.property⟩
  let e : Cell lam := ⟨d.val,hle d.property⟩
  have hz : step .x e.val ∉ lam.cells := by
    change step .x d.val ∉ lam.cells
    rw [hd]
    exact fun h => (lt_irrefl j) ((mem_iff_lt_rowLen.mp h).trans_eq hl)
  have H := nested hι p q rfl hz hv
  rw [border ι d p he,border _ e q hz] at H
  change (v ∘ ι) _ = comp3 v _ at H
  rw [← hx,← hy] at H
  change x * (column ρ a l c.val.2 ⟨(.x,p,d),he⟩) = y * (column lam a l j ⟨(.x,q,e),hz⟩) at H
  rw [hu,mul_one] at H
  have hstep : step .x e.val = (t,j) := hd
  simp [column,moved,hstep] at H
  exact hn (hx.symm.trans (by rw [H,zero_smul]))

/-- Once the first input vanishes the output probe vanishes too.
The target at the top of the common column belongs to both diagrams. -/
theorem output_zero (hr : μ.colLen j = lam.colLen j)
    {v : TVar μ ν lam → ℂ} (hv : v ∈ tanAt (unionIdeal μ ν lam) 0)
    (hi : comp1 v = 0) (ho : comp3 v ∈ probe lam (col j) a l j) :
    comp3 v = 0 := by
  by_contra hn
  obtain ⟨c,hc⟩ := hit ho hn
  obtain ⟨d,q,-,hq,he,hu⟩ := detect hc
  obtain ⟨x,hx⟩ := multiple ho
  have hj : c.val.2 = j := (endpoints hc).2.2
  rw [hj] at hq hu
  have hp : q.val ∈ μ := by
    have h := q.property
    rw [hq] at h ⊢
    exact mem_iff_lt_colLen.mpr (hr.symm ▸ mem_iff_lt_colLen.mp h)
  have H := nested (first μ ν lam) ⟨q.val,hp⟩ q rfl he hv
  rw [linear_zero _ _ _ hi,border _ d q he] at H
  change 0 = comp3 v _ at H
  rw [← hx] at H
  change 0 = x * (column lam a l j ⟨(.x,q,d),he⟩) at H
  rw [hu,mul_one] at H
  exact hn (hx.symm.trans (by rw [← H,zero_smul]))

end ShiftedJack.Incidence
