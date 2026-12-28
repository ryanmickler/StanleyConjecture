import StanleyConj.GenKTTFlagIncidence
import StanleyConj.GenKTTFlagDominance

/-!
# Column equality for transverse flags in a padded rectangle

This module treats row flags which are transverse to some column flag, as in
`notes/geometric_ktt/horn_separation.md`, §§4–5. An incidence plane whose jumps are no later than
prescribed selects at least the prescribed number of rows in each input column and at most the
prescribed number in each output column. When the prescribed triple has matching sizes, inequality
(7) turns these bounds into equalities (`SupportedBox.fac1_eq_of_transverse`). The rectangle may
be larger than the diagrams in both directions.
-/

namespace UnionCorr.KTT

open StanleySmooth StanleySmooth.Horn StanleySmooth.Horn.Flags Perturb

variable {T : Triple} {n w k : ℕ} {F : Frames (Fin n)} {G : Frames (Fin w)}
  {S : Fin 3 → Finset ℕ} {W : Submodule ℂ (Fin n → ℂ)}

/-- The diagram of the cells of `ρ` in the `n × w` rectangle. The flag equations involve only
these cells. -/
private def inRectangle (n w : ℕ) (ρ : YoungDiagram) : YoungDiagram where
  cells := ρ.cells.filter (fun c => c.1 < n ∧ c.2 < w)
  isLowerSet := by
    intro a b hab hb
    obtain ⟨hb, hi, hj⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨ρ.isLowerSet hab hb, hab.1.trans_lt hi, hab.2.trans_lt hj⟩

/-- A cell belongs to the restriction exactly when it lies in the diagram and in the rectangle. -/
private theorem mem_inRectangle {ρ : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ inRectangle n w ρ ↔ (i, j) ∈ ρ ∧ i < n ∧ j < w :=
  Finset.mem_filter

/-- The restriction is contained in the original diagram and fits the
rectangle, including when one bound is zero. -/
private theorem inRectangle_bounds (n w : ℕ) (ρ : YoungDiagram) :
    inRectangle n w ρ ≤ ρ ∧ Fits n w (inRectangle n w ρ) := by
  refine ⟨fun _ hc => (mem_inRectangle.mp hc).1, ?_, ?_⟩
  · change (inRectangle n w ρ).colLen 0 ≤ n
    by_contra! h
    exact lt_irrefl n (mem_inRectangle.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)).2.1
  · by_contra! h
    exact lt_irrefl w (mem_inRectangle.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h)).2.2

/-- Inclusion of finite diagrams forces equality if the larger diagram
has no more cells than the smaller one. -/
private theorem diagram_eq_of_le {ρ σ : YoungDiagram} (h : ρ ≤ σ) (hs : σ.size ≤ ρ.size) :
    ρ = σ :=
  YoungDiagram.ext (Finset.eq_of_subset_of_card_le (YoungDiagram.cells_subset_iff.mpr h) hs)

/-- If the box pattern of a supported triple has a transverse pair of bases, both inputs fit in
the rectangle. Restricting the inputs to the rectangle does not change the equations. The number
of equations is at least the number of unknowns, so the size identity forces the restrictions to
be the original inputs. `SupportedBox.fits` gives the same bounds without the transverse pair,
using containment in the output. -/
theorem SupportedBox.fits_of_realized (h : SupportedBox T n w) (ht : Realized (T.pattern n w)) :
    Fits n w T.1 ∧ Fits n w T.2.1 ∧ Fits n w T.2.2 := by
  obtain ⟨hm, fm⟩ := inRectangle_bounds n w T.1
  obtain ⟨hn, fn⟩ := inRectangle_bounds n w T.2.1
  have fl : Fits n w T.2.2 := ⟨h.height, h.width⟩
  have he : boxes (Equiv.refl (Fin n)) (Equiv.refl (Fin w))
      (inRectangle n w T.1) (inRectangle n w T.2.1) T.2.2 = T.pattern n w := by
    funext s i j
    cases s <;> simp [Triple.pattern, boxes, mem_inRectangle]
  have hcount := size_le_of_realized (Equiv.refl _) (Equiv.refl _) fm fn fl (he.symm ▸ ht)
  have hsize : T.1.size + T.2.1.size = T.2.2.size := lrCoeff_ne_zero_size h.positive.ne'
  have h₁ : (inRectangle n w T.1).size ≤ T.1.size := Finset.card_le_card hm
  have h₂ : (inRectangle n w T.2.1).size ≤ T.2.1.size := Finset.card_le_card hn
  rw [diagram_eq_of_le hm (by omega)] at fm
  rw [diagram_eq_of_le hn (by omega)] at fn
  exact ⟨fm, fn, fl⟩

/-- Inequality (7) for a supported triple in a rectangle, a transverse pair of bases and
selections adapted to one plane: the selected input rows have total length at most that of the
selected output rows. For width zero all rows are empty. -/
theorem SupportedBox.gap_le_of_transverse (h : SupportedBox T n w)
    (hF : Bases F) (hG : Bases G) (ht : Transverse (T.pattern n w) F G)
    (hs : FlagSelection F S W k) : gap T S ≤ 0 := by
  obtain ⟨fm, fn, fl⟩ := h.fits_of_realized ⟨F, G, hF, hG, ht⟩
  by_cases hw : 0 < w
  · have test : FlagTest T F G :=
      ⟨hw, fm, fn, fl, (lrCoeff_ne_zero_size h.positive.ne').symm, hG, ht⟩
    exact test.gap_le hs
  have hz {ρ : YoungDiagram} (hρ : Fits n w ρ) (K : Finset ℕ) : total ρ K = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi := (ρ.rowLen_anti 0 i (Nat.zero_le _)).trans hρ.2
    omega
  change total T.1 (S 0) + total T.2.1 (S 1) - total T.2.2 (S 2) ≤ 0
  rw [hz fm, hz fn, hz fl, add_zero, sub_zero]

/-- Pointwise column dominance is diagram containment. Consequently it
orders sizes, and the reverse size bound identifies the diagrams. -/
private theorem column_bound {ρ σ : YoungDiagram} (h : ∀ j, ρ.colLen j ≤ σ.colLen j) :
    ρ.size ≤ σ.size ∧ (σ.size ≤ ρ.size → ρ = σ) := by
  have hle : ρ ≤ σ := by
    rintro ⟨i, j⟩ hc
    exact YoungDiagram.mem_iff_lt_colLen.mpr
      ((YoungDiagram.mem_iff_lt_colLen.mp hc).trans_le (h j))
  exact ⟨Finset.card_le_card hle, diagram_eq_of_le hle⟩

/-- Consider a supported triple in a rectangle, a transverse pair of bases and selections adapted
to one plane. Let `Y` be a triple with matching sizes. Suppose that in every column the selected
input rows are at least as many as those of `Y`, and the selected output rows are at most as many.
Then the selected triple equals `Y`. The numbers `n`, `w` and `k` may be zero. -/
theorem SupportedBox.fac1_eq_of_transverse (h : SupportedBox T n w) (Y : Triple)
    (hY : Y.2.2.size = Y.1.size + Y.2.1.size)
    (hF : Bases F) (hG : Bases G) (ht : Transverse (T.pattern n w) F G)
    (hs : FlagSelection F S W k)
    (hμ : ∀ j, Y.1.colLen j ≤ (subRows T.1 (S 0)).colLen j)
    (hν : ∀ j, Y.2.1.colLen j ≤ (subRows T.2.1 (S 1)).colLen j)
    (hl : ∀ j, (subRows T.2.2 (S 2)).colLen j ≤ Y.2.2.colLen j) :
    fac1 T.1 T.2.1 T.2.2 (S 0) (S 1) (S 2) = Y := by
  have hg := h.gap_le_of_transverse hF hG ht hs
  change total T.1 (S 0) + total T.2.1 (S 1) - total T.2.2 (S 2) ≤ 0 at hg
  simp only [total_eq_size_subRows] at hg
  obtain ⟨hm, em⟩ := column_bound hμ
  obtain ⟨hn, en⟩ := column_bound hν
  obtain ⟨ho, eo⟩ := column_bound hl
  exact Prod.ext (em (by omega)).symm (Prod.ext (en (by omega)).symm (eo (by omega)))

end UnionCorr.KTT
