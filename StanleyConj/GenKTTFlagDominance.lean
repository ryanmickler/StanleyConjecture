import StanleyConj.GenKTTFlagCut

/-!
# Equality in the column bounds for a flag allocation

This is the comparison in `notes/geometric_ktt/horn_separation.md`, §5, after the jumps of the
incidence plane have been distributed over the terminal pieces. Let `Y` be the prescribed factor,
and let rows be selected on every piece by a `FlagCut`. Suppose that in every column the selected
input rows of all pieces together are at least as many as those of `Y`, and that the selected
output rows are at most as many as those of `Y`. Adding these bounds over all columns, and using
(7) on every piece and the size equality for `Y`, forces equality in every column. It also forces
equality in (7) on every piece.
-/

open Finset Filter

namespace UnionCorr.KTT

open Perturb

/-- Summing column heights counts every cell once whenever the cutoff
includes the entire first row. -/
private theorem sum_columns_of_width_le (ρ : YoungDiagram) {n : ℕ} (hn : ρ.rowLen 0 ≤ n) :
    ∑ j ∈ range n, ρ.colLen j = ρ.size := by
  simpa only [YoungDiagram.size_transpose, YoungDiagram.rowLen_transpose] using
    (ρ.transpose.size_eq_sum_range (n := n) (by rwa [YoungDiagram.colLen_transpose])).symm

/-- The total length of the rows of `ρ` with labels in `K` is the size of the diagram
`subRows ρ K`. Labels of padded zero rows contribute nothing. -/
theorem Perturb.total_eq_size_subRows (ρ : YoungDiagram) (K : Finset ℕ) :
    total ρ K = ((subRows ρ K).size : ℤ) := by
  have hc (j : ℕ) : (subRows ρ K).colLen j =
      ∑ i ∈ K, if j < ρ.rowLen i then 1 else 0 := by
    rw [colLen_subRows, inter_comm, ← filter_mem_eq_inter, card_filter]
    simp only [mem_range, TanChar.lt_rowLen_iff]
  have hr (i : ℕ) : (∑ j ∈ range (ρ.rowLen 0), if j < ρ.rowLen i then 1 else 0) =
      ρ.rowLen i := by
    have h := range_subset_range.mpr (ρ.rowLen_anti 0 i (Nat.zero_le i))
    have e := congrArg Finset.card (inter_eq_right.mpr h)
    rw [← filter_mem_eq_inter, card_filter, card_range] at e
    simpa only [mem_range] using e
  rw [← sum_columns_of_width_le _ (rowLen_zero_subRows_le ρ K)]
  simp_rw [hc]
  rw [sum_comm]
  simp only [hr, Nat.cast_sum, total]

/-- On one piece, the signed sum `gap` is the sum of the sizes of the two selected inputs minus
the size of the selected output. -/
theorem FlagCut.gap_eq_sizes (p : FlagCut) :
    gap p.U p.S = (p.B.1.size : ℤ) + p.B.2.1.size - p.B.2.2.size := by
  rw [gap, total_eq_size_subRows, total_eq_size_subRows, total_eq_size_subRows]
  rfl

/-- For a single diagram the partial sums of column heights eventually
equal its size. -/
private theorem eventually_sum_columns (ρ : YoungDiagram) :
    ∀ᶠ n in atTop, ∑ j ∈ range n, ρ.colLen j = ρ.size :=
  (eventually_ge_atTop (ρ.rowLen 0)).mono fun _ hn => sum_columns_of_width_le ρ hn

/-- A sufficiently large cutoff counts all selected cells on a given
side, with repetitions in the list counted separately. -/
private theorem eventually_sum_selected (l : List FlagCut) (D : FlagCut → YoungDiagram) :
    ∀ᶠ n in atTop, (∑ j ∈ range n, (l.map fun p => (D p).colLen j).sum) =
      (l.map fun p => (D p).size).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    filter_upwards [eventually_sum_columns (D p), ih] with n hp hl
    simp only [List.map_cons, List.sum_cons, sum_add_distrib, hp, hl]

/-- Column dominance implies size dominance. At equal sizes every column
bound is sharp, by summing beyond any given column and both widths. -/
private theorem compare_columns {f g : ℕ → ℕ} {a b : ℕ}
    (hf : ∀ᶠ n in atTop, ∑ j ∈ range n, f j = a)
    (hg : ∀ᶠ n in atTop, ∑ j ∈ range n, g j = b)
    (hle : ∀ j, f j ≤ g j) : a ≤ b ∧ (a = b → ∀ j, f j = g j) := by
  obtain ⟨n, hn, hn'⟩ := (hf.and hg).exists
  refine ⟨hn ▸ hn' ▸ sum_le_sum (s := range n) (fun j _ => hle j), ?_⟩
  intro he j
  obtain ⟨m, hm, hm', hj⟩ := (hf.and (hg.and (eventually_gt_atTop j))).exists
  exact (sum_eq_sum_iff_of_le (s := range m) (fun k _ => hle k)).mp
    (hm.trans (he.trans hm'.symm)) j (mem_range.mpr hj)

/-- Inequality (7) adds over all cuts. Equality in the resulting size
bound forces each nonpositive gap to vanish. -/
private theorem selected_size_bound (l : List FlagCut) :
    (l.map fun p => p.B.1.size).sum + (l.map fun p => p.B.2.1.size).sum ≤
      (l.map fun p => p.B.2.2.size).sum ∧
    ((l.map fun p => p.B.1.size).sum + (l.map fun p => p.B.2.1.size).sum =
      (l.map fun p => p.B.2.2.size).sum → ∀ p ∈ l, gap p.U p.S = 0) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hle, he⟩ := ih
    have hp := p.gap_le
    have hg := p.gap_eq_sizes
    simp only [List.map_cons, List.sum_cons, List.forall_mem_cons]
    exact ⟨by omega, fun h => ⟨by omega, he (by omega)⟩⟩

/-- Let `Y` satisfy `|λ| = |μ| + |ν|`. Suppose that in every column the selected rows of all
pieces are together at least as many as those of `Y` on both inputs, and at most as many on the
output. Then `Y` is the row union of the selected triples. Every piece attains equality in (7), so
`FlagCut.split` applies to each of them. -/
theorem FlagCut.rowUnion_of_dominance (l : List FlagCut) (Y : Triple)
    (hs : Y.2.2.size = Y.1.size + Y.2.1.size)
    (hμ : ∀ j, Y.1.colLen j ≤ (l.map fun p => p.B.1.colLen j).sum)
    (hν : ∀ j, Y.2.1.colLen j ≤ (l.map fun p => p.B.2.1.colLen j).sum)
    (hl : ∀ j, (l.map fun p => p.B.2.2.colLen j).sum ≤ Y.2.2.colLen j) :
    RowUnion Y (l.map FlagCut.B) ∧ ∀ p ∈ l, gap p.U p.S = 0 := by
  obtain ⟨h₁, e₁⟩ := compare_columns (eventually_sum_columns Y.1)
    (eventually_sum_selected l fun p => p.B.1) hμ
  obtain ⟨h₂, e₂⟩ := compare_columns (eventually_sum_columns Y.2.1)
    (eventually_sum_selected l fun p => p.B.2.1) hν
  obtain ⟨h₃, e₃⟩ := compare_columns (eventually_sum_selected l fun p => p.B.2.2)
    (eventually_sum_columns Y.2.2) hl
  obtain ⟨hb, he⟩ := selected_size_bound l
  refine ⟨?_, he (by omega)⟩
  simp only [RowUnion, List.map_map]
  exact ⟨e₁ (by omega), e₂ (by omega), fun j => (e₃ (by omega) j).symm⟩

end UnionCorr.KTT
