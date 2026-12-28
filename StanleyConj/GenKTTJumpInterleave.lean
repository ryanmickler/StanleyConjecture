import StanleyConj.GenKTTJumpColumns
import StanleyConj.GenKTTFlagIncidence

/-!
# Interleaving a prescribed plane's jumps with the complementary rows

For the restriction (8) in `notes/geometric_ktt/horn_separation.md`, §4, “Injection and the common
summand”, we need a `FlagSplit` whose first block consists of the rows at which a given incidence
plane has jumps. Among rows of equal length these jumps may differ from the rows chosen by the
fixed shuffle of `GenKTTFlagInterleave`. We therefore enumerate the jumps and the other rows
separately, each in diagram order. The complement is taken among all `b + a` rows, including
padded zero rows.

The construction needs the plane, the triple which it selects and the row union. It does not use a
support hypothesis or incidence planes for other flags. On the output side the pattern tests the
complement of the diagram, and `jumpRows` already takes the reversal of the flag into account.
-/

noncomputable section

namespace UnionCorr.KTT

open Finset Module YoungDiagram StanleySmooth.Horn.Flags

variable {n b a : ℕ} {A : Finset ℕ}

/-- The row of rank `i` in `A` is below `k` exactly when more than `i`
selected labels are below `k`. -/
private theorem orderEmbOfFin_lt_iff_card (hc : A.card = b) (i : Fin b) (k : ℕ) :
    A.orderEmbOfFin hc i < k ↔ i.val < (range k ∩ A).card := by
  let e := A.orderEmbOfFin hc
  have he : range (e i) ∩ A = (Iio i).image e := by
    ext x
    rw [mem_inter, mem_range, mem_image]
    constructor
    · rintro ⟨hlt, hx⟩
      obtain ⟨j, rfl⟩ : ∃ j, e j = x := by
        change x ∈ Set.range e
        rwa [show Set.range e = (A : Set ℕ) from A.range_orderEmbOfFin hc]
      exact ⟨j, mem_Iio.mpr (e.lt_iff_lt.mp hlt), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨e.strictMono (mem_Iio.mp hj), A.orderEmbOfFin_mem hc j⟩
  have hi : (range (e i) ∩ A).card = i.val := by
    rw [he, card_image_of_injective _ e.injective, Fin.card_Iio]
  rw [← hi]
  constructor
  · intro h
    refine card_lt_card ⟨inter_subset_inter_right (range_subset_range.mpr h.le), ?_⟩
    intro hs
    exact lt_irrefl (e i) (mem_range.mp (mem_inter.mp
      (hs (mem_inter.mpr ⟨mem_range.mpr h, A.orderEmbOfFin_mem hc i⟩))).1)
  · exact fun h => lt_of_not_ge fun hk => h.not_ge
      (card_le_card (inter_subset_inter_right (range_subset_range.mpr hk)))

/-- Row `i` of the diagram of selected rows has the length of the `i`-th selected row of `ρ`, in
increasing order of labels. The labels may include padded zero rows. -/
theorem rowLen_subRows_orderEmbOfFin (ρ : YoungDiagram) (hc : A.card = b) (i : Fin b) :
    (subRows ρ A).rowLen i = ρ.rowLen (A.orderEmbOfFin hc i) := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen, mem_iff_lt_colLen, mem_iff_lt_colLen,
    colLen_subRows, orderEmbOfFin_lt_iff_card]

/-- For `i < a`, row `i` of the diagram of complementary rows has the length of the `i`-th
unselected row of `ρ` with label less than `n`, where `a` is the number of these labels. The
labels may include padded zero rows. If `ρ` has more than `n` rows, the later rows do not affect
these lengths. -/
theorem rowLen_subRowsCompl_orderEmbOfFin (ρ : YoungDiagram)
    (hc : (range n \ A).card = a) (i : Fin a) :
    (subRowsCompl ρ A).rowLen i = ρ.rowLen ((range n \ A).orderEmbOfFin hc i) := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen, mem_iff_lt_colLen, mem_iff_lt_colLen,
    subRowsCompl, colLen_subRows, ← inter_sdiff_assoc,
    inter_eq_left.mpr (range_subset_range.mpr (ρ.colLen_anti 0 j (Nat.zero_le j))),
    orderEmbOfFin_lt_iff_card, ← inter_sdiff_assoc]
  rcases le_total (ρ.colLen j) n with h | h
  · rw [inter_eq_left.mpr (range_subset_range.mpr h)]
  · rw [inter_eq_right.mpr (range_subset_range.mpr h)]
    have hi : i.val < (range n \ A).card := hc.symm ▸ i.isLt
    exact iff_of_true (hi.trans_le
      (card_le_card (sdiff_subset_sdiff_left A (range_subset_range.mpr h)))) hi

/-- Removing the selected labels from all padded labels leaves exactly
the second block, including any of its padded zeros. -/
private theorem card_otherRows (hb : A ⊆ range (b + a)) (hc : A.card = b) :
    (range (b + a) \ A).card = a := by
  rw [card_sdiff_of_subset hb, card_range, hc, Nat.add_sub_cancel_left]

/-- Enumerate a bounded set of row labels as positions in the parent. -/
private def rowPositions (hb : A ⊆ range n) (hc : A.card = b) (i : Fin b) : Fin n :=
  ⟨A.orderEmbOfFin hc i, mem_range.mp (hb (A.orderEmbOfFin_mem hc i))⟩

/-- Interleave exactly the prescribed rows and their complement. Each block
keeps its original order, even when equal lengths occur in both blocks. -/
private def selectionShuffle (hb : A ⊆ range (b + a)) (hc : A.card = b) :
    Fin b ⊕ Fin a ≃ Fin (b + a) :=
  Equiv.ofBijective (Sum.elim (rowPositions hb hc)
    (rowPositions sdiff_subset (card_otherRows hb hc))) (by
    rw [Fintype.bijective_iff_injective_and_card, Sum.elim_injective]
    refine ⟨⟨?_, ?_, ?_⟩, by simp⟩
    · exact fun _ _ he => (A.orderEmbOfFin hc).injective (congrArg Fin.val he)
    · exact fun _ _ he =>
        ((range (b + a) \ A).orderEmbOfFin (card_otherRows hb hc)).injective (congrArg Fin.val he)
    · intro i j he
      have hi : (rowPositions hb hc i).val ∈ A := A.orderEmbOfFin_mem hc i
      rw [he] at hi
      exact (mem_sdiff.mp ((range (b + a) \ A).orderEmbOfFin_mem
        (card_otherRows hb hc) j)).2 hi)

/-- In a row union the selected diagram determines the complementary
diagram column by column. Both enumerations therefore recover the specified
row lengths, with no condition on the relative order at ties. -/
private theorem selectionShuffle_rowLen {τ ρ σ : YoungDiagram}
    (hb : A ⊆ range (b + a)) (hc : A.card = b)
    (hu : ∀ j, τ.colLen j = ρ.colLen j + σ.colLen j) (hs : subRows τ A = ρ) :
    (∀ i : Fin b, τ.rowLen (selectionShuffle hb hc (.inl i)) = ρ.rowLen i) ∧
    (∀ i : Fin a, τ.rowLen (selectionShuffle hb hc (.inr i)) = σ.rowLen i) := by
  have ht : subRowsCompl τ A = σ := by
    have hcol (j : ℕ) : (subRowsCompl τ A).colLen j = σ.colLen j := by
      have he := (colLen_subRows_add τ A j).trans (hu j)
      rw [hs] at he
      exact Nat.add_left_cancel he
    apply YoungDiagram.ext
    ext ⟨i, j⟩
    simp only [mem_cells, mem_iff_lt_colLen, hcol]
  rw [← hs, ← ht]
  exact ⟨fun i => (rowLen_subRows_orderEmbOfFin τ hc i).symm,
    fun i => (rowLen_subRowsCompl_orderEmbOfFin τ (card_otherRows hb hc) i).symm⟩

/-- Let `T` be the row union of `Y` and `X`, and suppose a `b`-dimensional plane `W` selects the
triple `Y` from `T`. Then there is a flag split of the box patterns whose first block consists of
jumps of `W` on every side. The numbers `b` and `a` may be zero. No support hypothesis or bound on
the width is needed. This supplies the split required by `IncidencePlanes`. -/
theorem RowUnion.exists_flagSplit_of_selectedTriple {T Y X : Triple}
    (h : RowUnion T [Y, X]) (w : ℕ) {F : Frames (Fin (b + a))}
    {W : Submodule ℂ (Fin (b + a) → ℂ)} (hF : Bases F) (hW : finrank ℂ W = b)
    (hs : selectedTriple T F W = Y) :
    ∃ D : FlagSplit (T.pattern (b + a) w) (Y.pattern b w) (X.pattern a w),
      ∀ s i, FlagJump W (F s) (boxRowOrder (Equiv.refl _) s) (D.rows s (.inl i)) := by
  have hb := jumpRows_bounded F W
  have hc (t : Fin 3) : (jumpRows F W t).card = b := (jumpRows_card F W hF t).trans hW
  let e (s : Side) := selectionShuffle (hb (flagSide s)) (hc (flagSide s))
  simp only [RowUnion, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  have hμ := selectionShuffle_rowLen (hb 0) (hc 0) h.1 (congrArg Prod.fst hs)
  have hν := selectionShuffle_rowLen (hb 1) (hc 1) h.2.1 (congrArg (fun Z => Z.2.1) hs)
  have hlam := selectionShuffle_rowLen (hb 2) (hc 2) h.2.2 (congrArg (fun Z => Z.2.2) hs)
  refine ⟨⟨finSumFinEquiv, e, ?_, ?_⟩, ?_⟩
  · intro s i j
    cases s <;> simp only [Triple.pattern, boxes, Equiv.refl_apply, e, flagSide,
      mem_iff_lt_rowLen, hμ.1, hν.1, hlam.1]
  · intro s i j
    cases s <;> simp only [Triple.pattern, boxes, Equiv.refl_apply, e, flagSide,
      mem_iff_lt_rowLen, hμ.2, hν.2, hlam.2]
  · intro s i
    apply (mem_jumpRows F W s _).mp
    exact (jumpRows F W (flagSide s)).orderEmbOfFin_mem (hc (flagSide s)) i

end UnionCorr.KTT
