import StanleyConj.GenKTT

/-!
# Complementary positions for the transpose of a Horn partition

Let `I` be a set of `a` labels less than `n = b + a`. We prove that the other `b` labels are the
positions, in the sense of Schubert calculus, of the transpose of the Horn partition `hornPart I`.
This is the index calculation in `notes/geometric_ktt/horn_separation.md`, §4, “The global
incidence plane”. For each label outside `I`, the corresponding row of the transpose counts the
members of `I` after it. `GenKTTTangentSplit` uses this result to apply Fulton's theorem on
Schubert intersections to the complementary rows.

Fulton, *Eigenvalues, invariant factors, highest weights, and Schubert calculus*,
[arXiv:math/9908012v3, (21), p. 16](https://arxiv.org/pdf/math/9908012v3#page=16), uses one-based
positions for an `n`-plane in dimension `m`. Here the plane has dimension `b`, the ambient
dimension is `n = b + a`, and both indices start at zero.
-/

open Finset

namespace UnionCorr.KTT

/-- The zero-based rank of a selected position counts earlier selected positions. -/
private theorem hornPart_rank (I : Finset ℕ) (k : Fin I.card) :
    (I ∩ range (I.orderEmbOfFin rfl k)).card = k.val := by
  have he : I ∩ range (I.orderEmbOfFin rfl k) = (Iio k).image (I.orderEmbOfFin rfl) := by
    ext x
    rw [mem_inter, mem_range, mem_image]
    constructor
    · rintro ⟨hx, hlt⟩
      have hmem : x ∈ Set.range (I.orderEmbOfFin rfl) := by simpa using hx
      obtain ⟨l, rfl⟩ := hmem
      exact ⟨l, mem_Iio.mpr ((I.orderEmbOfFin rfl).lt_iff_lt.mp hlt), rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨orderEmbOfFin_mem _ _ _, (I.orderEmbOfFin rfl).strictMono (mem_Iio.mp hl)⟩
  rw [he, card_image_of_injective _ (I.orderEmbOfFin rfl).injective, Fin.card_Iio]

/-- Subtracting the rank from each sorted entry counts the earlier omitted positions. -/
private theorem hornPart_entries (I : Finset ℕ) :
    (I.sort (· ≤ ·)).mapIdx (fun k x => x - k) =
      (I.sort (· ≤ ·)).map (fun x => (range x \ I).card) := by
  apply List.ext_getElem (by simp)
  intro k hk _
  simp only [List.length_mapIdx, length_sort] at hk
  rw [List.getElem_mapIdx, List.getElem_map, card_sdiff, card_range]
  have he := hornPart_rank I ⟨k, hk⟩
  rw [orderEmbOfFin_apply] at he
  exact congrArg (_ - ·) he.symm

/-- Column height counts row lengths greater than the column index, even when the
list of lengths includes zero rows. -/
private theorem colLen_ofRowLens_count (w : List ℕ) (hw : w.SortedGE) (j : ℕ) :
    (YoungDiagram.ofRowLens w hw).colLen j =
      ((w : Multiset ℕ).map fun n => if j < n then 1 else 0).sum := by
  have hget : univ.val.map w.get = (w : Multiset ℕ) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  rw [← hget, Multiset.map_map, ← sum_eq_multiset_sum, Function.comp_def, ← card_filter]
  conv_lhs => rw [← card_range (YoungDiagram.colLen _ j)]
  symm
  refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
  · intro i hi
    exact mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_ofRowLens.mpr ⟨i.isLt, (mem_filter.mp hi).2⟩))
  · intro i hi
    obtain ⟨hiw, hrow⟩ := YoungDiagram.mem_ofRowLens.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (mem_range.mp hi))
    exact ⟨⟨i, hiw⟩, mem_filter.mpr ⟨mem_univ _, hrow⟩, rfl⟩

/-- Column `j` of the Horn partition counts the selected positions with more than
`j` earlier omitted positions. -/
theorem colLen_hornPart (I : Finset ℕ) (j : ℕ) :
    (hornPart I).colLen j = (I.filter fun x => j < (range x \ I).card).card := by
  rw [hornPart, colLen_ofRowLens_count, Multiset.sort_eq, hornPart_entries,
    ← Multiset.map_coe, sort_eq, Multiset.map_map, card_filter, sum_eq_multiset_sum]
  rfl

/-- At an omitted position `i`, the number of earlier omissions increases strictly
when we pass from `i` to any later position, since `i` itself then contributes. -/
private theorem omitted_rank_lt_iff {I : Finset ℕ} {i : ℕ} (hi : i ∉ I) (x : ℕ) :
    (range i \ I).card < (range x \ I).card ↔ i < x := by
  constructor
  · contrapose!
    exact fun h => card_le_card (sdiff_subset_sdiff_left I (range_subset_range.mpr h))
  · intro h
    apply card_lt_card
    rw [ssubset_iff_of_subset (sdiff_subset_sdiff_left I (range_subset_range.mpr h.le))]
    exact ⟨i, mem_sdiff.mpr ⟨mem_range.mpr h, hi⟩, fun h' =>
      (lt_irrefl i) (mem_range.mp (mem_sdiff.mp h').1)⟩

/-- Let `i` be a label outside `I`. The row of the transposed Horn partition whose number is the
number of labels outside `I` less than `i` has length the number of elements of `I` greater than
`i`. This does not depend on the ambient dimension. -/
theorem hornPart_transpose_rowLen {I : Finset ℕ} {i : ℕ} (hi : i ∉ I) :
    (hornPart I).transpose.rowLen (range i \ I).card = (I \ range i).card := by
  rw [YoungDiagram.rowLen_transpose, colLen_hornPart]
  congr 1
  ext x
  rw [mem_filter, omitted_rank_lt_iff hi, mem_sdiff, mem_range, not_lt]
  exact ⟨fun h => ⟨h.1, h.2.le⟩,
    fun h => ⟨h.1, lt_of_le_of_ne h.2 fun he => hi (he ▸ h.1)⟩⟩

/-- For a set `I` of `a` labels less than `n = b + a`, the transpose of the Horn partition fits in
`b` rows and `a` columns. Its positions in Fulton's equation (21) are the labels less than `n`
outside `I`, with both indices starting at zero. -/
theorem hornPart_transpose_positions {n a b : ℕ} {I : Finset ℕ}
    (hI : I ⊆ range n) (ha : a = I.card) (hn : b + a = n) :
    (hornPart I).transpose.length ≤ b ∧
    (hornPart I).transpose.rowLen 0 ≤ a ∧
    ∀ i ∈ range n \ I, (hornPart I).transpose.rowLen (range i ∩ (range n \ I)).card + i =
      a + (range i ∩ (range n \ I)).card := by
  refine ⟨?_, ?_, ?_⟩
  · rw [YoungDiagram.length, YoungDiagram.colLen_transpose]
    by_contra! h
    have hpos : 0 < (hornPart I).colLen b :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h)
    rw [colLen_hornPart, card_pos] at hpos
    obtain ⟨x, hx⟩ := hpos
    obtain ⟨hxI, hgt⟩ := mem_filter.mp hx
    have hle := card_le_card (sdiff_subset_sdiff_left I
      (range_subset_range.mpr (mem_range.mp (hI hxI)).le))
    rw [card_sdiff_of_subset hI, card_range] at hle
    omega
  · rw [YoungDiagram.rowLen_transpose, colLen_hornPart, ha]
    exact card_le_card (filter_subset _ _)
  · intro i hi
    obtain ⟨hin, hiI⟩ := mem_sdiff.mp hi
    rw [← inter_sdiff_assoc, inter_eq_left.mpr (range_subset_range.mpr (mem_range.mp hin).le),
      hornPart_transpose_rowLen hiI, ha]
    have h := card_sdiff_add_card_inter (range i) I
    rw [card_range, inter_comm] at h
    have h' := card_sdiff_add_card_inter I (range i)
    omega

end UnionCorr.KTT
