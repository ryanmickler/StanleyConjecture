import StanleyConj.GenKTTJumpSplit
import StanleyConj.GenKTTFlagCount
import StanleyConj.GenKTTFlagInterleave

/-!
# Column counts for the jumps of a split incidence plane

This is the comparison of column counts for two summands in “Simultaneous choice of flags”,
`notes/geometric_ktt/horn_separation.md`, §5. A plane `W` and a triple of row flags select the
rows at which the flags have jumps along `W` (`jumpRows`). In a column of height `k`, the number
of selected rows counts the jumps among the diagram rows `0, …, k - 1`. These rows form a prefix
of the flag on the two inputs. On the output the order is reversed, and the remaining rows form a
prefix.

Replacing `W` by `splitPlane W` keeps the total number of jumps and does not decrease the number
of jumps in any prefix. The column counts can therefore only increase on the inputs and only
decrease on the output. The rows selected by the split plane are the row union of the rows
selected by its two parts. These statements hold for every column, including columns beyond the
width `w` used to form the flag split.
-/

noncomputable section

namespace UnionCorr.KTT

open Module Finset YoungDiagram StanleySmooth.Horn.Flags

variable {n a b : ℕ} {T Y X : Triple}

/-- The labels of the rows at which the flag on side `t` has a jump along `W`. They are zero-based
diagram labels on all three sides, although the output flag reads the rows in reverse order. -/
def jumpRows (F : Frames (Fin n)) (W : Submodule ℂ (Fin n → ℂ)) (t : Fin 3) : Finset ℕ :=
  let s := ![Side.left, Side.right, Side.out] t
  (flagJumpsBefore W (F s) (boxRowOrder (Equiv.refl _) s) n).image Fin.val

/-- The triple of selected rows: each diagram of `T` restricted to the rows at which its flag has
a jump along `W`. -/
def selectedTriple (T : Triple) (F : Frames (Fin n)) (W : Submodule ℂ (Fin n → ℂ)) : Triple :=
  fac1 T.1 T.2.1 T.2.2 (jumpRows F W 0) (jumpRows F W 1) (jumpRows F W 2)

section Selection

variable (F : Frames (Fin n)) (W : Submodule ℂ (Fin n → ℂ))

/-- On the side `s`, `jumpRows` is the set of labels of all jumps of the flag `F s` in its box row
order. -/
theorem jumpRows_flagSide (s : Side) :
    jumpRows F W (flagSide s) =
      (flagJumpsBefore W (F s) (boxRowOrder (Equiv.refl _) s) n).image Fin.val := by
  cases s <;> rfl

/-- The label of a row belongs to `jumpRows` exactly when the flag has a jump at that row. -/
theorem mem_jumpRows (s : Side) (i : Fin n) :
    i.val ∈ jumpRows F W (flagSide s) ↔
      FlagJump W (F s) (boxRowOrder (Equiv.refl _) s) i := by
  rw [jumpRows_flagSide, mem_image]
  simp [Fin.val_inj, mem_flagJumpsBefore]

/-- All selected labels are less than `n`. -/
theorem jumpRows_bounded (t : Fin 3) : jumpRows F W t ⊆ range n := by
  intro j hj
  obtain ⟨i, _, rfl⟩ := mem_image.mp hj
  exact mem_range.mpr i.isLt

/-- If the three frames are bases, each of the three sets of jumps has `dim W` elements. -/
theorem jumpRows_card (hF : Bases F) (t : Fin 3) : (jumpRows F W t).card = finrank ℂ W := by
  unfold jumpRows
  dsimp only
  rw [card_image_of_injective _ Fin.val_injective]
  exact card_flagJumpsBefore_all W _ _ (hF _)

/-- If the three frames are bases, the jumps of `W` form a `FlagSelection`, so inequality (7)
applies to them. At each jump the row vector lies in `W` after adding a combination of earlier
vectors. -/
theorem flagSelection_jumpRows (hF : Bases F) :
    FlagSelection F (jumpRows F W) W (finrank ℂ W) := by
  refine FlagSelection.of_add_mem (jumpRows_bounded F W) (jumpRows_card F W hF) rfl ?_
  intro s i hi
  obtain ⟨z, hz, hw⟩ := ((mem_jumpRows F W s i).mp hi).exists_correction
  refine ⟨z, ?_, hw⟩
  cases s <;> exact hz

/-- Count a column of a selected diagram by filtering the full set of
flag jumps on the original row labels. -/
private theorem colLen_jumpRows_filter (s : Side) (ρ : YoungDiagram) (j : ℕ) :
    (subRows ρ (jumpRows F W (flagSide s))).colLen j =
      ((flagJumpsBefore W (F s) (boxRowOrder (Equiv.refl _) s) n).filter
        (fun i => i.val < ρ.colLen j)).card := by
  rw [colLen_subRows, jumpRows_flagSide, inter_comm, ← filter_mem_eq_inter, filter_image,
    card_image_of_injective _ Fin.val_injective]
  simp only [mem_range]

/-- On either input, the number of selected rows reaching column `j` is the number of jumps among
the first `ρ.colLen j` rows of the flag. -/
theorem colLen_jumpRows_input (s : Side) (hs : s ≠ .out) (ρ : YoungDiagram) (j : ℕ) :
    (subRows ρ (jumpRows F W (flagSide s))).colLen j =
      (flagJumpsBefore W (F s) (boxRowOrder (Equiv.refl _) s) (ρ.colLen j)).card := by
  rw [colLen_jumpRows_filter]
  congr 1
  ext i
  rw [mem_filter, mem_flagJumpsBefore, mem_flagJumpsBefore, and_iff_right (Fin.isLt _)]
  cases s with
  | left | right => exact and_comm
  | out => exact (hs rfl).elim

/-- On the output, the number of selected rows reaching column `j` and the number of jumps among
the first `n - ρ.colLen j` rows of the reversed flag add up to `dim W`. If the column has at least
`n` rows, the second number is zero. -/
theorem colLen_jumpRows_output (hF : Bases F) (ρ : YoungDiagram) (j : ℕ) :
    (subRows ρ (jumpRows F W (flagSide .out))).colLen j +
      (flagJumpsBefore W (F .out) (boxRowOrder (Equiv.refl _) .out) (n - ρ.colLen j)).card =
        finrank ℂ W := by
  let e := boxRowOrder (Equiv.refl (Fin n)) .out
  have h : flagJumpsBefore W (F .out) e (n - ρ.colLen j) =
      (flagJumpsBefore W (F .out) e n).filter (fun i => ¬ i.val < ρ.colLen j) := by
    ext i
    rw [mem_filter, mem_flagJumpsBefore, mem_flagJumpsBefore, and_iff_right (e i).isLt, and_comm]
    have hi : (e i).val < n - ρ.colLen j ↔ ¬ i.val < ρ.colLen j := by
      change i.rev.val < n - ρ.colLen j ↔ _
      rw [Fin.val_rev]
      omega
    rw [hi]
  rw [colLen_jumpRows_filter, h, card_filter_add_card_filter_not]
  exact card_flagJumpsBefore_all W _ _ (hF .out)

/-- A selected column counts exactly the jumps occurring at rows long enough
to meet that column. This expression can be reindexed by the row shuffle. -/
private theorem colLen_jumpRows_sum (s : Side) (ρ : YoungDiagram) (j : ℕ) :
    (subRows ρ (jumpRows F W (flagSide s))).colLen j =
      ∑ i : Fin n, if j < ρ.rowLen i ∧ i.val ∈ jumpRows F W (flagSide s) then 1 else 0 := by
  rw [colLen_subRows, Fin.sum_univ_eq_sum_range
    (fun i => if j < ρ.rowLen i ∧ i ∈ jumpRows F W (flagSide s) then (1 : ℕ) else 0),
    sum_boole, Nat.cast_id]
  congr 1
  ext i
  simp only [mem_inter, mem_filter, mem_range, ← mem_iff_lt_rowLen, mem_iff_lt_colLen]
  exact ⟨fun h => ⟨mem_range.mp (jumpRows_bounded F W _ h.2), h⟩, fun h => h.2⟩

end Selection

namespace FlagSplit

variable {κ : Type} {P : Pattern (Fin n) κ} {U : Pattern (Fin b) κ} {V : Pattern (Fin a) κ}
  (D : FlagSplit P U V) (F : Frames (Fin b)) (G : Frames (Fin a))
  (W : Submodule ℂ (Fin n → ℂ))

/-- Splitting the plane can only increase the selected column heights on
the inputs, since each such column counts a flag prefix. -/
theorem colLen_jumpRows_input_le (s : Side) (hs : s ≠ .out) (ρ : YoungDiagram) (j : ℕ) :
    (subRows ρ (jumpRows (D.join F G) W (flagSide s))).colLen j ≤
      (subRows ρ (jumpRows (D.join F G) (D.splitPlane W) (flagSide s))).colLen j := by
  rw [colLen_jumpRows_input _ _ s hs, colLen_jumpRows_input _ _ s hs]
  exact D.card_flagJumpsBefore_le_splitPlane W F G s _ _

/-- Splitting can only decrease selected output heights. Both full jump
sets have the same cardinality, and the complementary prefix grows. -/
theorem colLen_jumpRows_output_le (hF : Bases F) (hG : Bases G) (ρ : YoungDiagram) (j : ℕ) :
    (subRows ρ (jumpRows (D.join F G) (D.splitPlane W) (flagSide .out))).colLen j ≤
      (subRows ρ (jumpRows (D.join F G) W (flagSide .out))).colLen j := by
  have hb := D.join_bases hF hG
  have h₁ := colLen_jumpRows_output _ W hb ρ j
  have h₂ := colLen_jumpRows_output _ (D.splitPlane W) hb ρ j
  rw [D.finrank_splitPlane] at h₂
  have hle := D.card_flagJumpsBefore_le_splitPlane W F G .out
    (boxRowOrder (Equiv.refl _) .out) (n - ρ.colLen j)
  omega

/-- The number of rows selected by the split plane in column `j` is the sum of the numbers
selected by its two parts. The hypotheses are that the interleaving preserves the order of both
lists and the row lengths. The column need not lie within the width of the pattern. -/
theorem colLen_jumpRows_splitPlane (s : Side)
    (hm : StrictMono (fun i => D.rows s (.inl i)) ∧ StrictMono (fun j => D.rows s (.inr j)))
    {τ ρ σ : YoungDiagram}
    (hl : ∀ i, τ.rowLen (D.rows s (.inl i)) = ρ.rowLen i)
    (hr : ∀ i, τ.rowLen (D.rows s (.inr i)) = σ.rowLen i) (j : ℕ) :
    (subRows τ (jumpRows (D.join F G) (D.splitPlane W) (flagSide s))).colLen j =
      (subRows ρ (jumpRows F (D.leftPlane W) (flagSide s))).colLen j +
      (subRows σ (jumpRows G (D.rightPlane W) (flagSide s))).colLen j := by
  obtain ⟨h₁, h₂⟩ := D.flagJump_splitPlane_box_iff W F G s hm
  rw [colLen_jumpRows_sum, colLen_jumpRows_sum, colLen_jumpRows_sum,
    ← Equiv.sum_comp (D.rows s), Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl fun i _ => ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    rw [hl, mem_jumpRows, mem_jumpRows, h₁]
  · refine sum_congr rfl fun i _ => ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    rw [hr, mem_jumpRows, mem_jumpRows, h₂]

end FlagSplit

namespace RowUnion

variable (h : RowUnion T [Y, X]) (hn : n = b + a)
  (hY : Y.1.length ≤ b ∧ Y.2.1.length ≤ b ∧ Y.2.2.length ≤ b)
  (hX : X.1.length ≤ a ∧ X.2.1.length ≤ a ∧ X.2.2.length ≤ a)
  (w : ℕ) (F : Frames (Fin b)) (G : Frames (Fin a)) (W : Submodule ℂ (Fin n → ℂ))

/-- For the interleaving of a row union, the triple selected by the split plane is the row union
of the triples selected by its two parts. The frames need not be bases. -/
theorem selectedTriple_splitPlane :
    let D := h.flagSplit hn hY hX w
    RowUnion (selectedTriple T (D.join F G) (D.splitPlane W))
      [selectedTriple Y F (D.leftPlane W), selectedTriple X G (D.rightPlane W)] := by
  intro D
  have hμ := rowShuffle_rowLen (τ := T.1) hn hY.1 hX.1 (by simpa using h.1)
  have hν := rowShuffle_rowLen (τ := T.2.1) hn hY.2.1 hX.2.1 (by simpa using h.2.1)
  have hlam := rowShuffle_rowLen (τ := T.2.2) hn hY.2.2 hX.2.2 (by simpa using h.2.2)
  have hm := h.flagSplit_strictMono hn hY hX w
  simp only [RowUnion, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact ⟨D.colLen_jumpRows_splitPlane F G W .left (hm .left)
      (τ := T.1) (ρ := Y.1) (σ := X.1) hμ.1 hμ.2,
    D.colLen_jumpRows_splitPlane F G W .right (hm .right)
      (τ := T.2.1) (ρ := Y.2.1) (σ := X.2.1) hν.1 hν.2,
    D.colLen_jumpRows_splitPlane F G W .out (hm .out)
      (τ := T.2.2) (ρ := Y.2.2) (σ := X.2.2) hlam.1 hlam.2⟩

/-- **Column comparison, §5.** Let `T` be the row union of `Y` and `X`, with row bases interleaved
from bases of the two summands. In every column, the number of input rows selected by `W` is at
most the sum of the numbers selected by its two parts. On the output the inequality is reversed,
because the flag order is reversed. No support hypothesis is needed. -/
theorem selectedTriple_colLen (hF : Bases F) (hG : Bases G) (j : ℕ) :
    let D := h.flagSplit hn hY hX w
    let P := selectedTriple T (D.join F G) W
    let L := selectedTriple Y F (D.leftPlane W)
    let R := selectedTriple X G (D.rightPlane W)
    P.1.colLen j ≤ L.1.colLen j + R.1.colLen j ∧
    P.2.1.colLen j ≤ L.2.1.colLen j + R.2.1.colLen j ∧
    L.2.2.colLen j + R.2.2.colLen j ≤ P.2.2.colLen j := by
  intro D P L R
  have hs : RowUnion (selectedTriple T (D.join F G) (D.splitPlane W)) [L, R] :=
    h.selectedTriple_splitPlane hn hY hX w F G W
  simp only [RowUnion, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
  rw [← hs.1 j, ← hs.2.1 j, ← hs.2.2 j]
  exact ⟨D.colLen_jumpRows_input_le F G W .left (by decide) T.1 j,
    D.colLen_jumpRows_input_le F G W .right (by decide) T.2.1 j,
    D.colLen_jumpRows_output_le F G W hF hG T.2.2 j⟩

end RowUnion

end UnionCorr.KTT
