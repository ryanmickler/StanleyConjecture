import StanleyConj.GenKTTRegrouping
import StanleyConj.GenKTTFlip

/-!
# Interleaving the rows of two flag problems

Let `T` be the row union of two triples `Y` and `X`, so that the column lengths add on each of the
three diagrams. We construct the `FlagSplit` of the box patterns used for the restriction (8) in
`notes/geometric_ktt/horn_separation.md`, §4. On each side we merge the two decreasing lists of
row lengths. Among rows of equal length, including the zero rows used for padding, those of the
first block come first.

The three shuffles can differ. In the convention of `Flags.boxes` the output tests are the boxes
outside the output diagram. A shuffle which preserves row lengths also preserves these tests, so
the same construction applies on the output side.
-/

noncomputable section

namespace UnionCorr.KTT

open YoungDiagram StanleySmooth.Horn.Flags

variable {n b a w : ℕ} {τ ρ σ : YoungDiagram}

/-- The number of rows of length at least `k` in a diagram padded to rank `r`.
At zero the count includes all padded rows. -/
private def rowsAtLeast (ρ : YoungDiagram) (r : ℕ) : ℕ → ℕ
  | 0 => r
  | k + 1 => ρ.colLen k

/-- An index lies in this initial segment exactly when its row meets the cutoff. -/
private theorem lt_rowsAtLeast_iff (ρ : YoungDiagram) (i : Fin b) (k : ℕ) :
    i.val < rowsAtLeast ρ b k ↔ k ≤ ρ.rowLen i := by
  cases k with
  | zero => exact iff_of_true i.isLt (Nat.zero_le _)
  | succ k => rw [rowsAtLeast, ← mem_iff_lt_colLen, mem_iff_lt_rowLen, Nat.succ_le_iff]

/-- Increasing the length cutoff can only shorten the initial segment. -/
private theorem rowsAtLeast_anti (hρ : ρ.length ≤ b) : Antitone (rowsAtLeast ρ b) := by
  rintro (_ | i) (_ | j) hij
  · exact le_rfl
  · exact (ρ.colLen_anti 0 j (Nat.zero_le _)).trans hρ
  · omega
  · exact ρ.colLen_anti i j (Nat.le_of_succ_le_succ hij)

/-- The count of qualifying rows is bounded by the padded rank. -/
private theorem rowsAtLeast_le (hρ : ρ.length ≤ b) (k : ℕ) : rowsAtLeast ρ b k ≤ b :=
  rowsAtLeast_anti hρ (Nat.zero_le k)

/-- The first block moves past exactly the strictly longer rows of the second. -/
private def leftPosition (ρ : YoungDiagram) (hn : n = b + a) (hσ : σ.length ≤ a)
    (i : Fin b) : Fin n :=
  ⟨i.val + rowsAtLeast σ a (ρ.rowLen i + 1), hn.symm ▸
    Nat.add_lt_add_of_lt_of_le i.isLt (rowsAtLeast_le hσ _)⟩

/-- The second block also moves past the equally long rows of the first. -/
private def rightPosition (σ : YoungDiagram) (hn : n = b + a) (hρ : ρ.length ≤ b)
    (j : Fin a) : Fin n :=
  ⟨rowsAtLeast ρ b (σ.rowLen j) + j.val, hn.symm ▸
    Nat.add_lt_add_of_le_of_lt (rowsAtLeast_le hρ _) j.isLt⟩

/-- The two position maps preserve the order of each list, including at ties. -/
private theorem positions_strictMono (hn : n = b + a) (hρ : ρ.length ≤ b) (hσ : σ.length ≤ a) :
    StrictMono (leftPosition ρ hn hσ) ∧ StrictMono (rightPosition σ hn hρ) := by
  constructor
  · intro i j hij
    exact Nat.add_lt_add_of_lt_of_le hij
      (rowsAtLeast_anti hσ (Nat.succ_le_succ (ρ.rowLen_anti i j hij.le)))
  · intro i j hij
    exact Nat.add_lt_add_of_le_of_lt (rowsAtLeast_anti hρ (σ.rowLen_anti i j hij.le)) hij

/-- The bijection which merges the `b` rows of `ρ` and the `a` rows of `σ`, padded by zero rows,
into one list of `n = b + a` positions in decreasing order of length. Comparing the lengths of a
pair of rows determines their relative positions, so the images of the two lists are disjoint and
exhaust the positions. -/
def rowShuffle (hn : n = b + a) (hρ : ρ.length ≤ b) (hσ : σ.length ≤ a) :
    Fin b ⊕ Fin a ≃ Fin n :=
  Equiv.ofBijective (Sum.elim (leftPosition ρ hn hσ) (rightPosition σ hn hρ)) (by
    rw [Fintype.bijective_iff_injective_and_card, Sum.elim_injective]
    obtain ⟨hl, hr⟩ := positions_strictMono hn hρ hσ
    refine ⟨⟨hl.injective, hr.injective, ?_⟩, by simp [hn]⟩
    intro i j
    have hi := lt_rowsAtLeast_iff ρ i (σ.rowLen j)
    have hj := lt_rowsAtLeast_iff σ j (ρ.rowLen i + 1)
    intro he
    have he' := congrArg Fin.val he
    simp only [leftPosition, rightPosition] at he'
    omega)

/-- The shuffle is strictly increasing on each of the two lists, even if some row lengths occur in
both. -/
theorem rowShuffle_strictMono (hn : n = b + a) (hρ : ρ.length ≤ b) (hσ : σ.length ≤ a) :
    StrictMono (fun i => rowShuffle hn hρ hσ (.inl i)) ∧
    StrictMono (fun j => rowShuffle hn hρ hσ (.inr j)) :=
  positions_strictMono hn hρ hσ

/-- If the column lengths of `τ` are the sums of those of `ρ` and `σ`, then the row of `τ` at each
position of the shuffle has the length of the row of `ρ` or `σ` placed there. This includes the
padded zero rows and empty diagrams. -/
theorem rowShuffle_rowLen (hn : n = b + a) (hρ : ρ.length ≤ b) (hσ : σ.length ≤ a)
    (h : ∀ k, τ.colLen k = ρ.colLen k + σ.colLen k) :
    (∀ i : Fin b, τ.rowLen (rowShuffle hn hρ hσ (.inl i)) = ρ.rowLen i) ∧
    (∀ j : Fin a, τ.rowLen (rowShuffle hn hρ hσ (.inr j)) = σ.rowLen j) := by
  have ha (k) : rowsAtLeast τ n k = rowsAtLeast ρ b k + rowsAtLeast σ a k := by
    cases k with
    | zero => exact hn
    | succ k => exact h k
  constructor
  · intro i
    have he (k) : k ≤ τ.rowLen (rowShuffle hn hρ hσ (.inl i)) ↔ k ≤ ρ.rowLen i := by
      rw [← lt_rowsAtLeast_iff, ha]
      change i.val + rowsAtLeast σ a (ρ.rowLen i + 1) < _ ↔ _
      have hi := lt_rowsAtLeast_iff ρ i k
      rcases le_or_gt k (ρ.rowLen i) with hk | hk
      · exact iff_of_true (Nat.add_lt_add_of_lt_of_le (hi.mpr hk)
          (rowsAtLeast_anti hσ (Nat.le_succ_of_le hk))) hk
      · exact iff_of_false (not_lt.mpr (Nat.add_le_add (not_lt.mp (hi.not.mpr hk.not_ge))
          (rowsAtLeast_anti hσ (Nat.succ_le_of_lt hk)))) hk.not_ge
    exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)
  · intro j
    have he (k) : k ≤ τ.rowLen (rowShuffle hn hρ hσ (.inr j)) ↔ k ≤ σ.rowLen j := by
      rw [← lt_rowsAtLeast_iff, ha]
      change rowsAtLeast ρ b (σ.rowLen j) + j.val < _ ↔ _
      have hj := lt_rowsAtLeast_iff σ j k
      rcases le_or_gt k (σ.rowLen j) with hk | hk
      · exact iff_of_true (Nat.add_lt_add_of_le_of_lt (rowsAtLeast_anti hρ hk) (hj.mpr hk)) hk
      · exact iff_of_false (not_lt.mpr (Nat.add_le_add (rowsAtLeast_anti hρ hk.le)
          (not_lt.mp (hj.not.mpr hk.not_ge)))) hk.not_ge
    exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

namespace RowUnion

variable {T Y X : Triple} (h : RowUnion T [Y, X]) (hn : n = b + a)
  (hY : Y.1.length ≤ b ∧ Y.2.1.length ≤ b ∧ Y.2.2.length ≤ b)
  (hX : X.1.length ≤ a ∧ X.2.1.length ≤ a ∧ X.2.2.length ≤ a)

/-- For a row union `T` of `Y` and `X`, the split of the box pattern of `T` into those of `Y` and
`X`, in arbitrary row coordinates and one common choice of column coordinates. The hypotheses
bound the numbers of rows of `Y` and `X` by `b` and `a`. No bound on the width and no support
hypothesis is needed. -/
def flagSplitOfEquiv {ι α β κ : Type} (t : ι ≃ Fin n) (y : α ≃ Fin b)
    (x : β ≃ Fin a) (v : κ ≃ Fin w) :
    FlagSplit (boxes t v T.1 T.2.1 T.2.2)
      (boxes y v Y.1 Y.2.1 Y.2.2) (boxes x v X.1 X.2.1 X.2.2) := by
  let e : Side → (Fin b ⊕ Fin a) ≃ Fin n
    | .left => rowShuffle hn hY.1 hX.1
    | .right => rowShuffle hn hY.2.1 hX.2.1
    | .out => rowShuffle hn hY.2.2 hX.2.2
  have hμ := rowShuffle_rowLen (τ := T.1) hn hY.1 hX.1 (by simpa using h.1)
  have hν := rowShuffle_rowLen (τ := T.2.1) hn hY.2.1 hX.2.1 (by simpa using h.2.1)
  have hlam := rowShuffle_rowLen (τ := T.2.2) hn hY.2.2 hX.2.2 (by simpa using h.2.2)
  refine ⟨(y.sumCongr x).trans (finSumFinEquiv.trans ((finCongr hn.symm).trans t.symm)),
    fun s => (y.sumCongr x).trans ((e s).trans t.symm), ?_, ?_⟩
  · intro s i j
    cases s <;> simp [boxes, e, mem_iff_lt_rowLen, hμ.1, hν.1, hlam.1]
  · intro s i j
    cases s <;> simp [boxes, e, mem_iff_lt_rowLen, hμ.2, hν.2, hlam.2]

/-- The flag split of a row union in the standard coordinates, with `n = b + a` rows and width
`w`. The first block is `Y`. The note writes B for `Y` and A for `X`, and the target of (8) is
`H_B ⊗ H_A`. -/
def flagSplit (w : ℕ) :
    FlagSplit
      (boxes (Equiv.refl (Fin n)) (Equiv.refl (Fin w)) T.1 T.2.1 T.2.2)
      (boxes (Equiv.refl (Fin b)) (Equiv.refl (Fin w)) Y.1 Y.2.1 Y.2.2)
      (boxes (Equiv.refl (Fin a)) (Equiv.refl (Fin w)) X.1 X.2.1 X.2.2) :=
  h.flagSplitOfEquiv hn hY hX (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)

/-- On each side of the standard flag split, the rows of `Y` and the rows of `X` occur in their
original order within the list of rows of `T`. -/
theorem flagSplit_strictMono (w : ℕ) (s : Side) :
    StrictMono (fun i => (h.flagSplit hn hY hX w).rows s (.inl i)) ∧
    StrictMono (fun j => (h.flagSplit hn hY hX w).rows s (.inr j)) := by
  cases s with
  | left => exact rowShuffle_strictMono hn hY.1 hX.1
  | right => exact rowShuffle_strictMono hn hY.2.1 hX.2.1
  | out => exact rowShuffle_strictMono hn hY.2.2 hX.2.2

end RowUnion

end UnionCorr.KTT
