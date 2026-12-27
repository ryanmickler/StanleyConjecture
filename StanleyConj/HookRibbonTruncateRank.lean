import StanleyConj.HookRibbonConnectedPin

/-!
# Truncating a line and making one point a coloop

This is the combinatorial rank at infinity in the 26 December 2026
argument for *A common complement from two rank tests*. The line and the
required rank drop are described in the unpublished
`common_complement.md` at `91c3699`, §5, following (5). The rank proof
here uses only submodularity. We use the minimum calculation of
`HookRibbonConnectedPin` for an arbitrary set of positive rank, then
delete i and add it back as a coloop.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A B D : Finset ℕ} {i j k : ℕ} {R : Finset ℕ → ℕ}

/-- Principal truncation on the flat spanned by D. The rank drops
by one on a set spanning D, provided D has positive rank. -/
def principalTruncation (D : Finset ℕ) (R : Finset ℕ → ℕ) (B : Finset ℕ) : ℕ :=
  min (R B) (R (D ∪ B) - 1)

/-- Principal truncation at any positive-rank set preserves the
rank inequalities on all finite sets. For the two mixed choices of
the minimum, enlarge just one argument of submodularity. -/
theorem Rank.principalTruncation_rank (h : Rank R) (pos : 0 < R D) :
    Rank (principalTruncation D R) := by
  refine ⟨fun _ _ sub => min_le_min (h.mono sub)
    (Nat.sub_le_sub_right (h.mono (union_subset_union (Subset.refl D) sub)) _),?_⟩
  intro S T
  have plain := h.sub S T
  have both := h.sub (D ∪ S) (D ∪ T)
  have left := h.sub (D ∪ S) T
  have right := h.sub S (D ∪ T)
  rw [show (D ∪ S) ∪ (D ∪ T) = D ∪ (S ∪ T) by ext; simp; tauto,
    ← union_inter_distrib_left] at both
  rw [union_assoc] at left
  rw [union_left_comm] at right
  have l := h.mono (show S ∩ T ⊆ (D ∪ S) ∩ T from
    inter_subset_inter subset_union_right (Subset.refl T))
  have r := h.mono (show S ∩ T ⊆ S ∩ (D ∪ T) from
    inter_subset_inter (Subset.refl S) subset_union_right)
  have u := pos.trans_le (h.mono (show D ⊆ D ∪ (S ∪ T) from subset_union_left))
  have v := pos.trans_le (h.mono (show D ⊆ D ∪ (S ∩ T) from subset_union_left))
  unfold principalTruncation
  omega

/-- The rank at infinity for the ordered pair i,j. Delete i, subtract
one if the remaining set spans the pair, then count i independently.
The formula applies to all finite B, including sets outside A. -/
def truncateRank (i j : ℕ) (R : Finset ℕ → ℕ) (B : Finset ℕ) : ℕ :=
  R (B.erase i) -
    (if R (insert i (insert j (B.erase i))) = R (B.erase i) then 1 else 0) +
    (if i ∈ B then 1 else 0)

/-- The indicator formula for the loss is the principal truncation
minimum on the deletion. -/
theorem Rank.truncate_eq (h : Rank R) (i j : ℕ) (B : Finset ℕ) :
    truncateRank i j R B = principalTruncation {i,j} R (B.erase i) +
      (if i ∈ B then 1 else 0) := by
  have e : ({i,j} : Finset ℕ) ∪ B.erase i = insert i (insert j (B.erase i)) := by
    ext; simp
  have ge := h.mono (show B.erase i ⊆ insert i (insert j (B.erase i)) from
    (subset_insert j _).trans (subset_insert i _))
  rw [truncateRank,principalTruncation,e]
  split <;> omega

/-- **Rank inequalities at infinity.** The operation is a principal
truncation on sets omitting i together with a modular summand at i. -/
theorem Rank.truncate_rank (h : Rank R) (pair : R {i,j} = 2) :
    Rank (truncateRank i j R) := by
  have t := h.principalTruncation_rank (D := {i,j}) (by omega)
  constructor
  · intro S T sub
    rw [h.truncate_eq,h.truncate_eq]
    apply Nat.add_le_add (t.mono (erase_subset_erase _ sub))
    by_cases s : i ∈ S
    · simp [s,sub s]
    simp [s]
  intro S T
  have m := t.sub (S.erase i) (T.erase i)
  have inter : (S ∩ T).erase i = S.erase i ∩ T.erase i := by
    ext; simp only [mem_erase,mem_inter]; tauto
  simp only [h.truncate_eq,erase_union_distrib,inter,mem_union,mem_inter]
  by_cases s : i ∈ S <;> by_cases u : i ∈ T <;> simp [s,u] at m ⊢ <;> omega

/-- The truncation rank of the empty set vanishes whenever the
original empty rank vanishes. -/
theorem Positroid.truncate_empty (h : Positroid A k R) (i j : ℕ) :
    truncateRank i j R ∅ = 0 := by
  simp [truncateRank,h.empty]

/-- The new rank never exceeds the number of points. This bound
uses only the old unit bound and the empty rank. -/
theorem Positroid.truncate_le_card (h : Positroid A k R) (i j : ℕ) (B : Finset ℕ) :
    truncateRank i j R B ≤ B.card := by
  have le : R (B.erase i) ≤ (B.erase i).card := by
    simpa [h.empty] using h.unit ∅ (B.erase i)
  unfold truncateRank
  by_cases hi : i ∈ B
  · rw [ite_eq_left hi,← card_erase_add_one hi]
    omega
  rw [ite_eq_right hi]
  rw [erase_eq_of_notMem hi] at le ⊢
  omega

/-- **Unit increments at infinity.** By submodularity the gain
from adding the missing points is bounded by their own rank,
which in turn is at most their cardinality. -/
theorem Positroid.truncate_unit (h : Positroid A k R) (pair : R {i,j} = 2) :
    UnitRank (truncateRank i j R) := by
  intro S T
  have r := h.toRank.truncate_rank pair
  have sub : T ⊆ S ∪ (T \ S) := by
    intro z hz
    simp only [mem_union,mem_sdiff]
    tauto
  have := r.mono sub
  have := r.sub S (T \ S)
  have := h.truncate_le_card i j (T \ S)
  omega

end SymFun.HookRibbon.Circle
