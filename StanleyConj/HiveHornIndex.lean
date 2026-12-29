import StanleyConj.HivePuzzleBijection

/-!
# The two index conventions for the Horn inequalities

William Fulton, *Eigenvalues, invariant factors, highest weights, and Schubert calculus*,
[arXiv:math/9908012v3](https://arxiv.org/pdf/math/9908012v3), equation (10), p. 5,
associates a partition to a subset of the one-based positions. We list the positions
in decreasing order. The puzzle boundary uses a subset of `range n` and enumerates
its elements in increasing order. Reversal and subtraction of one identify the
partitions and preserve each sum of selected rows. This proves the necessity
direction of Theorems 11 and 12 in the conventions of `SmoothHornSupport`.
-/

open Finset

namespace UnionCorr.StanleySmooth.Horn

variable {μ ν lam : YoungDiagram} {k n : ℕ}

/-- Fulton's index partition for a subset of size `k`, expressed using
its decreasing list of one-based positions. The equality is equation (10)
with the staircase moved to the other side. -/
def IndexPartition (n : ℕ) (s : Fin k → ℕ) (α : YoungDiagram) : Prop :=
  StrictAnti s ∧ (∀ i, 1 ≤ s i ∧ s i ≤ n) ∧ α.length ≤ k ∧
    ∀ i, s i = α.rowLen i + (k - i.val)

/-- A decreasing list of one-based positions gives a puzzle boundary with
the same index partition and the same selected row sum for every diagram. -/
theorem IndexPartition.exists_finset {s : Fin k → ℕ} {α : YoungDiagram}
    (h : IndexPartition n s α) :
    ∃ I : Finset ℕ, I ⊆ range n ∧ I.card = k ∧ Hive.hornPart I = α ∧
      ∀ ρ : YoungDiagram, (∑ i, ρ.rowLen (s i - 1)) = ∑ r ∈ I, ρ.rowLen r := by
  let f := fun i => s i - 1
  have hf : StrictAnti f := by
    intro i j hij
    have := h.1 hij
    have := (h.2.1 j).1
    dsimp [f]
    omega
  let I := univ.image f
  have hc : I.card = k := by simp [I, card_image_of_injective _ hf.injective]
  have he : (fun i : Fin k => f i.rev) = I.orderEmbOfFin hc :=
    orderEmbOfFin_unique hc (fun i => mem_image_of_mem _ (mem_univ _))
      (fun _ _ hij => hf (Fin.rev_lt_rev.mpr hij))
  refine ⟨I, ?_, hc, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, _, rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (by have := h.2.1 i; dsimp [f]; omega)
  · ext ⟨r, c⟩
    change (r, c) ∈ Hive.hornPart I ↔ (r, c) ∈ α
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
    by_cases hr : r < k
    · have hrow := Hive.hornPart_rowLen hc ⟨r, hr⟩
      rw [← he] at hrow
      have hrev : (⟨k - 1 - r, by omega⟩ : Fin k).rev = ⟨r, hr⟩ := by
        apply Fin.ext
        simp only [Fin.val_rev]
        omega
      simp only [hrev, f, h.2.2.2] at hrow
      omega
    · have hi := Hive.hornPart_length_le I
      have ha := h.2.2.1
      rw [YoungDiagram.rowLen_eq_zero_of_length_le (by omega),
        YoungDiagram.rowLen_eq_zero_of_length_le (by omega)]
  · intro ρ
    exact (sum_image (f := ρ.rowLen) (s := univ) hf.injective.injOn).symm

/-- Every puzzle boundary of cardinality `k` in rank `n` gives an index list.
In particular, the one-based inequalities test every such boundary. -/
theorem exists_indexPartition_of_finset {I : Finset ℕ} (hI : I ⊆ range n) (hc : I.card = k) :
    ∃ s : Fin k → ℕ, IndexPartition n s (Hive.hornPart I) ∧
      ∀ ρ : YoungDiagram, (∑ i, ρ.rowLen (s i - 1)) = ∑ r ∈ I, ρ.rowLen r := by
  let e := I.orderEmbOfFin hc
  refine ⟨fun i => e i.rev + 1, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun _ _ hij => Nat.succ_lt_succ (e.strictMono (Fin.rev_lt_rev.mpr hij))
  · intro i
    exact ⟨Nat.succ_pos _, mem_range.mp (hI (orderEmbOfFin_mem I hc i.rev))⟩
  · exact (Hive.hornPart_length_le I).trans_eq hc
  · intro i
    have hle : i.rev.val ≤ e i.rev := Hive.orderEmbOfFin_ge_val hc i.rev
    rw [Hive.hornPart_rowLen hc i]
    rw [show (⟨k - 1 - i.val, by omega⟩ : Fin k) = i.rev from Fin.ext (by
      simp only [Fin.val_rev]; omega)]
    change e i.rev + 1 = e i.rev - (k - 1 - i.val) + (k - i.val)
    rw [Fin.val_rev] at hle
    omega
  · intro ρ
    simp only [Nat.add_sub_cancel]
    rw [show (∑ i : Fin k, ρ.rowLen (e i.rev)) = ∑ i : Fin k, ρ.rowLen (e i) from
      Equiv.sum_comp Fin.revPerm (fun i => ρ.rowLen (e i))]
    have hsum := sum_image (f := ρ.rowLen) (s := univ) e.injective.injOn
    rw [show univ.image e = I from image_orderEmbOfFin_univ I hc] at hsum
    exact hsum.symm

/-- In rank `n`, the one-based Horn tests are equivalent to the puzzle boundary
tests. The equivalence uses no condition on the sizes of the three diagrams. -/
theorem horn_inequalities_iff_finset :
    (∀ (k : ℕ), 0 < k → k < n → ∀ (I J K : Fin k → ℕ) (α β γ : YoungDiagram),
        IndexPartition n I α → IndexPartition n J β → IndexPartition n K γ →
          0 < lrCoeff α β γ →
            (∑ i, lam.rowLen (K i - 1)) ≤ (∑ i, μ.rowLen (I i - 1)) +
              (∑ i, ν.rowLen (J i - 1))) ↔
    (∀ (k : ℕ), 0 < k → k < n → ∀ I J K : Finset ℕ,
        I ⊆ range n → J ⊆ range n → K ⊆ range n →
        I.card = k → J.card = k → K.card = k →
        0 < lrCoeff (Hive.hornPart I) (Hive.hornPart J) (Hive.hornPart K) →
        ∑ r ∈ K, lam.rowLen r ≤ (∑ r ∈ I, μ.rowLen r) + ∑ r ∈ J, ν.rowLen r) := by
  constructor
  · intro h k hk hkn I J K hI hJ hK ci cj ck hp
    obtain ⟨s, hs, es⟩ := exists_indexPartition_of_finset hI ci
    obtain ⟨t, ht, et⟩ := exists_indexPartition_of_finset hJ cj
    obtain ⟨u, hu, eu⟩ := exists_indexPartition_of_finset hK ck
    rw [← es, ← et, ← eu]
    exact h k hk hkn s t u _ _ _ hs ht hu hp
  · intro h k hk hkn s t u α β γ hs ht hu hp
    obtain ⟨I, hI, ci, rfl, es⟩ := hs.exists_finset
    obtain ⟨J, hJ, cj, rfl, et⟩ := ht.exists_finset
    obtain ⟨K, hK, ck, rfl, eu⟩ := hu.exists_finset
    rw [es, et, eu]
    exact h k hk hkn I J K hI hJ hK ci cj ck hp

/-- The necessary Horn inequalities in Fulton's one-based convention follow
from the puzzle slack identity. No saturation or facet theorem is needed. -/
theorem horn_inequalities_of_lrCoeff_pos
    (hm : μ.length ≤ n) (hv : ν.length ≤ n) (hl : lam.length ≤ n)
    (hp : 0 < lrCoeff μ ν lam) :
    ∀ (k : ℕ), 0 < k → k < n → ∀ (I J K : Fin k → ℕ) (α β γ : YoungDiagram),
      IndexPartition n I α → IndexPartition n J β → IndexPartition n K γ →
        0 < lrCoeff α β γ →
          (∑ i, lam.rowLen (K i - 1)) ≤ (∑ i, μ.rowLen (I i - 1)) +
            (∑ i, ν.rowLen (J i - 1)) := by
  apply horn_inequalities_iff_finset.mpr
  intro k _ _ I J K hI hJ hK ci cj ck
  exact Hive.horn_inequality_of_lrCoeff_pos hm hv hl hp hI hJ hK ci cj ck

end UnionCorr.StanleySmooth.Horn
