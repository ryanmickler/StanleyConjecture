import StanleyConj.MacdonaldSchubertLast
import StanleyConj.MacdonaldSchubertRowShift

/-!
# Horizontal support after a partial shift of a row

The row tests of *Individual Schubert contributions for a hook input*
(unpublished), "Positions and support" (23 December 2026). We use
Macdonald, *Symmetric Functions and Hall Polynomials*, second edition
(1995), VI (6.24)(i), pp. 340-341, only for the unshifted product. Our
proof for the other prefixes is by induction on the degree of the row,
using the last variable.
-/

noncomputable section
open scoped Classical
open Finset MvPolynomial KnopInterp YoungDiagram
namespace SymFun.ColumnSplit.Schubert

variable {n : ℕ} {P : YoungDiagram → SymFun QQt} {μ lam : YoungDiagram}

/-- With no shifts, horizontal Pieri gives interlacing at every
appearing ordered label. -/
theorem unshifted_interlaces (hp : IsMacdonaldP macQ macT P) (d : ℕ)
    (h : Appears lam (rowTest (toPoly n (P μ)) d 0)) :
    ∀ i, lam.rowLen (i+1) ≤ μ.rowLen i := by
  rw [rowTest, slots_zero, empty_shift] at h
  cases d with
  | zero =>
    rw [gFun_zero, map_one, one_mul] at h
    rw [h.monic hp]
    exact fun i => lam.rowLen_anti _ _ (Nat.le_succ i)
  | succ d =>
    rw [mul_comm, ← map_mul, macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds P hp μ _
      (Nat.succ_pos _), map_sum] at h
    obtain ⟨ρ,hr,hρ⟩ := h.of_sum
    rw [map_smul] at hρ
    rw [← hρ.of_smul.monic hp]
    exact (mem_filter.mp hr).2.2

/-- A repeated column is impossible for any prefix. If it occurred,
the last difference would be supported on one last part by induction.
The sum of the differences is a scalar times the unshifted product. -/
theorem row_interlaces (hp : IsMacdonaldP macQ macT P) (d : ℕ) {k : ℕ} (hk : k ≤ n)
    (h : Appears lam (rowTest (toPoly n (P μ)) d k)) :
    ∀ i, lam.rowLen (i+1) ≤ μ.rowLen i := by
  cases n with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hk] at h
    exact unshifted_interlaces hp d h
  | succ n =>
    let p := toPoly (n+1) (P μ)
    induction d generalizing lam k with
    | zero =>
      apply unshifted_interlaces (μ := μ) (n := n+1) hp 0
      simpa [rowTest,gFun_zero] using h
    | succ d ih =>
      intro i
      by_contra! hi
      let γ := ydFun (n+1) lam
      have h₀ : OrbitZero γ (rowTest p (d+1) 0) := by
        by_contra hn
        exact hi.not_ge (unshifted_interlaces hp (d+1) ⟨h.1,hn⟩ i)
      let D := fun j => rowTest p (d+1) j - rowTest p (d+1) (j+1)
      have hs : OrbitZero γ (∑ j ∈ range (n+1), D j) := by
        unfold D
        rw [row_ends]
        exact h₀.smul _
      have hl (α) (ha : InOrbit γ α) (hn : scaledCoordinate α (D n) ≠ 0) :
          α (Fin.last n) = μ.rowLen i + 1 := by
        have he := row_difference p d (Fin.last n)
        rw [Fin.val_last] at he
        unfold D at hn
        rw [he] at hn
        have ht := appears_sorted (last_source hn)
        rw [sub_eq_add_neg, ← neg_smul] at ht
        apply last_of_interlacing ha h.1 hi
        rcases ht.of_add with ha'|ha'
        · exact ih (Nat.le_succ _) ha'
        exact ih le_rfl ha'.of_smul
      have hd := (row_chain (toPoly_isSymmetric _ (P μ)) (d+1)).vanish hl hs
      apply h.2
      change OrbitZero γ (rowTest p (d+1) k)
      clear h
      induction k with
      | zero => exact h₀
      | succ k ihk =>
        have ht := (ihk (by omega)).add ((hd k (by omega)).smul (-1))
        rw [neg_one_smul, ← sub_eq_add_neg, sub_sub_cancel] at ht
        exact ht

/-- In a product of a shifted one-row function with an integral
Macdonald polynomial, the added cells form a horizontal strip. -/
theorem Appears.horizontal (hp : IsMacdonaldP macQ macT P) {k d : ℕ} (hk : k ≤ n)
    (h : Appears lam (shiftOp macQ (slots n k) (toPoly n (gFun macQ macT d)) *
      toPoly n (macJ macQ macT P μ))) :
    lam ∈ hStrips μ (lam.size - μ.size) := by
  have hm := h.contains hp
  have hs : μ.size ≤ lam.size := card_le_card (cells_subset_iff.mpr hm)
  rw [macJ, map_smul, mul_smul_comm] at h
  rw [hStrips, mem_filter, PairForm.mem_partitionsOf]
  exact ⟨(Nat.add_sub_of_le hs).symm, hm, row_interlaces hp d hk h.of_smul⟩

end SymFun.ColumnSplit.Schubert
