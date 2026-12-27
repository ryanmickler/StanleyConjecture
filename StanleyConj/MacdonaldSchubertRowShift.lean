import StanleyConj.MacdonaldSchubertChain

/-!
# Differences of consecutive prefix shifts of a row

For the row tests in *Individual Schubert contributions for a hook
input* (unpublished), "Positions and support" (23 December 2026), the
one-variable generating recurrence for `gFun` and Knop's relation
`H_i X_{i+1} = X_i Hbar_i` give the exchange of two consecutive
differences. No marker comparison is required.
-/

noncomputable section
open Finset MvPolynomial KnopInterp KnopTopPart
namespace SymFun.ColumnSplit.Schubert

variable {n : ℕ}

/-- Shift the first `k` letters in the one-row function of degree `d`
and multiply by `p`. -/
def rowTest (p : Alphabet n) (d k : ℕ) : Alphabet n :=
  shiftOp macQ (slots n k) (toPoly n (gFun macQ macT d)) * p

/-- Consecutive shifts differ by a multiple of the newly shifted variable. -/
theorem row_difference (p : Alphabet n) (d : ℕ) (i : Fin n) :
    rowTest p (d+1) i.val - rowTest p (d+1) (i.val+1) =
      X i * (rowTest p d i.val - macT • rowTest p d (i.val+1)) := by
  have h := shifted_row (n := n) (I := slots n i.val) (i := i) (by simp) d
  rw [← slots_succ i.isLt] at h
  simp only [shifted, letter, scalar, RingHom.comp_apply, ← map_mul, ← map_sub] at h
  have he := IsFractionRing.injective (Alphabet n) (Localized n) h
  rw [rowTest, rowTest, rowTest, rowTest, ← sub_mul, he, mul_assoc, sub_mul,
    smul_eq_C_mul, mul_assoc]

/-- A prefix containing both adjacent letters gives an invariant
polynomial when the multiplier is symmetric. -/
theorem row_fixed {p : Alphabet (n+1)} (hp : p.IsSymmetric) (d : ℕ)
    (i : Fin n) {j : ℕ} (hj : i.val+1 < j) :
    heckeBar macT i (rowTest p d j) = rowTest p d j := by
  have hs : sw i (rowTest p d j) = rowTest p d j := by
    rw [sw, rowTest, map_mul, hp _, ← Equiv.coe_toEmbedding, shift_rename,
      map_swap_in (by simp; omega) (by simp; omega), Equiv.coe_toEmbedding, toPoly_isSymmetric _ _ _]
  have hz : ddiff i (rowTest p d j) = 0 := ddiff_eq (by rw [hs,sub_self,mul_zero])
  rw [heckeBar_apply, hs, hz, mul_zero, smul_zero, sub_zero]

/-- The ordinary Hecke operator moves the difference one position
to the left. The induction uses the adjacent relation at degree `d`. -/
theorem row_move {p : Alphabet (n+1)} (hp : p.IsSymmetric) (d : ℕ) (i : Fin n) :
    hecke macT i (rowTest p d (i.val+1) - rowTest p d (i.val+1+1)) =
      rowTest p d i.val - rowTest p d (i.val+1) := by
  induction d with
  | zero => simp [rowTest, gFun_zero]
  | succ d ih =>
    have he := row_difference p d i.succ
    have hf := row_difference p d i.castSucc
    simp only [Fin.val_succ, Fin.val_castSucc] at he hf
    have ht := row_fixed hp d i (Nat.lt_succ_self (i.val+1))
    rw [he,hf,hecke_X_succ_mul, map_sub, map_smul, ht]
    rw [hecke_eq_heckeBar_add, map_sub, ht] at ih
    simp only [sub_smul,one_smul,smul_sub] at ih
    apply congrArg (X i.castSucc * ·)
    exact sub_eq_zero.mp (by rw [← sub_eq_zero] at ih; convert ih using 1; abel)

/-- All successive differences form a Hecke chain. -/
theorem row_chain {p : Alphabet (n+1)} (hp : p.IsSymmetric) (d : ℕ) :
    RowChain (fun k => rowTest p d k - rowTest p d (k+1)) := by
  refine ⟨row_move hp d,fun i j hj _ => ?_⟩
  rw [hecke_eq_heckeBar_add, map_sub, row_fixed hp _ _ hj, row_fixed hp _ _ (by omega),
    sub_smul, one_smul]
  abel

/-- The sum of the chain is a scalar multiple of the unshifted product. -/
theorem row_ends (p : Alphabet n) (d : ℕ) :
    ∑ k ∈ range n, (rowTest p d k - rowTest p d (k+1)) =
      (1 - macQ^d) • rowTest p d 0 := by
  rw [sum_range_sub', rowTest, rowTest, slots_self, slots_zero, empty_shift,
    full_shift (isHomogeneous_toPoly _ (isHomogeneous_gFun _ _ _)), smul_mul_assoc,
    sub_smul, one_smul]

end SymFun.ColumnSplit.Schubert
