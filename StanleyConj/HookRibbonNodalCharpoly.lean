import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# A characteristic polynomial for the nodal multiplication rule

Codex, `bdd_hook_germ.md` at `52e4bc7`, §2, (7). This file proves the
formula when the product of the pivots is a nonzerodivisor. Starting at
the last vertical cell, successive horizontal products visit all cells,
with successive factors of `z` until they reach the corner.
Cayley–Hamilton then determines the characteristic polynomial from the
last column. The same calculation works with the axes exchanged.
-/

noncomputable section

namespace SymFun.HookRibbon.Nodal

open Polynomial
open scoped Matrix

variable {R : Type*} [CommRing R] {a b : ℕ}

/-- Expanded form of (7), with `z=UV` and lower coefficient lists `P,Q`.
The terms of degree at most `b` give `U X^b Q(z/X)`, with no division. -/
def chi (P : Fin a → R) (Q : Fin b → R) (U z : R) : Polynomial R :=
  X ^ (a+b+1) + (∑ i, P i • X ^ (b+i.val+1)) +
    (U * z^b) • (1 : Polynomial R) + ∑ j, (U * Q j * z^j.val) • X ^ (b-j.val)

/-- The polynomial (7) is monic of the expected degree, including the empty lists. -/
theorem chi_monic [Nontrivial R] (P : Fin a → R) (Q : Fin b → R) (U z : R) :
    IsMonicOfDegree (chi P Q U z) (a+b+1) := by
  unfold chi
  apply IsMonicOfDegree.add_right
  · apply IsMonicOfDegree.add_right
    · apply (isMonicOfDegree_X_pow R _).add_right
      apply Nat.lt_succ_of_le
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_smul_le _ _).trans ?_
      rw [natDegree_X_pow]
      omega
    exact lt_of_le_of_lt (natDegree_smul_le _ _) (by simp)
  apply Nat.lt_succ_of_le
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_smul_le _ _).trans ?_
  rw [natDegree_X_pow]
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluate a polynomial at a matrix and apply it to the given vector. -/
def act (M : Matrix ι ι R) (w : ι → R) : Polynomial R →ₗ[R] (ι → R) where
  toFun p := aeval M p *ᵥ w
  map_add' p q := by simp only [map_add, Matrix.add_mulVec]
  map_smul' r p := by simp only [map_smul, Matrix.smul_mulVec, RingHom.id_apply]

/-- The action of a monomial is the corresponding iterate. -/
theorem act_pow (M : Matrix ι ι R) (w : ι → R) (i : ℕ) :
    act M w (X ^ i) = M ^ i *ᵥ w := by
  simp [act]

/-- If each iterate has a coordinate that vanishes on all other iterates
and is a nonzerodivisor on this one, a monic relation of full degree on
the starting vector is the characteristic polynomial. -/
theorem charpoly_of_iterates [Nontrivial R] (M : Matrix ι ι R) (w : ι → R)
    {n : ℕ} (hn : n ≠ 0) (hc : Fintype.card ι = n)
    (hi : ∀ i < n, ∃ c, IsRegular ((M^i *ᵥ w) c) ∧
      ∀ j < n, j ≠ i → (M^j *ᵥ w) c = 0)
    {q : Polynomial R} (hq : IsMonicOfDegree q n) (hv : act M w q = 0) :
    M.charpoly = q := by
  have hM : IsMonicOfDegree M.charpoly n :=
    ⟨M.charpoly_natDegree_eq_dim.trans hc, M.charpoly_monic⟩
  let f := M.charpoly - q
  have hd : f.natDegree < n := hM.natDegree_sub_lt hn hq
  have hzero : act M w f = 0 := by
    unfold f
    rw [map_sub, hv, sub_zero]
    simp [act, Matrix.aeval_self_charpoly]
  change M.charpoly = q
  apply sub_eq_zero.mp
  change f = 0
  ext i
  rw [coeff_zero]
  by_cases h : i < n
  · obtain ⟨c, hreg, hoff⟩ := hi i h
    rw [f.as_sum_range_C_mul_X_pow' hd, map_sum] at hzero
    have he := congrFun hzero c
    simp only [Finset.sum_apply, C_mul', map_smul, act_pow, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at he
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr h) (fun j hj hji => by
      rw [hoff j (Finset.mem_range.mp hj) hji, mul_zero])] at he
    exact hreg.2 (he.trans (zero_mul _).symm)
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- One axis of the hook multiplication table. The label gives the
position of each cell along the path from the last cell on the opposite
axis, through the corner, to the last cell on this axis. -/
structure Axis (M : Matrix ι ι R) (P : Fin a → R) (Q : Fin b → R) (U z : R) where
  /-- Columns on the first axis. -/
  x : ℕ → ι → R
  /-- Columns on the opposite axis. -/
  y : ℕ → ι → R
  /-- The common corner. -/
  corner : y 0 = x 0
  /-- Forward shift. -/
  next : ∀ i < a, M *ᵥ x i = x (i+1)
  /-- Backward shift along the opposite axis. -/
  prev : ∀ j < b, M *ᵥ y (j+1) = z • y j
  /-- The end column from the monic relation. -/
  last : M *ᵥ x a = -(∑ i, P i • x (i.val+1)) - U • (y b + ∑ j, Q j • y j.val)
  /-- The position along the path. -/
  label : ι → ℕ
  /-- First-axis columns are supported at the indicated labels. -/
  x_label : ∀ i ≤ a, ∀ c, x i c ≠ 0 → label c = b+i
  /-- Opposite-axis columns are supported at the indicated labels. -/
  y_label : ∀ j ≤ b, ∀ c, y j c ≠ 0 → label c = b-j
  /-- Every first-axis column has a unit entry. -/
  x_one : ∀ i ≤ a, ∃ c, x i c = 1
  /-- Every opposite-axis column has a unit entry. -/
  y_one : ∀ j ≤ b, ∃ c, y j c = 1

namespace Axis

variable {M : Matrix ι ι R} {P : Fin a → R} {Q : Fin b → R} {U z : R}
variable (L : Axis M P Q U z)

/-- Iterates up to the corner give the opposite-axis basis vectors scaled
by one power of `z` for each step. -/
theorem pow_y (d : ℕ) (hd : d ≤ b) :
    M^d *ᵥ L.y b = z^d • L.y (b-d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), Matrix.mulVec_smul]
    have h := L.prev (b-(d+1)) (by omega)
    rw [show b - (d+1) + 1 = b-d by omega] at h
    rw [h, smul_smul, pow_succ]

/-- After the corner the scale stays equal to `z^b`. -/
theorem pow_x (i : ℕ) (hi : i ≤ a) :
    M^(b+i) *ᵥ L.y b = z^b • L.x i := by
  induction i with
  | zero => rw [Nat.add_zero, L.pow_y b le_rfl, Nat.sub_self, L.corner]
  | succ i ih =>
    rw [← Nat.add_assoc, pow_succ', ← Matrix.mulVec_mulVec, ih (by omega),
      Matrix.mulVec_smul, L.next _ hi]

/-- Equation (7) annihilates the starting column already over the given
base ring, including when either pivot is zero. -/
theorem act_chi : act M (L.y b) (chi P Q U z) = 0 := by
  have htop : M^(a+b+1) *ᵥ L.y b = z^b • (M *ᵥ L.x a) := by
    rw [Nat.add_comm a b, pow_succ', ← Matrix.mulVec_mulVec, L.pow_x _ le_rfl,
      Matrix.mulVec_smul]
  have hp (i : Fin a) :
      P i • (M^(b+i.val+1) *ᵥ L.y b) = z^b • (P i • L.x (i.val+1)) := by
    rw [Nat.add_assoc, L.pow_x _ i.isLt, smul_comm]
  have hq (j : Fin b) :
      (U * Q j * z^j.val) • (M^(b-j.val) *ᵥ L.y b) =
        z^b • (U • (Q j • L.y j.val)) := by
    rw [L.pow_y _ (by omega), Nat.sub_sub_self j.isLt.le, smul_smul, mul_assoc,
      ← pow_add, Nat.add_sub_of_le j.isLt.le, mul_comm, ← smul_smul, ← smul_smul]
  have hone : act M (L.y b) 1 = L.y b := by simp [act]
  simp only [chi, map_add, map_sum, map_smul, act_pow, hone, htop, hp, hq]
  rw [L.last, smul_sub, smul_neg, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum,
    Finset.smul_sum, mul_comm U, ← smul_smul]
  abel

/-- When `z` is regular, iterating on the last opposite-axis column
determines the characteristic polynomial in (7). -/
theorem charpoly_eq [Nontrivial R] (hc : Fintype.card ι = a+b+1)
    (hz : IsRegular z) (L : Axis M P Q U z) : M.charpoly = chi P Q U z := by
  have h (d : ℕ) (hd : d < a+b+1) :
      (∃ c, IsRegular ((M^d *ᵥ L.y b) c)) ∧
      (∀ c, (M^d *ᵥ L.y b) c ≠ 0 → L.label c = d) := by
    rcases le_or_gt d b with hdb | hbd
    · rw [L.pow_y d hdb]
      obtain ⟨c,hc⟩ := L.y_one (b-d) (by omega)
      constructor
      · exact ⟨c, by rw [Pi.smul_apply, hc, smul_eq_mul, mul_one]; exact hz.pow _⟩
      intro t ht
      rw [L.y_label (b-d) (by omega) t (fun h0 => ht (by simp [h0])), Nat.sub_sub_self hdb]
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hbd.le
      rw [L.pow_x i (by omega)]
      obtain ⟨c,hc⟩ := L.x_one i (by omega)
      constructor
      · exact ⟨c, by rw [Pi.smul_apply, hc, smul_eq_mul, mul_one]; exact hz.pow _⟩
      exact fun t ht => L.x_label i (by omega) t (fun h0 => ht (by simp [h0]))
  refine charpoly_of_iterates M (L.y b) (Nat.succ_ne_zero _) hc ?_
    (chi_monic P Q U z) L.act_chi
  intro i hi
  obtain ⟨c,hr⟩ := (h i hi).1
  have hl := (h i hi).2 c hr.ne_zero
  refine ⟨c, hr, fun j hj hji => ?_⟩
  by_contra he
  exact hji (((h j hj).2 c he).symm.trans hl)

end Axis

end SymFun.HookRibbon.Nodal
