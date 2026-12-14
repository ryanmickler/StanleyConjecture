import StanleyConj.MacdonaldFlowKernelSource

/-!
# Block inversion by consecutive differences

In `fd31fdf:notes/bdd_kernel_flows.md`, §2, (4), the inverse of the
constant term transform selects d distinct letters. We prove this
inversion by splitting its coefficient at k with the identity
1 − zᵈ = (1 − zᵏ) + zᵏ(1 − zᵈ⁻ᵏ). The terms corresponding to a zero
node cancel at every step, so one letter is removed at a time.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

/-- The second kernel parameter is invertible. -/
theorem z_ne : z ≠ 0 := div_ne_zero macT_ne_zero macQ_ne_zero

/-- A positive power of t/q cannot be one in the generic field. -/
theorem one_sub_z_ne {a : ℕ} (ha : 0 < a) : 1 - z ^ a ≠ 0 := by
  apply sub_ne_zero.mpr
  apply Ne.symm
  have he : z ^ a = macQ ^ (-(a:ℤ)) * macT ^ (a:ℤ) := by
    rw [z, div_pow, zpow_neg, zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_comm]
  rw [he]
  exact MacPieri.qt_zpow_ne_one (by omega)

/-- Every denominator φ in the block formula is nonzero. -/
theorem phi_ne (k : ℕ) : phi k ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => one_sub_z_ne (by omega)

/-- The last linear factor of φ. -/
theorem phi_succ (k : ℕ) : phi (k+1) = phi k * (1 - z ^ (k+1)) :=
  prod_range_succ _ _

/-- The coefficient of the k-vertex constant term in the inverse
transform for a block of length d with n available letters. -/
def inverseCoeff (n d k : ℕ) : QQt :=
  (-1) ^ (d-k) * z ^ ((n-k)*(d-k) - (d-k).choose 2) / (phi k * phi (d-k))

/-- Removing a retained vertex decreases all three indices by one. -/
theorem inverse_keep (n d k : ℕ) :
    (1-z^(k+1)) * inverseCoeff (n+1) (d+1) (k+1) = inverseCoeff n d k := by
  rw [inverseCoeff, inverseCoeff, Nat.add_sub_add_right, Nat.add_sub_add_right, phi_succ]
  field_simp [one_sub_z_ne (Nat.succ_pos k)]

/-- Exponent remaining when the first vertex uses the zero node. -/
theorem drop_exponent (m r : ℕ) (h : r ≤ m) :
    (m+1)*(r+1) - (r+1).choose 2 = (m*r - r.choose 2) + m + 1 := by
  have hb : r.choose 2 ≤ m*r := by
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul h (Nat.sub_le r 1)
    omega
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  change m*r + m + (r+1) - (r + r.choose 2) = _
  omega

/-- Removing a zero node decreases the two capacities and leaves
the number of retained vertices fixed. -/
theorem inverse_drop {n d k : ℕ} (hn : d ≤ n) (hk : k ≤ d) :
    z^k * (1-z^(d+1-k)) * inverseCoeff (n+1) (d+1) k =
      -(z^(n+1) * inverseCoeff n d k) := by
  have ht : d - k ≤ n - k := by omega
  have he : (n+1-k)*(d+1-k) - (d+1-k).choose 2 =
      (n-k)*(d-k) - (d-k).choose 2 + (n-k+1) := by
    rw [show n+1-k = n-k+1 by omega, show d+1-k = d-k+1 by omega, drop_exponent _ _ ht]
    omega
  rw [inverseCoeff, inverseCoeff, he, show d+1-k = d-k+1 by omega, pow_succ (-1:QQt),
    phi_succ, pow_add z ((n-k)*(d-k)-(d-k).choose 2), show n+1 = k + (n-k+1) by omega, pow_add z k]
  field_simp [one_sub_z_ne (Nat.succ_pos (d-k)), phi_ne]

/-- A linear combination of the constant terms with up to d positions. -/
def invertBlock (n d : ℕ) (f : ℕ → QQt) := ∑ k ∈ range (d+1), inverseCoeff n d k * f k

/-- With no positions the transform evaluates just the initial term. -/
theorem invertBlock_zero (n : ℕ) (f : ℕ → QQt) : invertBlock n 0 f = f 0 := by
  simp [invertBlock, inverseCoeff, phi]

/-- Remove the first position by subtracting its zero-node contribution.
The remaining inverse transform has one fewer position and letter. -/
theorem invertBlock_succ {n d : ℕ} (hn : d ≤ n) (f : ℕ → QQt) :
    (1-z^(d+1)) * invertBlock (n+1) (d+1) f =
      invertBlock n d (fun k => f (k+1) - z^(n+1) * f k) := by
  have hh : ∀ k ∈ range (d+1+1), (1-z^(d+1)) * (inverseCoeff (n+1) (d+1) k * f k) =
      (1-z^k) * inverseCoeff (n+1) (d+1) k * f k +
      z^k * (1-z^(d+1-k)) * inverseCoeff (n+1) (d+1) k * f k := by
    intro k hk
    have hp := pow_add z k (d+1-k)
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))] at hp
    linear_combination - (inverseCoeff (n+1) (d+1) k * f k) * hp
  rw [invertBlock, mul_sum, sum_congr rfl hh, sum_add_distrib, sum_range_succ'
    (fun k => (1-z^k) * inverseCoeff (n+1) (d+1) k * f k), sum_range_succ
    (fun k => z^k * (1-z^(d+1-k)) * inverseCoeff (n+1) (d+1) k * f k)]
  simp only [pow_zero, Nat.sub_self, sub_self, zero_mul, mul_zero, add_zero, inverse_keep]
  rw [← sum_add_distrib, invertBlock]
  refine sum_congr rfl fun k hk => ?_
  rw [inverse_drop hn (Nat.le_of_lt_succ (mem_range.mp hk))]
  ring

variable {ι : Type*} [DecidableEq ι]

/-- Evaluation of k successive positions of one block. An unused node
leaves the alphabet fixed. Choosing a letter removes it. The terminal
function may depend on all remaining letters. -/
def positions (x : ι → QQt) (f : Finset ι → QQt) : ℕ → Finset ι → QQt
  | 0, S => f S
  | k+1, S => z ^ S.card * positions x f k S +
      ∑ i ∈ S, eta * residue z x S i * positions x f k (S.erase i)

/-- After inversion, one position consumes exactly one letter. -/
theorem invert_positions (x : ι → QQt) (f : Finset ι → QQt) (S : Finset ι)
    {d : ℕ} (hd : d+1 ≤ S.card) :
    (1-z^(d+1)) * invertBlock S.card (d+1) (fun k => positions x f k S) =
      ∑ i ∈ S, eta * residue z x S i *
        invertBlock (S.erase i).card d (fun k => positions x f k (S.erase i)) := by
  have hn : S.card - 1 + 1 = S.card := by omega
  have he : (1-z^(d+1)) * invertBlock S.card (d+1) (fun k => positions x f k S) =
      invertBlock (S.card-1) d (fun k =>
        ∑ i ∈ S, eta * residue z x S i * positions x f k (S.erase i)) := by
    have hh := invertBlock_succ (n := S.card - 1) (d := d) (by omega) (fun k => positions x f k S)
    simp only [hn, positions, add_sub_cancel_left] at hh
    exact hh
  rw [he, invertBlock]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [card_erase_of_mem hi, invertBlock, mul_sum]
  exact sum_congr rfl fun k _ => mul_left_comm _ _ _
end MacdonaldFlow.Kernel
