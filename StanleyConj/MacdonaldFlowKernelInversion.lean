import StanleyConj.MacdonaldFlowKernelSource

/-!
# Inversion of the constant-term transform of one block

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. Step 1 shows that one block of intermediate
vertices acts on the source letters as one elementary shift. This
module and `MacdonaldFlowKernelSubset` prove the inversion formula (4)
of the source note for one block.

## Notation

Work in the field ℚ(q,t) of rational functions in independent q and t
(`QQt`), with z := t/q (`MacdonaldFlow.z`) and η := 1 − z
(`MacdonaldFlow.eta`). Put φ_k := ∏_{i=1}^{k} (1 − z^i)
(`MacdonaldFlow.phi`) and C(m,2) := m(m − 1)/2. For an alphabet x and a
finite set S of available letters, ρ_S(i) is the residue of
`MacdonaldFlowKernelSource`. For a function f on finite sets of
letters, the transform P_k(S) of k positions of a block (`positions`)
is defined by

    P_0(S) := f(S),
    P_{k+1}(S) := z^|S| P_k(S) + ∑_{i ∈ S} η ρ_S(i) P_k(S ∖ {i}).

One position either uses the zero node, with factor z^|S|, or selects
the letter xᵢ, with factor η ρ_S(i), and removes it from the alphabet of
the remaining positions. In the source note this is the iterated
constant term V_k. The inversion coefficients and the inversion
combination of a sequence f(0), f(1), … are

    c(n,d,k) := (−1)^(d−k) z^((n−k)(d−k) − C(d−k,2)) / (φ_k φ_{d−k})   (`inverseCoeff`),
    I_{n,d}(f) := ∑_{k=0}^{d} c(n,d,k) f(k)                          (`invertBlock`).

## Main results

* `MacdonaldFlow.Kernel.invertBlock_succ`: for d ≤ n,
  (1 − z^(d+1)) I_{n+1,d+1}(f) = I_{n,d}(k ↦ f(k+1) − z^(n+1) f(k)).
* `MacdonaldFlow.Kernel.invert_positions`: for d + 1 ≤ |S|, the
  combination (1 − z^(d+1)) I_{|S|,d+1}(k ↦ P_k(S)) equals
  ∑_{i ∈ S} η ρ_S(i) I_{|S|−1,d}(k ↦ P_k(S ∖ {i})). The zero-node terms
  cancel, so after inversion each position selects one letter.

## Sources

The inversion formula (4) and its derivation from (3) are in the note
`bdd_kernel_flows.md`, §2, on the unpushed branch
`codex/bdd-circular-lattice` (commit `fd31fdf`). The Lean proof does not
use (3). It writes 1 − z^(d+1) = (1 − z^k) + z^k (1 − z^(d+1−k)) in the
k-th term and removes one position at a time. The Lean outline is
step 1 of `notes/inprogress/macdonald_flow_polytope/lean_formalization.md`,
section “From edges to shifts”.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

/-- The parameter z = t/q is nonzero in ℚ(q,t). -/
theorem z_ne : z ≠ 0 := div_ne_zero macT_ne_zero macQ_ne_zero

/-- For a > 0, 1 − z^a ≠ 0 in ℚ(q,t), since z^a = q^(−a) t^a is not 1. -/
theorem one_sub_z_ne {a : ℕ} (ha : 0 < a) : 1 - z ^ a ≠ 0 := by
  apply sub_ne_zero.mpr
  apply Ne.symm
  have he : z ^ a = macQ ^ (-(a:ℤ)) * macT ^ (a:ℤ) := by
    rw [z, div_pow, zpow_neg, zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_comm]
  rw [he]
  exact MacPieri.qt_zpow_ne_one (by omega)

/-- Each φ_k := ∏_{i=1}^{k} (1 − z^i) is nonzero. Hence the denominators
of the block weight and of the inversion coefficients are nonzero. -/
theorem phi_ne (k : ℕ) : phi k ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => one_sub_z_ne (by omega)

/-- φ_{k+1} = φ_k (1 − z^(k+1)). -/
theorem phi_succ (k : ℕ) : phi (k+1) = phi k * (1 - z ^ (k+1)) :=
  prod_range_succ _ _

/-- The coefficient c(n,d,k) := (−1)^(d−k) z^((n−k)(d−k) − C(d−k,2)) /
(φ_k φ_{d−k}) of the transform of k positions in the inversion formula
(4), for a block of d positions on an alphabet of n letters. Here
C(m,2) := m(m − 1)/2. The differences are differences of natural
numbers, truncated at zero. They agree with the integer differences
when k ≤ d ≤ n. -/
def inverseCoeff (n d k : ℕ) : QQt :=
  (-1) ^ (d-k) * z ^ ((n-k)*(d-k) - (d-k).choose 2) / (phi k * phi (d-k))

/-- (1 − z^(k+1)) c(n+1, d+1, k+1) = c(n, d, k). Removing a position that
selects a letter lowers n, d and k by one. -/
theorem inverse_keep (n d k : ℕ) :
    (1-z^(k+1)) * inverseCoeff (n+1) (d+1) (k+1) = inverseCoeff n d k := by
  rw [inverseCoeff, inverseCoeff, Nat.add_sub_add_right, Nat.add_sub_add_right, phi_succ]
  field_simp [one_sub_z_ne (Nat.succ_pos k)]

/-- For natural numbers r ≤ m, (m+1)(r+1) − C(r+1,2) = (m r − C(r,2)) + m + 1. -/
theorem drop_exponent (m r : ℕ) (h : r ≤ m) :
    (m+1)*(r+1) - (r+1).choose 2 = (m*r - r.choose 2) + m + 1 := by
  have hb : r.choose 2 ≤ m*r := by
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul h (Nat.sub_le r 1)
    omega
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  change m*r + m + (r+1) - (r + r.choose 2) = _
  omega

/-- For k ≤ d ≤ n, z^k (1 − z^(d+1−k)) c(n+1, d+1, k) = −z^(n+1) c(n, d, k).
Removing a position that uses the zero node lowers n and d by one and
keeps k. -/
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

/-- The inversion combination I_{n,d}(f) := ∑_{k=0}^{d} c(n,d,k) f(k) of
the values f(0), …, f(d). When f(k) is the transform of k positions,
this is the right side of the inversion formula (4). -/
def invertBlock (n d : ℕ) (f : ℕ → QQt) := ∑ k ∈ range (d+1), inverseCoeff n d k * f k

/-- I_{n,0}(f) = f(0). -/
theorem invertBlock_zero (n : ℕ) (f : ℕ → QQt) : invertBlock n 0 f = f 0 := by
  simp [invertBlock, inverseCoeff, phi]

/-- For d ≤ n,

    (1 − z^(d+1)) I_{n+1,d+1}(f) = I_{n,d}(k ↦ f(k+1) − z^(n+1) f(k)).

The proof writes 1 − z^(d+1) = (1 − z^k) + z^k (1 − z^(d+1−k)) in the
k-th term and applies `inverse_keep` and `inverse_drop`. -/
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

/-- The transform P_k(S) of k successive positions of one block on the
remaining alphabet S, for the letters x and the terminal function f.
It is defined by P_0(S) := f(S) and

    P_{k+1}(S) := z^|S| P_k(S) + ∑_{i ∈ S} η ρ_S(i) P_k(S ∖ {i}).

One position either uses the zero node, with factor z^|S|, and leaves
the alphabet unchanged, or selects xᵢ, with factor η ρ_S(i), and
removes it. The terminal function may depend on the remaining
alphabet. -/
def positions (x : ι → QQt) (f : Finset ι → QQt) : ℕ → Finset ι → QQt
  | 0, S => f S
  | k+1, S => z ^ S.card * positions x f k S +
      ∑ i ∈ S, eta * residue z x S i * positions x f k (S.erase i)

/-- If d + 1 ≤ |S|, then

    (1 − z^(d+1)) I_{|S|,d+1}(k ↦ P_k(S))
      = ∑_{i ∈ S} η ρ_S(i) I_{|S∖{i}|,d}(k ↦ P_k(S ∖ {i})).

After inversion, each position selects exactly one letter. This is the
induction step of `subset_inversion`. -/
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
