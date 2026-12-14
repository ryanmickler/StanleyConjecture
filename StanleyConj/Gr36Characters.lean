import StanleyConj.Gr36Betti
import StanleyConj.Schur

/-!
# Torus characters of the Plücker Betti modules from the Euler characteristic

This module proves that, given the rank witnesses of `Gr36Betti` for the whole family of
complexes and weight data bounded by it, the alternating character of the free modules
determines the torus character of the homology at the origin in every homological and internal
degree. Each internal degree of the characteristic-zero Betti table occurs in only one
homological degree, so the alternating sum determines each term. This is the second half of the
numerical deduction in `notes/inprogress/macdonald_flow_polytope/plucker_resolution.md`, §4.

**Source.** Gruson, Sam and Weyman, *Moduli of Abelian varieties, Vinberg θ-groups, and free
resolutions*, [arXiv:1203.2575v2, §6.3, pp. 30–31](https://arxiv.org/pdf/1203.2575v2#page=30),
list the partitions of the terms F_1, …, F_10 of the minimal resolution of the cone over Gr(3,6)
before Remark 6.11. Here a partition λ of size 3j listed for F_i is read as the Schur polynomial
s_λ(x_0, …, x_5) in internal degree j, the character of S_λ(ℂ⁶) under the diagonal torus of GL₆.

**Notation.**
* A *content* w ∈ ℕ⁶ (`Gr36.Betti.Content`) is the exponent of the torus weight x^w.
* χ_ij (`Gr36.Betti.grusonSamWeyman2013_sec_6_3_character i j`) is the sum of s_λ over the
  partitions λ of size 3j listed for F_i.
* `Gr36.Betti.euler n f` is the alternating sum Σ_{i<n} (−1)^i f(i).
* *Weight data* for the family C of `Gr36Betti` (`Gr36.Betti.WeightData C`) give, for each
  content w, a family of complexes C_w (`strand w`), intended as the part of content w of C. Lean
  requires only that the sizes and homology dimensions of C_w are at most those of C and that its
  alternating sums of sizes are the prescribed ones.
* s_ij, h_ij, rank d_ij, b_ij and r_ij are as in `Gr36Betti`.

**Main result.** `Gr36.Betti.grusonSamWeyman2013_sec_6_3_character_of_pivots`: given a family C
with the sizes s_ij of the raw resolution, rank witnesses for the ranks r_ij and weight data, the
homology of C_w in homological degree i and internal degree j has dimension equal to the
coefficient of x^w in χ_ij.

The alternating character of the free modules (the field `signed` of `WeightData`) and the
verification of the matrices are explicit hypotheses. The result concerns torus characters. It
does not construct an action of GL₆ on the maps.
-/

noncomputable section

open Finset SymFun

namespace Gr36.Betti

/-- Contents: exponent vectors w ∈ ℕ⁶ of torus weights x^w, whose a-th entry counts the label a. -/
abbrev Content := Fin 6 →₀ ℕ

/-- The Schur polynomial s_λ(x_0, …, x_5) over ℚ of the partition λ with the given weakly
decreasing row lengths: the Jacobi–Trudi determinant `SymFun.schur` evaluated in six variables
by `SymFun.toPoly 6`. -/
def sixSchur (rows : List ℕ) (h : rows.SortedGE) : MvPolynomial (Fin 6) ℚ :=
  toPoly 6 (schur (YoungDiagram.ofRowLens rows h))

/-- The torus character of the generators of F_i in internal degree j listed by Gruson, Sam and
Weyman, arXiv:1203.2575v2, §6.3, pp. 30–31: the sum of s_λ(x_0, …, x_5) over the partitions λ
of size 3j listed for F_i, and 0 where none is listed. The source lists (5,4²,3²,2) twice for
F_5. -/
def grusonSamWeyman2013_sec_6_3_character : ℕ → ℕ → MvPolynomial (Fin 6) ℚ
  | 0, 0 => 1
  | 1, 2 => sixSchur [2,1,1,1,1] (by decide)
  | 2, 3 => sixSchur [2,2,2,2,1] (by decide) + sixSchur [3,2,1,1,1,1] (by decide)
  | 3, 4 => sixSchur [3,3,2,2,1,1] (by decide)
  | 3, 5 => sixSchur [3,3,3,3,3] (by decide) + sixSchur [5,2,2,2,2,2] (by decide)
  | 4, 6 => sixSchur [4,4,4,2,2,2] (by decide) + sixSchur [4,4,3,3,3,1] (by decide) +
      sixSchur [5,3,3,3,2,2] (by decide)
  | 5, 7 => 2 * sixSchur [5,4,4,3,3,2] (by decide)
  | 6, 8 => sixSchur [5,5,4,4,4,2] (by decide) + sixSchur [5,5,5,3,3,3] (by decide) +
      sixSchur [6,4,4,4,3,3] (by decide)
  | 7, 9 => sixSchur [7,4,4,4,4,4] (by decide) + sixSchur [5,5,5,5,5,2] (by decide)
  | 7, 10 => sixSchur [6,6,5,5,4,4] (by decide)
  | 8, 11 => sixSchur [6,6,6,6,5,4] (by decide) + sixSchur [7,6,5,5,5,5] (by decide)
  | 9, 12 => sixSchur [7,6,6,6,6,5] (by decide)
  | 10, 14 => sixSchur [7,7,7,7,7,7] (by decide)
  | _, _ => 0

local notation "gsw" => grusonSamWeyman2013_sec_6_3_betti
local notation "χ" => grusonSamWeyman2013_sec_6_3_character

/-- Where the source's Betti number b_ij is zero, the listed character is zero. -/
theorem character_zero {i j : ℕ} (h : gsw i j = 0) : χ i j = 0 := by
  by_cases hi : i < 11
  · by_cases hj : j < 15
    · interval_cases i <;> interval_cases j <;> first | rfl | contradiction
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hj)
      interval_cases i <;> rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hi)
    rfl

/-- If b_ij ≠ 0, then i ≤ 10 and b_kj = 0 for every other k ≤ 10: each internal degree of the
table occurs in only one homological degree. -/
theorem unique_degree {i j : ℕ} (hi : gsw i j ≠ 0) :
    i < 11 ∧ ∀ k ∈ range 11, k ≠ i → gsw k j = 0 := by
  have tab : ∀ a : Fin 11, ∀ b : Fin 15, gsw a b ≠ 0 →
      ∀ k ∈ range 11, k ≠ a.val → gsw k b = 0 := by decide +kernel
  by_cases hx : i < 11
  · by_cases hy : j < 15
    · exact ⟨hx, tab ⟨i,hx⟩ ⟨j,hy⟩ hi⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hy)
      interval_cases i <;> exact (hi rfl).elim
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hx)
    exact (hi rfl).elim

/-- The alternating sum Σ_{i<n} (−1)^i f(i). -/
def euler (n : ℕ) (f : ℕ → ℚ) : ℚ := ∑ i ∈ range n, (-1 : ℚ)^i * f i

/-- In each internal degree j, Σ_{i<n} (−1)^i h_ij = Σ_{i<n} (−1)^i s_ij + (−1)^n rank d_nj.
The correction is the rank of the differential out of degree n, which vanishes when the complex
has no terms in degree n and above. -/
theorem Reduction.euler_eq (D : Reduction) (j n : ℕ) :
    euler n (fun i => D.betti i j) = euler n (fun i => D.size i j) +
      (-1 : ℚ)^n * D.imageDim n j := by
  induction n with
  | zero =>
    have hz : D.imageDim 0 j = 0 := by simp [Reduction.imageDim, D.first]
    simp [euler, hz]
  | succ n ih =>
    unfold euler at *
    rw [sum_range_succ, sum_range_succ, ih, pow_succ]
    dsimp only
    rw [D.size_eq n j]
    push_cast
    ring

/-- Weight data for the family of complexes C: for each content w, a family of complexes C_w
(`strand w`), intended as the part of C of content w. The structure requires only that the sizes
and homology dimensions of C_w are at most those of C (`size_le`, `betti_le`), and that in each
internal degree j the alternating sum over i < 11 of the sizes of C_w equals the alternating sum
of the coefficients of x^w in the listed characters χ_ij (`signed`). The strands are not required to
add up to C. The last condition concerns only the sizes of the free terms. -/
structure WeightData (C : Reduction) where
  strand : Content → Reduction
  size_le : ∀ w i j, (strand w).size i j ≤ C.size i j
  betti_le : ∀ w i j, (strand w).betti i j ≤ C.betti i j
  signed : ∀ w j, euler 11 (fun i => (strand w).size i j) =
    euler 11 (fun i => MvPolynomial.coeff w (χ i j))

/-- Let C have the sizes s_ij of the raw resolution and rank witnesses for the ranks r_ij, and
let W be weight data for C, with strands C_w. Then for every content w and all i and j, the
homology of C_w in homological degree i and internal degree j has dimension equal to the
coefficient of x^w in the character χ_ij of F_i in internal degree j listed by Gruson, Sam and
Weyman, arXiv:1203.2575v2, §6.3, pp. 30–31. The homology of C is the source's table
(`grusonSamWeyman2013_sec_6_3_betti_of_pivots`), so by `betti_le` the homology of C_w lies in at
most one homological degree for each j, and the alternating sum determines it. This
concerns torus characters only. It does not construct an action of GL₆ on the maps. -/
theorem grusonSamWeyman2013_sec_6_3_character_of_pivots
    (C : Reduction) (hs : C.size = schreyerSize) (hp : C.HasPivots pivotCount)
    (W : WeightData C) (w : Content) (i j : ℕ) :
    ((W.strand w).betti i j : ℚ) = MvPolynomial.coeff w (χ i j) := by
  have ht := grusonSamWeyman2013_sec_6_3_betti_of_pivots C hs hp
  have vanish (k : ℕ) (hk : gsw k j = 0) : (W.strand w).betti k j = 0 := by
    have h := W.betti_le w k j
    rw [ht, hk] at h
    exact Nat.eq_zero_of_le_zero h
  by_cases hi : gsw i j = 0
  · simp [vanish i hi, character_zero hi]
  obtain ⟨hlt, only⟩ := unique_degree hi
  have top : (W.strand w).imageDim 11 j = 0 := by
    have h := W.size_le w 11 j
    rw [hs, show schreyerSize 11 j = 0 from rfl, (W.strand w).size_eq] at h
    omega
  have h := (W.strand w).euler_eq j 11
  rw [top, Nat.cast_zero, mul_zero, add_zero, W.signed] at h
  unfold euler at h
  rw [sum_eq_single_of_mem i (mem_range.mpr hlt),
      sum_eq_single_of_mem i (mem_range.mpr hlt)] at h
  · exact mul_left_cancel₀ (pow_ne_zero i (by norm_num : (-1 : ℚ) ≠ 0)) h
  · intro k hk hne
    simp [character_zero (only k hk hne)]
  · intro k hk hne
    simp [vanish k (only k hk hne)]

end Gr36.Betti
