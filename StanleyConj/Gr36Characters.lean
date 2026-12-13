import StanleyConj.Gr36Betti
import StanleyConj.Schur

/-!
# Recovering the six-variable Plücker characters from the Euler sum

The characteristic-zero Betti table has just one homological degree in
each nonempty internal degree. Thus the alternating torus character of
the free modules determines all the homology characters at the origin
as soon as the numerical rank bounds are known. We use the partitions
of Gruson, Sam and Weyman, *Moduli of Abelian varieties, Vinberg θ-groups,
and free resolutions*, [arXiv:1203.2575v2, §6.3, pp. 30–31](https://arxiv.org/pdf/1203.2575v2#page=30),
in the displays before Remark 6.11. The calculation of the alternating
character and verification of the matrices are explicit hypotheses.
-/

noncomputable section

open Finset SymFun

namespace Gr36.Betti

/-- Torus exponents record the six multiplicities of the labels in the triples. -/
abbrev Content := Fin 6 →₀ ℕ

/-- Schur polynomial in the six weights of the defining representation. -/
def sixSchur (rows : List ℕ) (h : rows.SortedGE) : MvPolynomial (Fin 6) ℚ :=
  toPoly 6 (schur (YoungDiagram.ofRowLens rows h))

/-- Gruson, Sam and Weyman, arXiv:1203.2575v2, §6.3, pp. 30–31, the Schur
list immediately before Remark 6.11. A partition of size 3j denotes a
generator of internal degree j. Repetition in degree five means two copies. -/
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

/-- Outside the numerical table every Schur list is empty. -/
theorem character_zero {i j : ℕ} (h : gsw i j = 0) : χ i j = 0 := by
  by_cases hi : i < 11
  · by_cases hj : j < 15
    · interval_cases i <;> interval_cases j <;> first | rfl | contradiction
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hj)
      interval_cases i <;> rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hi)
    rfl

/-- The entire shift determines the homological degree in this table. -/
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

/-- Alternating sum of a bounded sequence of rational multiplicities. -/
def euler (n : ℕ) (f : ℕ → ℚ) : ℚ := ∑ i ∈ range n, (-1 : ℚ)^i * f i

/-- Rank-nullity in the strands gives the Euler formula, with the top
boundary correction if the strand is truncated early. -/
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

/-- Numerical data needed from a torus decomposition. The total complex
bounds the size of every weight space and its homology. The equality only
involves the sizes of the free terms, before taking any differentials. -/
structure WeightData (C : Reduction) where
  strand : Content → Reduction
  size_le : ∀ w i j, (strand w).size i j ≤ C.size i j
  betti_le : ∀ w i j, (strand w).betti i j ≤ C.betti i j
  signed : ∀ w j, euler 11 (fun i => (strand w).size i j) =
    euler 11 (fun i => MvPolynomial.coeff w (χ i j))

/-- For every weight, the numerical rank witnesses and the alternating
character of the free terms suffice to deduce the complete characteristic-zero
Schur list of Gruson, Sam and Weyman, arXiv:1203.2575v2, §6.3, pp. 30–31,
as a torus character. This does not construct an action of GL₆ on the maps. -/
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
