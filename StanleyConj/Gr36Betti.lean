import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Graded Betti numbers for the Plücker cone of Gr(3,6)

Gruson, Sam and Weyman, *Moduli of Abelian varieties, Vinberg θ-groups, and
free resolutions*, [arXiv:1203.2575v2, §6.3, pp. 30–31](https://arxiv.org/pdf/1203.2575v2#page=30),
list the minimal resolution and the characteristic-zero Betti table immediately
before Remark 6.11. This file proves the numerical deduction from the sizes of a
Schreyer resolution and **lower bounds** on its ranks at the origin. Since the
target has no consecutive terms with the same shift, no upper bounds need to be
certified. The polynomial exactness and the rank witnesses are separate inputs.
-/

noncomputable section

open Module LinearMap

namespace Gr36.Betti

/-- A complex of graded vector spaces over ℂ. For a graded free resolution,
tensor with the residue field at the origin, then use the internal degree j.
The degree-zero differential is the zero endomorphism. -/
structure Reduction where
  size : ℕ → ℕ → ℕ
  d : ∀ i j, (Fin (size i j) → ℂ) →ₗ[ℂ] (Fin (size (i-1) j) → ℂ)
  first : ∀ j, d 0 j = 0
  consecutive : ∀ i j, range (d (i+1) j) ≤ ker (d i j)

namespace Reduction

/-- Dimension of the image in the strand of internal degree j. -/
def imageDim (C : Reduction) (i j : ℕ) : ℕ :=
  finrank ℂ (range (C.d i j))

/-- Homology dimension of the strand. On reduction of a graded free resolution
this is the graded Betti number in homological degree i and internal degree j. -/
def betti (C : Reduction) (i j : ℕ) : ℕ :=
  finrank ℂ ((ker (C.d i j)) ⧸
    (range (C.d (i+1) j)).comap (ker (C.d i j)).subtype)

/-- A strand splits numerically into homology and its two adjacent images. -/
theorem size_eq (C : Reduction) (i j : ℕ) :
    C.size i j = C.betti i j + C.imageDim i j + C.imageDim (i+1) j := by
  have h := ((range (C.d (i+1) j)).comap
    (ker (C.d i j)).subtype).finrank_quotient_add_finrank
  erw [(Submodule.comapSubtypeEquivOfLe (C.consecutive i j)).finrank_eq] at h
  have e := finrank_range_add_finrank_ker (C.d i j)
  rw [finrank_pi, Fintype.card_fin] at e
  unfold betti imageDim
  omega

/-- A lower bound can be witnessed by a list of vectors whose images are
linearly independent. Equivalently the composite with their column map is
injective. Only the nonzero bounds require witnesses. -/
def HasPivots (C : Reduction) (r : ℕ → ℕ → ℕ) : Prop :=
  ∀ i j, 0 < r i j → ∃ v : (Fin (r i j) → ℂ) →ₗ[ℂ] (Fin (C.size i j) → ℂ),
    Function.Injective ((C.d i j).comp v)

/-- The chosen independent images lie in the range of the differential. -/
theorem HasPivots.le {C : Reduction} {r : ℕ → ℕ → ℕ} (h : C.HasPivots r) (i j : ℕ) :
    r i j ≤ C.imageDim i j := by
  by_cases hp : 0 < r i j
  · obtain ⟨v, hv⟩ := h i j hp
    have hle := Submodule.finrank_mono (range_comp_le_range v (C.d i j))
    rw [finrank_range_of_inj hv, finrank_pi, Fintype.card_fin] at hle
    exact hle
  · exact (Nat.eq_zero_of_not_pos hp).le.trans (Nat.zero_le _)

/-- If the target has no adjacent terms of the same shift, an extra pivot
would have to cancel a generator where no generator remains. This proves
the exact image ranks from one-sided bounds, in every internal degree. -/
theorem imageDim_eq_of_separated (C : Reduction) (b r : ℕ → ℕ → ℕ)
    (hs : ∀ i j, C.size i j = b i j + r i j + r (i+1) j)
    (hsep : ∀ i j, b i j = 0 ∨ b (i+1) j = 0)
    (hp : ∀ i j, r i j ≤ C.imageDim i j) (i j : ℕ) : C.imageDim i j = r i j := by
  have hzero (k : ℕ) (hk : b k j = 0) :
      C.imageDim k j = r k j ∧ C.imageDim (k+1) j = r (k+1) j := by
    have := C.size_eq k j
    have := hs k j
    have := hp k j
    have := hp (k+1) j
    omega
  cases i with
  | zero =>
    have hz : C.imageDim 0 j = 0 := by simp [imageDim, C.first]
    have := hp 0 j
    omega
  | succ i =>
    rcases hsep i j with h|h
    · exact (hzero i h).2
    · exact (hzero (i+1) h).1

/-- A complex with the given sizes and enough pivots attains the entire
separated table. This implication also works one torus weight at a time. -/
theorem betti_eq_of_separated (C : Reduction) (b r : ℕ → ℕ → ℕ)
    (hs : ∀ i j, C.size i j = b i j + r i j + r (i+1) j)
    (hsep : ∀ i j, b i j = 0 ∨ b (i+1) j = 0)
    (hp : ∀ i j, r i j ≤ C.imageDim i j) : C.betti = b := by
  funext i j
  have h := C.size_eq i j
  simp only [hs, C.imageDim_eq_of_separated b r hs hsep hp] at h
  omega

end Reduction

/-- Gruson, Sam and Weyman, arXiv:1203.2575v2, §6.3, p. 31, the table before
Remark 6.11. Its column i and row j−i contribute a summand S(−j) in Fᵢ. -/
def grusonSamWeyman2013_sec_6_3_betti : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 1, 2 => 35
  | 2, 3 => 140
  | 3, 4 => 189
  | 3, 5 => 112
  | 4, 6 => 735
  | 5, 7 => 1080
  | 6, 8 => 735
  | 7, 9 => 112
  | 7, 10 => 189
  | 8, 11 => 140
  | 9, 12 => 35
  | 10, 14 => 1
  | _, _ => 0

/-- Free generators by homological and internal degree before the constant
entries in `tools/check_gr36_schreyer.py` are cancelled. -/
def schreyerSize : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 1, 2 => 35
  | 2, 3 => 140
  | 2, 4 => 80
  | 3, 4 => 269
  | 3, 5 => 417
  | 3, 6 => 29
  | 4, 5 => 305
  | 4, 6 => 983
  | 4, 7 => 160
  | 4, 8 => 1
  | 5, 6 => 219
  | 5, 7 => 1345
  | 5, 8 => 381
  | 5, 9 => 6
  | 6, 7 => 105
  | 6, 8 => 1150
  | 6, 9 => 508
  | 6, 10 => 15
  | 7, 8 => 35
  | 7, 9 => 622
  | 7, 10 => 409
  | 7, 11 => 20
  | 8, 9 => 8
  | 8, 10 => 206
  | 8, 11 => 198
  | 8, 12 => 15
  | 9, 10 => 1
  | 9, 11 => 38
  | 9, 12 => 53
  | 9, 13 => 6
  | 10, 12 => 3
  | 10, 13 => 6
  | 10, 14 => 1
  | _, _ => 0

/-- Required independent columns of dᵢ in degree j after reduction at the
origin. Every entry is a lower bound before applying the separation argument. -/
def pivotCount : ℕ → ℕ → ℕ
  | 3, 4 => 80
  | 4, 5 => 305
  | 4, 6 => 29
  | 5, 6 => 219
  | 5, 7 => 160
  | 5, 8 => 1
  | 6, 7 => 105
  | 6, 8 => 380
  | 6, 9 => 6
  | 7, 8 => 35
  | 7, 9 => 502
  | 7, 10 => 15
  | 8, 9 => 8
  | 8, 10 => 205
  | 8, 11 => 20
  | 9, 10 => 1
  | 9, 11 => 38
  | 9, 12 => 15
  | 10, 12 => 3
  | 10, 13 => 6
  | _, _ => 0

local notation "gsw" => grusonSamWeyman2013_sec_6_3_betti

/-- The numerical profile has the required separation and accounts for
every generator, including the shifts absent from the published table. -/
theorem schreyerSize_spec (i j : ℕ) :
    schreyerSize i j = gsw i j + pivotCount i j + pivotCount (i+1) j ∧
    (gsw i j = 0 ∨ gsw (i+1) j = 0) := by
  have test : ∀ a : Fin 11, ∀ b : Fin 15,
      schreyerSize a b = gsw a b + pivotCount a b + pivotCount (a.val+1) b ∧
        (gsw a b = 0 ∨ gsw (a.val+1) b = 0) := by decide +kernel
  by_cases hi : i < 11
  · by_cases hj : j < 15
    · exact test ⟨i, hi⟩ ⟨j, hj⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hj)
      interval_cases i <;> exact ⟨rfl, Or.inl rfl⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_lt hi)
    exact ⟨rfl, Or.inl rfl⟩

/-- Numerical part of Gruson, Sam and Weyman, arXiv:1203.2575v2, §6.3,
pp. 30–31, conditional on the indicated sizes and independent images in
a reduced complex. The polynomial resolution, its reduction and the rank
witnesses must be supplied to apply this to the affine Plücker cone. -/
theorem grusonSamWeyman2013_sec_6_3_betti_of_pivots
    (C : Reduction) (hs : C.size = schreyerSize) (hp : C.HasPivots pivotCount) :
    C.betti = grusonSamWeyman2013_sec_6_3_betti := by
  apply C.betti_eq_of_separated _ pivotCount
  · intro i j
    rw [hs]
    exact (schreyerSize_spec i j).1
  · exact fun i j => (schreyerSize_spec i j).2
  · exact hp.le

end Gr36.Betti
