import StanleyConj.ZetaStripTranslations

/-!
# The shear subgroup of the strip cone

Section 2 of `notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e, 12 December 2026)
obtains the shears from translations and the Hamiltonians bA and
the 2 × 2 minors of A. Separate skew symmetry in the two pairs of
indices gives the required linear combination of minor Hamiltonians.
-/

open Geo Matrix MvPolynomial
open scoped Matrix
namespace UnionCorr.StripCone
noncomputable section
open MonSymm
variable {n : ℕ}
local notation "I" => tangentConeIdeal (Yideal n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "GLY" => GL (YCoord n) ℂ
local notation "PolyY" => MvPolynomial (YCoord n) ℂ
local notation "T" => (Polynomial.X : Polynomial ℂ)
local notation "K" => (Polynomial.C : ℂ →+* Polynomial ℂ)
local notation "Pair" => Option (Fin n × Fin n)


/-- The bracket differentiates a product in the Hamiltonian slot. -/
theorem bracket_mul (f g h : PolyY) :
    bracket (f*g) h = f * bracket g h + g * bracket f h := by
  unfold bracket
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_mul, pderiv_mul]
  ring

/-- The bracket is additive in the Hamiltonian, in subtraction form. -/
theorem bracket_sub (f g h : PolyY) :
    bracket (f-g) h = bracket f h - bracket g h := by
  unfold bracket
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, map_sub]
  ring

/-- A momentum coordinate differentiates in the paired base coordinate. -/
theorem bracket_pos (s : Pair) (f : PolyY) :
    bracket (X (pos s)) f = pderiv (base s) f := by
  simp [bracket, pderiv_X, Pi.single_apply, pos_injective.eq_iff, pos_ne_base, ite_mul]

/-- A base coordinate gives the negative paired derivative. -/
theorem bracket_base (s : Pair) (f : PolyY) :
    bracket (X (base s)) f = -pderiv (pos s) f := by
  have hn (i j : Pair) : base i ≠ pos j := (pos_ne_base j i).symm
  simp [bracket, pderiv_X, Pi.single_apply, base_injective.eq_iff, hn, ite_mul]

/-- Subtracting the Hamiltonian field of bA from a B translation
gives an arbitrary entry of A times the a derivative. -/
theorem A_pderiv_mem (hn : 4 ≤ n) (i j : Fin n) {f : PolyY} (hf : f ∈ I) :
    X (.c (.A i j)) * pderiv .ap f ∈ I := by
  have h := bracket_mem hn (bA_mem hn i j)
    ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)) hf
  change bracket (X (base none) * X (pos (some (i,j)))) f ∈ I at h
  rw [bracket_mul, bracket_pos, bracket_base, mul_neg, ← sub_eq_add_neg] at h
  have he := (I).sub_mem (b_pderiv_mem hn j i hf) h
  simp only [base, pos, sub_sub_cancel] at he
  exact he

/-- Sum a family in the ideal modulo antisymmetric terms. Averaging
over a transposition is legitimate over ℂ. -/
private theorem sum_swap_mem (u : Fin n → Fin n → PolyY)
    (h : ∀ i j, u i j + u j i ∈ I) : ∑ i, ∑ j, u i j ∈ I := by
  let x := ∑ i, ∑ j, u i j
  have he : x + x ∈ I := by
    change x + (∑ i, ∑ j, u i j) ∈ I
    rw [Finset.sum_comm]
    unfold x
    rw [← Finset.sum_add_distrib]
    refine (I).sum_mem fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact (I).sum_mem fun j _ => h i j
  rw [← two_mul, ← map_ofNat (C : ℂ →+* PolyY) 2] at he
  have h' := (I).mul_mem_left (C (2:ℂ)⁻¹) he
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0), map_one, one_mul] at h'

/-- The four terms from interchanging the row and column indices independently
give exactly the Hamiltonian of a minor, with its tensor coefficient. -/
theorem MinorShear.four_terms (hn : 4 ≤ n) {R : Mat →ₗ[ℂ] Mat} (h : MinorShear R)
    {f : PolyY} (hf : f ∈ I) (i j k l : Fin n) :
    let u := fun i j k l : Fin n =>
      pderiv (.c (.B j i)) f * (C (tensor R i j k l) * X (.c (.A k l)))
    (u i j k l + u k j i l) + (u i l k j + u k l i j) ∈ I := by
  have hm := bracket_mem hn (minor_mem hn i j k l) (minor_degree i j k l) hf
  change bracket (X (pos (some (i,j))) * X (pos (some (k,l))) -
    X (pos (some (i,l))) * X (pos (some (k,j)))) f ∈ I at hm
  rw [bracket_sub, bracket_mul, bracket_mul, bracket_pos, bracket_pos, bracket_pos, bracket_pos] at hm
  have h₁ : tensor R k j i l = -tensor R i j k l := eq_neg_of_add_eq_zero_left (h k j i l).1
  have h₂ : tensor R i l k j = -tensor R i j k l := eq_neg_of_add_eq_zero_left (h i l k j).2
  dsimp only
  rw [h₁, h₂, ← h.symmetric i j k l, map_neg]
  convert (I).mul_mem_left (C (tensor R i j k l)) hm using 1
  simp only [pos, base]
  ring

/-- Separate alternation makes the vector field of R a sum of minor
Hamiltonians. The two averaging steps include repeated indices. -/
theorem MinorShear.deriv_mem (hn : 4 ≤ n) {R : Mat →ₗ[ℂ] Mat} (h : MinorShear R)
    {f : PolyY} (hf : f ∈ I) :
    ∑ i, ∑ j, pderiv (.c (.B j i)) f * extendedShear R (blockA X) j i ∈ I := by
  let u := fun i j k l : Fin n =>
    pderiv (.c (.B j i)) f * (C (tensor R i j k l) * X (.c (.A k l)))
  simp only [extendedShear, blockA, algebraMap_eq, Finset.mul_sum]
  change ∑ i, ∑ j, ∑ k, ∑ l, u i j k l ∈ I
  have he (i : Fin n) : ∑ j, ∑ k, ∑ l, u i j k l = ∑ k, ∑ j, ∑ l, u i j k l :=
    Finset.sum_comm
  simp_rw [he]
  apply sum_swap_mem
  intro i k
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  apply sum_swap_mem
  intro j l
  exact h.four_terms hn hf i j k l

/-- The simultaneous velocities of the a and B coordinates. -/
def shearField (R : Mat →ₗ[ℂ] Mat) (l : Mat →ₗ[ℂ] ℂ) (N : Mat) : YCoord n → PolyY
  | .ap => extendedForm l (blockA X)
  | .c (.B j i) => extendedShear R (blockA X) j i + X (.c .Bp) * C (N j i)
  | _ => 0

/-- Shear velocities depend only on A and b, which are fixed on each line. -/
theorem shear_stationary (R : Mat →ₗ[ℂ] Mat) (l : Mat →ₗ[ℂ] ℂ) (N : Mat) :
    Stationary (shearField R l N) := by
  intro m
  rcases m with _ | (_ | _ | _) <;>
    simp [shearField, extendedForm, extendedShear, blockA, line, algebraMap_eq,
      Polynomial.algebraMap_apply]

/-- The sum of all three shear derivations preserves the scheme ideal. -/
theorem velocity_mem (hn : 4 ≤ n) {R : Mat →ₗ[ℂ] Mat} (h : MinorShear R)
    (l : Mat →ₗ[ℂ] ℂ) (N : Mat) (f : PolyY) (hf : f ∈ I) :
    velocity (shearField R l N) f ∈ I := by
  rw [velocity, sum_pairs, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [pos, base, shearField, mul_zero, add_zero, zero_add, mul_add, Finset.sum_add_distrib]
  apply (I).add_mem
  · simp only [extendedForm, blockA, Finset.mul_sum]
    refine (I).sum_mem fun i _ => (I).sum_mem fun j _ => ?_
    rw [mul_comm, mul_assoc]
    exact (I).mul_mem_left _ (A_pderiv_mem hn i j hf)
  · apply (I).add_mem (h.deriv_mem hn hf)
    refine (I).sum_mem fun i _ => (I).sum_mem fun j _ => ?_
    rw [← mul_assoc, mul_comm (pderiv _ f)]
    exact (I).mul_mem_right _ (b_pderiv_mem hn j i hf)

end
end UnionCorr.StripCone
