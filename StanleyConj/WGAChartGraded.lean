import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Complex.Basic

/-!
# Matrices of weighted homogeneous polynomials

A matrix `A` of polynomials is graded of degree `a` for row degrees `r` and column degrees `c`
if its entry `(i, j)` is weighted homogeneous of weight `a + c j - r i`.  Sums, products, powers,
block matrices, submatrices, determinants and adjugates of such matrices are again of this form.

These lemmas are used for the torus equivariance in `ChartTC` (algebraic window germ theorem,
note `window_germ_algebraic.tex` of `stanley/hidden_structure_2/`, version of 8 December 2026, ours
and unpublished, proof of Prop. 2.4:
"every block of `Θ⁻¹ X_λ Θ` is homogeneous of the degree `ε₁` for the grading of the basis by
the `d(b)`").
-/

open MvPolynomial Matrix

namespace UnionCorr

namespace WGA

noncomputable section

variable {σ G : Type*} [AddCommGroup G] (w : σ → G)

variable {ι κ ν ι' κ' ι₁ ι₂ κ₁ κ₂ : Type*}

/-- The entry `(i, j)` of `A` is weighted homogeneous of weight `a + c j - r i`. -/
def GrMat {ι κ : Type*} (r : ι → G) (c : κ → G) (a : G)
    (A : Matrix ι κ (MvPolynomial σ ℂ)) : Prop :=
  ∀ i j, IsWeightedHomogeneous w (A i j) (a + c j - r i)

/-- The entry `i` of `v` is weighted homogeneous of weight `a - r i`. -/
def GrVec {ι : Type*} (r : ι → G) (a : G) (v : ι → MvPolynomial σ ℂ) : Prop :=
  ∀ i, IsWeightedHomogeneous w (v i) (a - r i)

variable {w}

/-- A polynomial that is weighted homogeneous of weight `m` is weighted homogeneous of every
weight equal to `m`. -/
theorem isWeightedHomogeneous_of_eq {p : MvPolynomial σ ℂ} {m n : G}
    (h : IsWeightedHomogeneous w p m) (e : m = n) : IsWeightedHomogeneous w p n :=
  e ▸ h

/-- The sum of two weighted homogeneous polynomials of weight `m` is weighted homogeneous of
weight `m`. -/
theorem isWeightedHomogeneous_add {p q : MvPolynomial σ ℂ} {m : G}
    (hp : IsWeightedHomogeneous w p m) (hq : IsWeightedHomogeneous w q m) :
    IsWeightedHomogeneous w (p + q) m :=
  (mem_weightedHomogeneousSubmodule ℂ w m (p + q)).1
    ((weightedHomogeneousSubmodule ℂ w m).add_mem
      ((mem_weightedHomogeneousSubmodule ℂ w m p).2 hp)
      ((mem_weightedHomogeneousSubmodule ℂ w m q).2 hq))

/-- The negative of a weighted homogeneous polynomial of weight `m` is weighted homogeneous of
weight `m`. -/
theorem isWeightedHomogeneous_neg {p : MvPolynomial σ ℂ} {m : G}
    (hp : IsWeightedHomogeneous w p m) : IsWeightedHomogeneous w (-p) m :=
  (mem_weightedHomogeneousSubmodule ℂ w m (-p)).1
    ((weightedHomogeneousSubmodule ℂ w m).neg_mem
      ((mem_weightedHomogeneousSubmodule ℂ w m p).2 hp))

/-- The difference of two weighted homogeneous polynomials of weight `m` is weighted homogeneous
of weight `m`. -/
theorem isWeightedHomogeneous_sub {p q : MvPolynomial σ ℂ} {m : G}
    (hp : IsWeightedHomogeneous w p m) (hq : IsWeightedHomogeneous w q m) :
    IsWeightedHomogeneous w (p - q) m :=
  (mem_weightedHomogeneousSubmodule ℂ w m (p - q)).1
    ((weightedHomogeneousSubmodule ℂ w m).sub_mem
      ((mem_weightedHomogeneousSubmodule ℂ w m p).2 hp)
      ((mem_weightedHomogeneousSubmodule ℂ w m q).2 hq))

variable (w)

/-- The zero matrix is graded of every degree. -/
theorem GrMat.zero (r : ι → G) (c : κ → G) (a : G) :
    GrMat w r c a (0 : Matrix ι κ (MvPolynomial σ ℂ)) :=
  fun _ _ => isWeightedHomogeneous_zero ℂ w _

/-- The identity matrix is graded of degree `0` for equal row and column degrees. -/
theorem GrMat.one [DecidableEq ι] (r : ι → G) :
    GrMat w r r 0 (1 : Matrix ι ι (MvPolynomial σ ℂ)) := by
  intro i j
  by_cases h : i = j
  · subst h
    rw [Matrix.one_apply_eq]
    exact isWeightedHomogeneous_of_eq (isWeightedHomogeneous_one ℂ w) (by abel)
  · rw [Matrix.one_apply_ne h]
    exact isWeightedHomogeneous_zero ℂ w _

variable {w}

/-- The sum of two graded matrices of degree `a` is graded of degree `a`. -/
theorem GrMat.add {r : ι → G} {c : κ → G} {a : G} {A B : Matrix ι κ (MvPolynomial σ ℂ)}
    (hA : GrMat w r c a A) (hB : GrMat w r c a B) : GrMat w r c a (A + B) :=
  fun i j => isWeightedHomogeneous_add (hA i j) (hB i j)

/-- The difference of two graded matrices of degree `a` is graded of degree `a`. -/
theorem GrMat.sub {r : ι → G} {c : κ → G} {a : G} {A B : Matrix ι κ (MvPolynomial σ ℂ)}
    (hA : GrMat w r c a A) (hB : GrMat w r c a B) : GrMat w r c a (A - B) :=
  fun i j => isWeightedHomogeneous_sub (hA i j) (hB i j)

/-- The product of graded matrices of degrees `a` and `b` is graded of degree `a + b`. -/
theorem GrMat.mul [Fintype κ] {r : ι → G} {s : κ → G} {t : ν → G} {a b : G}
    {A : Matrix ι κ (MvPolynomial σ ℂ)} {B : Matrix κ ν (MvPolynomial σ ℂ)}
    (hA : GrMat w r s a A) (hB : GrMat w s t b B) : GrMat w r t (a + b) (A * B) := by
  intro i k
  rw [Matrix.mul_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_
  exact isWeightedHomogeneous_of_eq ((hA i j).mul (hB j k)) (by abel)

/-- The `n`-th power of a graded square matrix of degree `a` is graded of degree `n • a`. -/
theorem GrMat.pow [Fintype ι] [DecidableEq ι] {r : ι → G} {a : G}
    {A : Matrix ι ι (MvPolynomial σ ℂ)} (hA : GrMat w r r a A) :
    ∀ n : ℕ, GrMat w r r (n • a) (A ^ n)
  | 0 => by
    rw [pow_zero, zero_smul]
    exact GrMat.one w r
  | n + 1 => by
    rw [pow_succ, succ_nsmul]
    exact (GrMat.pow hA n).mul hA

/-- The product of a graded matrix of degree `a` and a graded vector of degree `b` is a graded
vector of degree `a + b`. -/
theorem GrMat.mulVec [Fintype κ] {r : ι → G} {s : κ → G} {a b : G}
    {A : Matrix ι κ (MvPolynomial σ ℂ)} {v : κ → MvPolynomial σ ℂ}
    (hA : GrMat w r s a A) (hv : GrVec w s b v) : GrVec w r (a + b) (A *ᵥ v) := by
  intro i
  show IsWeightedHomogeneous w (∑ j, A i j * v j) (a + b - r i)
  refine IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_
  exact isWeightedHomogeneous_of_eq ((hA i j).mul (hv j)) (by abel)

/-- A block matrix with graded blocks of degree `a` is graded of degree `a`. -/
theorem GrMat.fromBlocks {r₁ : ι₁ → G} {r₂ : ι₂ → G} {c₁ : κ₁ → G} {c₂ : κ₂ → G} {a : G}
    {A : Matrix ι₁ κ₁ (MvPolynomial σ ℂ)} {B : Matrix ι₁ κ₂ (MvPolynomial σ ℂ)}
    {C : Matrix ι₂ κ₁ (MvPolynomial σ ℂ)} {D : Matrix ι₂ κ₂ (MvPolynomial σ ℂ)}
    (hA : GrMat w r₁ c₁ a A) (hB : GrMat w r₁ c₂ a B) (hC : GrMat w r₂ c₁ a C)
    (hD : GrMat w r₂ c₂ a D) :
    GrMat w (Sum.elim r₁ r₂) (Sum.elim c₁ c₂) a (Matrix.fromBlocks A B C D) := by
  rintro (i | i) (j | j)
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j

/-- A submatrix of a graded matrix is graded for the restricted row and column degrees. -/
theorem GrMat.submatrix {r : ι → G} {c : κ → G} {a : G} {A : Matrix ι κ (MvPolynomial σ ℂ)}
    (f : ι' → ι) (g : κ' → κ) (hA : GrMat w r c a A) :
    GrMat w (r ∘ f) (c ∘ g) a (A.submatrix f g) :=
  fun i j => hA (f i) (g j)

/-- If the entry `(i, j)` of a square matrix `A` is weighted homogeneous of weight `c j - r i`,
then `det A` is weighted homogeneous of weight `∑ j, c j - ∑ i, r i`. -/
theorem isWeightedHomogeneous_det [Fintype ι] [DecidableEq ι] {r c : ι → G}
    {A : Matrix ι ι (MvPolynomial σ ℂ)}
    (hA : ∀ i j, IsWeightedHomogeneous w (A i j) (c j - r i)) :
    IsWeightedHomogeneous w A.det (∑ j, c j - ∑ i, r i) := by
  rw [Matrix.det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun π _ => ?_
  have hprod : IsWeightedHomogeneous w (∏ i, A (π i) i) (∑ j, c j - ∑ i, r i) := by
    refine isWeightedHomogeneous_of_eq
      (IsWeightedHomogeneous.prod Finset.univ (fun i => A (π i) i) (fun i => c i - r (π i))
        fun i _ => hA (π i) i) ?_
    rw [Finset.sum_sub_distrib, Equiv.sum_comp π r]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · rw [h, one_smul]
    exact hprod
  · rw [h, Units.neg_smul, one_smul]
    exact isWeightedHomogeneous_neg hprod

/-- The determinant of a graded square matrix of degree `0` is weighted homogeneous of
weight `0`. -/
theorem GrMat.det [Fintype ι] [DecidableEq ι] {r : ι → G} {A : Matrix ι ι (MvPolynomial σ ℂ)}
    (hA : GrMat w r r 0 A) : IsWeightedHomogeneous w A.det 0 :=
  isWeightedHomogeneous_of_eq
    (isWeightedHomogeneous_det (r := r) (c := r)
      fun i j => isWeightedHomogeneous_of_eq (hA i j) (by abel))
    (by abel)

/-- The adjugate of a graded square matrix of degree `0` is graded of degree `0`. -/
theorem GrMat.adjugate [Fintype ι] [DecidableEq ι] {r : ι → G}
    {A : Matrix ι ι (MvPolynomial σ ℂ)} (hA : GrMat w r r 0 A) : GrMat w r r 0 A.adjugate := by
  intro i j
  rw [Matrix.adjugate_apply]
  have key : ∀ b c, IsWeightedHomogeneous w ((A.updateRow j (Pi.single i 1)) b c)
      (r c - Function.update r j (r i) b) := by
    intro b c
    by_cases hb : b = j
    · subst hb
      rw [Matrix.updateRow_self, Function.update_self]
      by_cases hc : c = i
      · subst hc
        rw [Pi.single_eq_same]
        exact isWeightedHomogeneous_of_eq (isWeightedHomogeneous_one ℂ w) (by abel)
      · rw [Pi.single_eq_of_ne hc]
        exact isWeightedHomogeneous_zero ℂ w _
    · rw [Matrix.updateRow_ne hb, Function.update_of_ne hb]
      exact isWeightedHomogeneous_of_eq (hA b c) (by abel)
  refine isWeightedHomogeneous_of_eq (isWeightedHomogeneous_det key) ?_
  rw [Finset.sum_update_of_mem (Finset.mem_univ j),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j) r]
  abel

end

end WGA

end UnionCorr
