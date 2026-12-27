import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Finsupp.Weight

/-!
# Linear parameters on a coordinate plane

For the parameter basis calculation, a row of a matrix specifies
a linear form. Restriction to the variables of a facet keeps precisely
the columns of the coefficient matrix indexed by that facet. If the
resulting square matrix is invertible, substitution of the restricted
forms is injective on polynomials of all degrees.
-/

noncomputable section

namespace SymFun.HookRibbon.Shelling

open MvPolynomial Finset

variable {E I J K : Type*} [Field K]

/-- The linear form with coefficients in row `i` of `A`. -/
def linearForm [Fintype E] (A : Matrix I E K) (i : I) : MvPolynomial E K :=
  ∑ x, C (A i x) * X x

/-- Substitute the rows of a coefficient matrix for the variables. -/
def substitution [Fintype E] (A : Matrix I E K) :
    MvPolynomial I K →ₐ[K] MvPolynomial E K :=
  aeval (linearForm A)

/-- Linear substitutions compose by multiplying their coefficient
matrices in the order in which the substitutions are applied. -/
theorem substitution_mul [Fintype J] [Fintype E] (A : Matrix I J K) (B : Matrix J E K) :
    (substitution B).comp (substitution A) = substitution (A * B) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [substitution,AlgHom.comp_apply,aeval_X,linearForm,map_sum,map_mul,
    aeval_C,algebraMap_eq,Matrix.mul_apply,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

/-- Substituting the rows of the identity matrix fixes every polynomial. -/
theorem substitution_one [Fintype I] [DecidableEq I] :
    substitution (1 : Matrix I I K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [substitution,linearForm,Matrix.one_apply,ite_mul]

/-- An invertible matrix gives an injective change of polynomial
variables, also in dimension zero. -/
theorem substitution_injective [Fintype I] [DecidableEq I] {A : Matrix I I K}
    (h : IsUnit A) : Function.Injective (substitution A) := by
  have e : (substitution A⁻¹).comp (substitution A) = AlgHom.id K _ := by
    rw [substitution_mul,Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp h),
      substitution_one]
  exact Function.LeftInverse.injective (g := substitution A⁻¹) fun p =>
    DFunLike.congr_fun e p

/-- Restricting the substituted polynomial to coordinates in the range
of `e` amounts to keeping just the corresponding columns of `A`. -/
theorem killCompl_substitution [Fintype E] [Fintype J] (A : Matrix I E K)
    {e : J → E} (he : Function.Injective e) :
    (killCompl he).comp (substitution A) = substitution (A.submatrix id e) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [substitution,AlgHom.comp_apply,aeval_X,linearForm,map_sum,map_mul,
    killCompl_C,Matrix.submatrix_apply,id_eq]
  symm
  apply Fintype.sum_of_injective e he
  · intro x hx
    simp [killCompl,hx]
  · intro j
    have h : killCompl (R := K) he (X (e j)) = X j := by
      rw [← rename_X e j,killCompl_rename_app]
    rw [h]

/-- A monomial of parameter degree `r` becomes a polynomial of total
degree at most `r`, even for a singular coefficient matrix. -/
theorem totalDegree_substitution_monomial [Fintype E] (A : Matrix I E K) (α : I →₀ ℕ) :
    (substitution A (monomial α 1)).totalDegree ≤ α.degree := by
  rw [substitution,aeval_monomial,map_one,one_mul,Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  change _ ≤ ∑ i ∈ α.support, α i
  refine sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
  have h : (linearForm A i).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro x _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X])
  simpa using Nat.mul_le_mul_left (α i) h

end SymFun.HookRibbon.Shelling
