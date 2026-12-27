import StanleyConj.HookRibbonShellingBasisIndex
import StanleyConj.HookRibbonShellingBasisForms
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coefficients through a fixed degree on the faces of a shelling

Each column is the product of a squarefree lower endpoint monomial
and a monomial in the linear parameters. The rows keep just the
exponents supported on faces. A vanishing coefficient vector through
the cutoff implies vanishing on each coordinate plane because every
column already satisfies the degree bound.
-/

noncomputable section

namespace SymFun.HookRibbon.Shelling

open Finset MvPolynomial Circular

variable {E : Type} [Fintype E] {K : Type*} [Field K] {m d n : ℕ}

/-- The polynomial `x^S L^α`, where `L` is the list of linear forms
given by the rows of `A` and the factor of support `S` is squarefree. -/
def parameterMonomial (A : Matrix (Fin d) E K) (S : Finset E) (α : Fin d →₀ ℕ) :
    MvPolynomial E K :=
  monomial (squarefreeExponent S) 1 * substitution A (monomial α 1)

/-- In product notation the column polynomial has one factor per
required site and the indicated power of each linear form. -/
theorem parameterMonomial_eq_prod (A : Matrix (Fin d) E K) (S : Finset E) (α : Fin d →₀ ℕ) :
    parameterMonomial A S α = (∏ x ∈ S, X x) * ∏ j, linearForm A j ^ α j := by
  have sq : monomial (squarefreeExponent S) (1 : K) = ∏ x ∈ S, X x := by
    simpa only [squarefreeExponent,pow_one] using (prod_X_pow (R := K) (fun _ => 1) S).symm
  rw [parameterMonomial,sq,substitution,aeval_monomial,map_one,one_mul,
    α.prod_fintype _ (fun _ => pow_zero _)]

/-- The cutoff includes the full degree of the squarefree factor. -/
theorem parameterMonomial_degree (A : Matrix (Fin d) E K) (S : Finset E)
    (α : Fin d →₀ ℕ) :
    (parameterMonomial A S α).totalDegree ≤ α.degree + S.card := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_monomial _ one_ne_zero,add_comm α.degree,← degree_squarefreeExponent S]
  exact Nat.add_le_add_left (totalDegree_substitution_monomial A α) _

/-- A linear combination of columns before retaining only face coefficients. -/
def parameterSum (D : Fin m → Finset E) (A : Matrix (Fin d) E K)
    (c : ParameterColumn D d n → K) : MvPolynomial E K :=
  ∑ u, c u • parameterMonomial A (D u.1) u.2.val

/-- Every term of a linear combination of the indexed columns has
ordinary degree at most the cutoff. -/
theorem parameterSum_degree (D : Fin m → Finset E) (A : Matrix (Fin d) E K)
    (c : ParameterColumn D d n → K) : (parameterSum D A c).totalDegree ≤ n := by
  apply totalDegree_finsetSum_le
  intro u _
  exact (totalDegree_smul_le _ _).trans ((parameterMonomial_degree _ _ _).trans
    (mem_parameterBall.mp u.2.property))

variable [DecidableEq E] {F D : Fin m → Finset E} {A : Matrix (Fin d) E K}

/-- Coefficient matrix for a list of lower endpoints `D` and facets
`F`. The row monomials run over faces through degree `n`, and column
`(i, α)` is the polynomial `x^(D i) L^α` in these rows. -/
def parameterMatrix (F D : Fin m → Finset E) (A : Matrix (Fin d) E K) (n : ℕ) :
    Matrix ↥(faceBall (faces F) n) (ParameterColumn D d n) K :=
  Matrix.of fun u j => coeff u.val (parameterMonomial A (D j.1) j.2.val)

/-- Multiplication by the parameter matrix returns the face coefficients
of the ordinary polynomial sum. -/
theorem parameterMatrix_mulVec (c : ParameterColumn D d n → K) (u : faceBall (faces F) n) :
    (parameterMatrix F D A n).mulVec c u = coeff u.val (parameterSum D A c) := by
  simp only [parameterSum,coeff_sum,coeff_smul,smul_eq_mul,Matrix.mulVec,dotProduct,
    parameterMatrix,Matrix.of_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- A vector in the kernel of the coefficient matrix gives a polynomial
vanishing on each facet. Coefficients above the cutoff vanish by degree,
and the remaining ones appear among the face rows. -/
theorem parameterSum_on_facet {c : ParameterColumn D d n → K}
    (h : (parameterMatrix F D A n).mulVec c = 0) (i : Fin m) (e : Fin d ≃ ↥(F i)) :
    killCompl (facetEmbedding e).injective (parameterSum D A c) = 0 := by
  apply MvPolynomial.ext
  intro α
  rw [coeff_killCompl,coeff_zero]
  let u := α.mapDomain (facetEmbedding e)
  by_cases hu : u.degree ≤ n
  · have mem : u ∈ faceBall (faces F) n :=
      mem_filter.mpr ⟨mem_degreeBall.mpr hu,mem_faces.mpr ⟨i,facet_support e α⟩⟩
    exact (parameterMatrix_mulVec (A := A) c (⟨u,mem⟩ : faceBall (faces F) n)).symm.trans
      (congrFun h _)
  exact coeff_eq_zero_of_totalDegree_lt ((parameterSum_degree D A c).trans_lt (lt_of_not_ge hu))

end SymFun.HookRibbon.Shelling
