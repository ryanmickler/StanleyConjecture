import StanleyConj.HookRibbonShellingBasisMatrix

/-!
# A parameter basis on a pure shelling

Let the row forms of a matrix restrict to independent parameters on
each numbered facet. Through any degree cutoff, the coefficient matrix
of the restriction monomials times parameter monomials is invertible
on the rows supported on faces.

Use the shelling order of *Integral mixed differences for every hook by
a shelling of the circular complex*, GPT Astra 6.3, §3 (unpublished,
`mixed_hook_tours.md` at `6a9e64d`). The linear algebra argument here
applies to arbitrary pure shellings over any field. Restricting a
dependence to the next facet kills all later blocks. The diagonal block
is injective after cancelling the restriction monomial and undoing the
linear change of variables.
-/

noncomputable section

namespace SymFun.HookRibbon.Shelling

open Finset MvPolynomial Circular

variable {E : Type} [Fintype E] {K : Type*} [Field K] {m d n : ℕ}
  {A : Matrix (Fin d) E K} {S T : Finset E}

/-- A restriction factor missing from the chosen plane annihilates
the entire block of parameter monomials on that plane. -/
theorem parameterMonomial_off_facet (e : Fin d ≃ ↥T) (h : ¬ S ⊆ T)
    (α : Fin d →₀ ℕ) :
    killCompl (facetEmbedding e).injective (parameterMonomial A S α) = 0 := by
  have miss : ¬ ↑(squarefreeExponent S).support ⊆ Set.range (facetEmbedding e) := by
    rw [support_squarefreeExponent,range_facetEmbedding]
    exact fun sub => h (coe_subset.mp sub)
  rw [parameterMonomial,map_mul,
    killCompl_monomial_eq_zero_of_not_subset (facetEmbedding e).injective _ miss,zero_mul]

/-- **Diagonal block.** On a facet containing the lower endpoint the
common squarefree factor is nonzero. After cancelling it, invertibility
of the restricted coefficient matrix gives independence of the columns
for any finite set of parameter exponents. -/
theorem parameter_diagonal (e : Fin d ≃ ↥T) (sub : S ⊆ T)
    (unit : IsUnit (A.submatrix id (facetEmbedding e)))
    {B : Finset (Fin d →₀ ℕ)} (c : B → K)
    (h : killCompl (facetEmbedding e).injective
      (∑ α : B, c α • parameterMonomial A S α.val) = 0) : c = 0 := by
  let P : MvPolynomial (Fin d) K := ∑ α : B, c α • monomial α.val 1
  have factor : (∑ α : B, c α • parameterMonomial A S α.val) =
      monomial (squarefreeExponent S) 1 * substitution A P := by
    unfold P
    rw [map_sum,mul_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [map_smul,mul_smul_comm,parameterMonomial]
  have keep : ↑(squarefreeExponent S).support ⊆ Set.range (facetEmbedding e) := by
    rw [support_squarefreeExponent,range_facetEmbedding]
    exact coe_subset.mpr sub
  rw [factor,map_mul,killCompl_monomial_eq_monomial_comapDomain_of_subset
    (facetEmbedding e).injective _ keep] at h
  have vanish := (mul_eq_zero.mp h).resolve_left (monomial_eq_zero.not.mpr one_ne_zero)
  change ((killCompl (facetEmbedding e).injective).comp (substitution A)) P = 0 at vanish
  rw [killCompl_substitution] at vanish
  have zero : P = 0 := substitution_injective unit (vanish.trans (map_zero _).symm)
  funext α
  have coeffZero := congrArg (coeff α.val) zero
  unfold P at coeffZero
  rw [coeff_sum,sum_eq_single α,coeff_smul,coeff_monomial,ite_eq_left rfl,
    smul_eq_mul,mul_one,coeff_zero] at coeffZero
  · exact coeffZero
  · intro β _ ne
    rw [coeff_smul,coeff_monomial,ite_eq_right (Subtype.val_injective.ne ne),smul_zero]
  · simp

variable [DecidableEq E] {F : Fin m → Finset E}

/-- **Triangular elimination in shelling order.** Once all earlier
coefficients vanish, restriction to the current plane leaves only the
current block. The shelling criterion makes each later restriction
monomial vanish there. -/
theorem parameterMatrix_ker (hs : IsShelling F) (e : ∀ i, Fin d ≃ ↥(F i))
    (unit : ∀ i, IsUnit (A.submatrix id (facetEmbedding (e i))))
    {c : ParameterColumn (restriction F) d n → K}
    (h : (parameterMatrix F (restriction F) A n).mulVec c = 0) : c = 0 := by
  suffices blocks : ∀ i : Fin m, ∀ α, c ⟨i,α⟩ = 0 from funext fun ⟨i,α⟩ => blocks i α
  intro i
  refine wellFounded_lt.induction (C := fun i : Fin m => ∀ α, c ⟨i,α⟩ = 0) i ?_
  intro i ih
  have vanish := parameterSum_on_facet h i (e i)
  rw [parameterSum,Fintype.sum_sigma,map_sum,sum_eq_single i] at vanish
  · exact fun α => congrFun (parameter_diagonal (e i) (restriction_subset F i)
      (unit i) (fun β => c ⟨i,β⟩) vanish) α
  · intro j _ ne
    rw [map_sum]
    refine sum_eq_zero fun α _ => ?_
    rcases lt_or_gt_of_ne ne with lt|gt
    · rw [ih j lt α,zero_smul,map_zero]
    · rw [map_smul,parameterMonomial_off_facet (e i) (hs j i gt),smul_zero]
  · simp

/-- **Parameter basis theorem.** Over any field, suppose `F` is a
shelling and `e` numbers every facet by `Fin d`, witnessing purity.
If the row forms of `A` restrict to an invertible matrix on every
facet, then each vector of face coefficients through degree `n` has
a unique expansion in the columns `x^(restriction F i) L^α` with
`α.degree + (restriction F i).card ≤ n`. -/
theorem parameterMatrix_bijective (hs : IsShelling F) (e : ∀ i, Fin d ≃ ↥(F i))
    (unit : ∀ i, IsUnit (A.submatrix id (facetEmbedding (e i)))) (n : ℕ) :
    Function.Bijective (parameterMatrix F (restriction F) A n).mulVec := by
  let M := parameterMatrix F (restriction F) A n
  have inj : Function.Injective M.mulVecLin :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun _ h => parameterMatrix_ker hs e unit h)
  have dim : Module.finrank K (ParameterColumn (restriction F) d n → K) =
      Module.finrank K (↥(faceBall (faces F) n) → K) := by
    rw [Module.finrank_pi,Module.finrank_pi]
    exact Fintype.card_congr (Equiv.ofBijective _ (columnRow_bijective hs e))
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩

/-- The coefficient map is bijective when each facet has size `d`
and every numbering of a facet gives a nonzero determinant. This
version takes the cardinality hypothesis directly. -/
theorem parameterMatrix_bijective_of_pure (hs : IsShelling F) (pure : ∀ i, (F i).card = d)
    (det : ∀ i (e : Fin d ≃ ↥(F i)), (A.submatrix id (fun j => (e j).val)).det ≠ 0)
    (n : ℕ) :
    Function.Bijective (parameterMatrix F (restriction F) A n).mulVec := by
  let e := fun i => (Finset.equivFinOfCardEq (pure i)).symm
  exact parameterMatrix_bijective hs e (fun i =>
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det i (e i)))) n

/-- Index the rows by the corresponding ordinary monomials in the
numbered facets. In these square coordinates the coefficient matrix
is a unit in the matrix ring. -/
theorem parameterMatrix_isUnit (hs : IsShelling F) (e : ∀ i, Fin d ≃ ↥(F i))
    (unit : ∀ i, IsUnit (A.submatrix id (facetEmbedding (e i)))) (n : ℕ) :
    IsUnit ((parameterMatrix F (restriction F) A n).submatrix (columnRow F e) id) := by
  classical
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  apply (parameterMatrix_bijective hs e unit n).injective
  funext u
  obtain ⟨c,rfl⟩ := (columnRow_bijective hs e).surjective u
  exact congrFun h c

/-- The basis of the space of face coefficient vectors obtained from
the parameter monomials through degree `n`. -/
def parameterBasis (hs : IsShelling F) (e : ∀ i, Fin d ≃ ↥(F i))
    (unit : ∀ i, IsUnit (A.submatrix id (facetEmbedding (e i)))) (n : ℕ) :
    Module.Basis (ParameterColumn (restriction F) d n) K (↥(faceBall (faces F) n) → K) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective
    (parameterMatrix F (restriction F) A n).mulVecLin
    (parameterMatrix_bijective hs e unit n)).symm

/-- Each basis vector is the face coefficient vector of the indicated
squarefree restriction monomial times the parameter monomial. -/
theorem parameterBasis_apply (hs : IsShelling F) (e : ∀ i, Fin d ≃ ↥(F i))
    (unit : ∀ i, IsUnit (A.submatrix id (facetEmbedding (e i)))) (n : ℕ)
    (j : ParameterColumn (restriction F) d n) (u : faceBall (faces F) n) :
    parameterBasis hs e unit n j u =
      coeff u.val (parameterMonomial A (restriction F j.1) j.2.val) := by
  classical
  rw [parameterBasis,Module.Basis.coe_ofEquivFun]
  exact congrFun (Matrix.mulVec_single_one (parameterMatrix F (restriction F) A n) j) u

end SymFun.HookRibbon.Shelling
