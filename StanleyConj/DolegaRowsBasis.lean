import StanleyConj.DolegaRows
import Mathlib.RingTheory.Flat.Basic

/-!
# The monomial basis of the moving family

The quotient of the plane polynomial ring by the ideal (2) of
`notes/macdonald_cumulants/schur_positivity.md` is the direct sum of its rows, and row k is the
quotient of the polynomials in x by the monic polynomial of that row. It follows that the monomials
in the cells of the rowwise sum are a basis over every base ring, for arbitrary shifts. The family
therefore lies in the chart of the Hilbert scheme for that diagram. This file computes its chart
coordinates and defines the classifying map. The decomposition into rows is one of modules, since
multiplication by y changes the row.
-/

noncomputable section

namespace Dolega.Rows

open YoungDiagram UnionCorr Polynomial Polynomial.Bivariate

variable {ι : Type*} (lam : ι → YoungDiagram) (B : Finset ι)
variable {R S : Type*} [CommRing R] [CommRing S] (u : ι → R)

/-- The algebra of the moving plane scheme, the quotient of the plane polynomials by the ideal (2).
-/
abbrev PlaneQuotient := MvPolynomial (Fin 2) R ⧸ movingIdeal lam B u

/-- The product, over the nonempty rows, of the quotients of R[x] by the row polynomials. -/
abbrev RowQuotients :=
  (k : Fin (rowSum lam B).length) → AdjoinRoot (rowPoly lam B u k)

/-- Send a plane polynomial to its coefficients of the powers of y, each reduced modulo the
polynomial of its row. -/
def toRows : MvPolynomial (Fin 2) R →ₗ[R] RowQuotients lam B u :=
  LinearMap.pi fun k =>
    (AdjoinRoot.mkₐ (rowPoly lam B u k)).toLinearMap.comp
      (((lcoeff R[X] k).restrictScalars R).comp (equivMvPolynomial R).symm.toLinearMap)

/-- The map to the row quotients is zero exactly on the ideal (2). Rows above the diagram give no
condition, since their polynomial is 1. -/
theorem toRows_eq_zero_iff (p : MvPolynomial (Fin 2) R) :
    toRows lam B u p = 0 ↔ p ∈ movingIdeal lam B u := by
  rw [mem_movingIdeal_iff]
  constructor
  · intro h k
    by_cases hk : k < (rowSum lam B).length
    · exact AdjoinRoot.mk_eq_zero.mp (congrFun h ⟨k, hk⟩)
    · rw [rowPoly_eq_one lam B u (rowLen_eq_zero_of_length_le (le_of_not_gt hk))]
      exact one_dvd _
  · intro h
    funext k
    exact AdjoinRoot.mk_eq_zero.mpr (h k)

/-- The map to the row quotients is surjective. -/
theorem toRows_surjective : Function.Surjective (toRows lam B u) := by
  intro v
  choose p hp using fun k => AdjoinRoot.mk_surjective (v k)
  refine ⟨equivMvPolynomial R (∑ k, C (p k) * Y ^ (k : ℕ)), ?_⟩
  funext k
  change AdjoinRoot.mk (rowPoly lam B u k)
    (((equivMvPolynomial R).symm (equivMvPolynomial R _)).coeff k) = v k
  rw [AlgEquiv.symm_apply_apply, finsetSum_coeff, Finset.sum_eq_single k]
  · simp [hp]
  · intro j _ hj
    simp [show (k : ℕ) ≠ j from fun h => hj (Fin.ext h.symm)]
  · simp

/-- The plane quotient is isomorphic, as an R-module, to the product of its row quotients, for
arbitrary shifts. -/
def rowEquiv : PlaneQuotient lam B u ≃ₗ[R] RowQuotients lam B u :=
  (Submodule.Quotient.restrictScalarsEquiv R (movingIdeal lam B u)).symm.trans <|
    (Submodule.quotEquivOfEq _ _ (Submodule.ext fun p => (toRows_eq_zero_iff lam B u p).symm)).trans
      ((toRows lam B u).quotKerEquivOfSurjective (toRows_surjective lam B u))

/-- The component in row k is the coefficient of y^k modulo its relation. -/
theorem rowEquiv_mk (p : MvPolynomial (Fin 2) R) (k : Fin (rowSum lam B).length) :
    rowEquiv lam B u (Ideal.Quotient.mk _ p) k =
      AdjoinRoot.mk (rowPoly lam B u k) (((equivMvPolynomial R).symm p).coeff k) := rfl

/-- Choose the power basis of a row indexed by the width of the diagram.
Over the zero ring every coefficient and every module element is zero. -/
def rowBasis (k : ℕ) :
    Module.Basis (Fin ((rowSum lam B).rowLen k)) R (AdjoinRoot (rowPoly lam B u k)) := by
  classical
  exact if h : Nontrivial R then
    (AdjoinRoot.powerBasis' (monic_rowPoly lam B u k)).basis.reindex
      (finCongr (natDegree_rowPoly lam B u k))
  else
    haveI := not_nontrivial_iff_subsingleton.mp h
    .ofRepr (Module.subsingletonEquiv R _ _)

/-- Column j in a row represents the class of x^j. -/
theorem rowBasis_apply (k : ℕ) (j : Fin ((rowSum lam B).rowLen k)) :
    rowBasis lam B u k j = AdjoinRoot.mk (rowPoly lam B u k) (X ^ (j : ℕ)) := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    have := Module.subsingleton R (AdjoinRoot (rowPoly lam B u k))
    exact Subsingleton.elim _ _
  | inr h =>
    rw [rowBasis, dite_eq_left h, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, map_pow,
      AdjoinRoot.mk_X]
    rfl

/-- A cell is a nonempty row together with a column strictly below its width. -/
def cellIndex (ρ : YoungDiagram) : (Σ k : Fin ρ.length, Fin (ρ.rowLen k)) ≃ Cell ρ where
  toFun c := ⟨(c.1, c.2), mem_iff_lt_rowLen.mpr c.2.isLt⟩
  invFun c := ⟨⟨c.1.1, mem_iff_lt_colLen.mp (ρ.up_left_mem le_rfl (Nat.zero_le _) c.2)⟩,
    ⟨c.1.2, mem_iff_lt_rowLen.mp c.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Combine the power bases of all rows and index the result by the cells of the sum. -/
def basis : Module.Basis (Cell (rowSum lam B)) R (PlaneQuotient lam B u) :=
  ((Pi.basis fun k : Fin (rowSum lam B).length => rowBasis lam B u k).reindex
    (cellIndex (rowSum lam B))).map (rowEquiv lam B u).symm

/-- The basis vectors are the classes of the monomials x^j y^k in the project convention. -/
theorem basis_apply (c : Cell (rowSum lam B)) :
    basis lam B u c = Ideal.Quotient.mk _ (cellMono c.1) := by
  obtain ⟨⟨k, j⟩, rfl⟩ := (cellIndex (rowSum lam B)).surjective c
  apply (rowEquiv lam B u).injective
  rw [basis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Module.Basis.reindex_apply,
    Equiv.symm_apply_apply, Pi.basis_apply]
  change Pi.single k (rowBasis lam B u k j) =
    rowEquiv lam B u (Ideal.Quotient.mk _ (cellMono ((k : ℕ), (j : ℕ))))
  funext l
  rw [rowEquiv_mk, cellMono, map_mul, map_pow, map_pow, equivMvPolynomial_symm_X_0,
    equivMvPolynomial_symm_X_1, ← map_pow C, coeff_C_mul_X_pow]
  by_cases h : l = k
  · subst l
    simp [rowBasis_apply]
  · rw [Pi.single_eq_of_ne h]
    simp [show (l : ℕ) ≠ k from fun he => h (Fin.ext he)]

/-- The plane quotient is finite, free and flat over every base ring, also where shifts coincide. -/
theorem finite_free_flat :
    Module.Finite R (PlaneQuotient lam B u) ∧ Module.Free R (PlaneQuotient lam B u) ∧
      Module.Flat R (PlaneQuotient lam B u) := by
  have := Module.Free.of_basis (basis lam B u)
  exact ⟨Module.Finite.of_basis (basis lam B u), inferInstance, Module.Flat.of_free⟩

/-- Over a nonzero ring the rank of the plane quotient is the total number of cells of the inputs.
-/
theorem finrank_planeQuotient [Nontrivial R] :
    Module.finrank R (PlaneQuotient lam B u) = ∑ i ∈ B, (lam i).size := by
  rw [Module.finrank_eq_card_basis (basis lam B u), ← size_rowSum]
  exact Fintype.card_coe _

/-- The family lies in the project chart of the rowwise sum. -/
theorem monomialBasisOf : MonomialBasisOf (rowSum lam B) (movingIdeal lam B u) := by
  have h : ⇑(basis lam B u) = fun c => Ideal.Quotient.mk (movingIdeal lam B u) (cellMono c.1) :=
    funext (basis_apply lam B u)
  rw [MonomialBasisOf, ← h]
  exact ⟨(basis lam B u).linearIndependent, (basis lam B u).span_eq⟩

/-- The chart coordinates of the family (2), the matrix entries of multiplication by x and by y. -/
def coordinates : ChartVar (rowSum lam B) → R := ChartBasis.multZ (basis lam B u)

/-- The horizontal and vertical matrices of the moving family commute. -/
theorem isChartPoint : IsChartPoint (rowSum lam B) (coordinates lam B u) := by
  unfold IsChartPoint coordinates
  rw [ChartBasis.mulMat_multZ _ (basis_apply lam B u),
    ChartBasis.mulMat_multZ _ (basis_apply lam B u)]
  exact ChartBasis.multMat_commute _

/-- The ideal of the chart point with these coordinates is the ideal (2). -/
theorem pointIdeal_coordinates :
    pointIdeal (rowSum lam B) (coordinates lam B u) = movingIdeal lam B u :=
  ChartBasis.pointIdeal_of_eq_multMat _ (isChartPoint lam B u)
    (ChartBasis.mulMat_multZ _ (basis_apply lam B u))

/-- The chart coordinates commute with ring maps applied to the shifts. -/
theorem map_coordinates (φ : R →+* S) :
    φ ∘ coordinates lam B u = coordinates lam B (φ ∘ u) := by
  apply (chart_of_monomialBasis _ _ (monomialBasisOf lam B (φ ∘ u))).unique
  · refine ⟨(isChartPoint lam B u).map φ, ?_⟩
    rw [← map_pointIdeal φ (isChartPoint lam B u), pointIdeal_coordinates, map_movingIdeal]
  · exact ⟨isChartPoint _ _ _, pointIdeal_coordinates _ _ _⟩

/-- When all shifts are zero, every monomial outside the sum diagram lies in the ideal (2). -/
theorem cellMono_mem_zero {c : ℕ × ℕ} (hc : c ∉ (rowSum lam B).cells) :
    cellMono c ∈ movingIdeal lam B (0 : ι → R) := by
  rw [mem_movingIdeal_iff]
  intro k
  rw [rowPoly_zero, cellMono, map_mul, map_pow, map_pow, equivMvPolynomial_symm_X_0,
    equivMvPolynomial_symm_X_1, ← map_pow C, coeff_C_mul_X_pow]
  split
  · subst k
    exact pow_dvd_pow _ (le_of_not_gt fun h => hc (mem_iff_lt_rowLen.mpr h))
  · exact dvd_zero _

/-- When all shifts are zero, all chart coordinates are zero. -/
theorem coordinates_zero : coordinates lam B (0 : ι → R) = 0 := by
  funext ⟨⟨d, b, c⟩, h⟩
  change ChartBasis.multMat _ d b c = 0
  rw [ChartBasis.multMat_apply, basis_apply, ← map_mul, ← ChartBasis.cellMono_step,
    Ideal.Quotient.eq_zero_iff_mem.mpr (cellMono_mem_zero lam B h), map_zero]
  rfl

/-- When all shifts are zero, the ideal (2) is the monomial ideal of the rowwise sum, over any base
ring. -/
theorem movingIdeal_zero :
    movingIdeal lam B (0 : ι → R) = pointIdeal (rowSum lam B) 0 := by
  rw [← pointIdeal_coordinates, coordinates_zero]

/-- The classifying map of the family (2), from the ring of the chart of the sum diagram to R. -/
def chartMap [Algebra ℂ R] : ChartRing (rowSum lam B) →ₐ[ℂ] R :=
  (chartHomEquiv _).symm ⟨coordinates lam B u, isChartPoint lam B u⟩

/-- Pulling the universal family back by the classifying map gives (2). -/
theorem chartFamilyEquiv_chartMap [Algebra ℂ R] :
    (chartFamilyEquiv _ (chartMap lam B u)).1 = movingIdeal lam B u := by
  change pointIdeal _ ((chartHomEquiv _) (chartMap lam B u)).1 = _
  rw [chartMap, Equiv.apply_symm_apply]
  exact pointIdeal_coordinates lam B u

/-- The classifying map commutes with every map of base algebras. -/
theorem comp_chartMap [Algebra ℂ R] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) :
    φ.comp (chartMap lam B u) = chartMap lam B (φ ∘ u) := by
  apply (chartFamilyEquiv _).injective
  apply Subtype.ext
  rw [chartFamilyEquiv_comp, chartFamilyEquiv_chartMap, chartFamilyEquiv_chartMap, map_movingIdeal]
  rfl

/-- The classifying map sends each chart variable to the corresponding chart coordinate of the
family. -/
theorem chartMap_coordinate [Algebra ℂ R] (v : ChartVar (rowSum lam B)) :
    chartMap lam B u (Ideal.Quotient.mk _ (MvPolynomial.X v)) = coordinates lam B u v :=
  congrFun (congrArg Subtype.val ((chartHomEquiv _).apply_symm_apply
    ⟨coordinates lam B u, isChartPoint lam B u⟩)) v

/-- When all shifts are zero, the classifying map is the one of the origin of the chart. -/
theorem chartMap_zero [Algebra ℂ R]
    (hz : IsChartPoint (rowSum lam B) (0 : ChartVar (rowSum lam B) → R)) :
    chartMap lam B (0 : ι → R) = (chartHomEquiv (rowSum lam B)).symm ⟨0, hz⟩ := by
  unfold chartMap
  apply congrArg
  exact Subtype.ext (coordinates_zero lam B)

end Dolega.Rows
