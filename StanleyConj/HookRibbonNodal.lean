import StanleyConj.HookRibbonNodalMatrices

/-!
# The free hook basis of the nodal quotient

Codex, `bdd_hook_germ.md` at `52e4bc7`, §2, (6). We identify the ideal
of the commuting matrices with the three displayed relations using the
column presentation of `UnionChartFamily`. This gives the monomial basis
and its multiplication matrices over any commutative base, without
imposing invertibility on either pivot.
-/

noncomputable section

namespace SymFun.HookRibbon.Nodal

open UnionCorr UnionCorr.ChartBasis MvPolynomial
open scoped Matrix

variable {R : Type*} [CommRing R] {a b : ℕ}

/-- Replace a column of coefficients by the corresponding hook polynomial. -/
def expand : (Cell (hookShape a b) → R) →ₗ[R] MvPolynomial (Fin 2) R where
  toFun v := ∑ c, v c • cellMono c.val
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r v := by simp [Finset.smul_sum, smul_smul]

/-- The polynomial represented by a horizontal basis vector. -/
theorem expand_ex (b : ℕ) {i : ℕ} (hi : i ≤ a) :
    expand (a := a) (b := b) (ex i) = (X 0 : MvPolynomial (Fin 2) R)^i := by
  rw [ex_eq b hi]
  simp [expand, Pi.single_apply, ite_smul, cx, cellMono]

/-- The polynomial represented by a vertical basis vector. -/
theorem expand_ey (a : ℕ) {j : ℕ} (hj : j ≤ b) :
    expand (a := a) (b := b) (ey j) = (X 1 : MvPolynomial (Fin 2) R)^j := by
  rw [ey_eq a hj]
  simp [expand, Pi.single_apply, ite_smul, cy, cellMono]

namespace Data

variable (D : Data R a b)

/-- The monic polynomial in the horizontal plane coordinate. -/
def polyP : MvPolynomial (Fin 2) R := X 0 ^ a + ∑ i, D.P i • X 0 ^ i.val

/-- The monic polynomial in the vertical plane coordinate. -/
def polyQ : MvPolynomial (Fin 2) R := X 1 ^ b + ∑ j, D.Q j • X 1 ^ j.val

/-- The nodal ideal (6), in coordinates `X,Y` before applying the triangular changes. -/
def ideal : Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span {X 0 * X 1 - C (D.U * D.V), X 0 * D.polyP + D.U • D.polyQ,
    X 1 * D.polyQ + D.V • D.polyP}

/-- The column of `P` represents its defining polynomial. -/
theorem expand_vecP : expand D.vecP = D.polyP := by
  simp only [vecP, polyP, map_add, map_sum, map_smul, expand_ex b (le_refl a),
    expand_ex b (Fin.isLt _).le]

/-- The column of `Q` represents its defining polynomial. -/
theorem expand_vecQ : expand D.vecQ = D.polyQ := by
  simp only [vecQ, polyQ, map_add, map_sum, map_smul, expand_ey a (le_refl b),
    expand_ey a (Fin.isLt _).le]

/-- The chart column relation is the difference between the shifted
monomial and the polynomial represented by the corresponding column. -/
theorem column_eq (d : Dir) (c : Cell (hookShape a b)) :
    columnRelation D.chart d c = dirVar d * cellMono c.val -
      expand (mulMat _ D.chart d *ᵥ Pi.single c 1) := by
  simp [columnRelation, expand, C_mul']

/-- The horizontal end column gives exactly the relation `XP+UQ`. -/
theorem column_lastX :
    columnRelation D.chart .x (cx b (le_refl a)) = X 0 * D.polyP + D.U • D.polyQ := by
  rw [column_eq, ← ex_eq]
  change X 0 * (X 0 ^ a * X 1 ^ 0) - expand (D.matX *ᵥ ex a) = _
  rw [matX_last, endX, map_sub, map_neg, map_sum, map_smul, expand_vecQ, polyP,
    mul_add, Finset.mul_sum]
  simp only [map_smul, expand_ex b (Fin.isLt _), mul_smul_comm, pow_succ', pow_zero, mul_one]
  abel

/-- The vertical end column gives exactly the relation `YQ+VP`. -/
theorem column_lastY :
    columnRelation D.chart .y (cy a (le_refl b)) = X 1 * D.polyQ + D.V • D.polyP := by
  rw [column_eq, ← ey_eq]
  change X 1 * (X 0 ^ 0 * X 1 ^ b) - expand (D.matY *ᵥ ey b) = _
  rw [matY_last, endY, map_sub, map_neg, map_sum, map_smul, expand_vecP, polyQ,
    mul_add, Finset.mul_sum]
  simp only [map_smul, expand_ey a (Fin.isLt _), mul_smul_comm, pow_succ', pow_zero, one_mul]
  abel

/-- Each of the three nodal generators vanishes in the chart. -/
theorem ideal_le_pointIdeal : D.ideal ≤ pointIdeal (hookShape a b) D.chart := by
  rw [ideal, Ideal.span_le]
  intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl
  · rw [pointIdeal_eq_ker D.isChartPoint]
    change ev D.isChartPoint (X 0 * X 1 - C (D.U * D.V)) = 0
    have hx : ev D.isChartPoint (X 0) = D.matX := ev_dirVar _ .x
    have hy : ev D.isChartPoint (X 1) = D.matY := ev_dirVar _ .y
    rw [map_sub, _root_.map_mul, hx, hy, C_eq_algebraMap, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one]
    exact sub_eq_zero.mpr D.matX_mul_matY
  · rw [← D.column_lastX]
    exact dirVar_mul_mem D.isChartPoint _ _
  · rw [← D.column_lastY]
    exact dirVar_mul_mem D.isChartPoint _ _

/-- All horizontal multiplication relations follow from (6), including
the mixed columns `XY^j`. -/
theorem columnX_mem (c : Cell (hookShape a b)) : columnRelation D.chart .x c ∈ D.ideal := by
  have hx {i : ℕ} (hi : i ≤ a) : columnRelation D.chart .x (cx b hi) ∈ D.ideal := by
    rcases hi.eq_or_lt with rfl | h
    · rw [column_lastX]
      exact Ideal.subset_span (by simp)
    rw [column_eq, ← ex_eq]
    change X 0 * (X 0 ^ i * X 1 ^ 0) - expand (D.matX *ᵥ ex i) ∈ _
    rw [D.matX_ex h, expand_ex b h, pow_zero, mul_one, pow_succ', sub_self]
    exact D.ideal.zero_mem
  rcases cell_cases c with ⟨i,hi,rfl⟩ | ⟨j,hj,rfl⟩
  · exact hx hi
  cases j with
  | zero => exact hx (Nat.zero_le a)
  | succ j =>
    rw [column_eq, ← ey_eq]
    change X 0 * (X 0 ^ 0 * X 1 ^ (j+1)) - expand (D.matX *ᵥ ey (j+1)) ∈ _
    rw [D.matX_ey hj, map_smul, expand_ey a (Nat.le_of_succ_le hj), pow_zero, one_mul,
      ← C_mul', pow_succ', ← mul_assoc, ← sub_mul]
    exact D.ideal.mul_mem_right _ (Ideal.subset_span (by simp))

/-- All vertical multiplication relations follow from (6). -/
theorem columnY_mem (c : Cell (hookShape a b)) : columnRelation D.chart .y c ∈ D.ideal := by
  have hy {j : ℕ} (hj : j ≤ b) : columnRelation D.chart .y (cy a hj) ∈ D.ideal := by
    rcases hj.eq_or_lt with rfl | h
    · rw [column_lastY]
      exact Ideal.subset_span (by simp)
    rw [column_eq, ← ey_eq]
    change X 1 * (X 0 ^ 0 * X 1 ^ j) - expand (D.matY *ᵥ ey j) ∈ _
    rw [D.matY_ey h, expand_ey a h, pow_zero, one_mul, pow_succ', sub_self]
    exact D.ideal.zero_mem
  rcases cell_cases c with ⟨i,hi,rfl⟩ | ⟨j,hj,rfl⟩
  · cases i with
    | zero => exact hy (Nat.zero_le b)
    | succ i =>
      rw [column_eq, ← ex_eq]
      change X 1 * (X 0 ^ (i+1) * X 1 ^ 0) - expand (D.matY *ᵥ ex (i+1)) ∈ _
      rw [D.matY_ex hi, map_smul, expand_ex b (Nat.le_of_succ_le hi), pow_zero, mul_one,
        ← C_mul', pow_succ', ← mul_assoc, mul_comm (X 1) (X 0), ← sub_mul]
      exact D.ideal.mul_mem_right _ (Ideal.subset_span (by simp))
  · exact hy hj

/-- The three relations of (6) generate the ideal of the explicit hook
chart point over an arbitrary commutative ring. -/
theorem pointIdeal_eq : pointIdeal (hookShape a b) D.chart = D.ideal := by
  refine le_antisymm ?_ D.ideal_le_pointIdeal
  rw [pointIdeal_eq_columnIdeal D.isChartPoint (cx b (Nat.zero_le a)).property,
    columnIdeal, Ideal.span_le]
  rintro _ ⟨⟨d,c⟩,rfl⟩
  cases d
  · exact D.columnX_mem c
  · exact D.columnY_mem c

/-- The quotient is free on `1,X,…,X^a,Y,…,Y^b` for arbitrary coefficients
and pivots, including `a=0` or `b=0`. -/
theorem monomialBasis : MonomialBasisOf (hookShape a b) D.ideal := by
  rw [← D.pointIdeal_eq]
  exact (chart_monomialBasis _ _ D.isChartPoint).1

/-- The basis of the nodal quotient indexed by the actual hook cells. -/
def basis : Module.Basis (Cell (hookShape a b)) R (MvPolynomial (Fin 2) R ⧸ D.ideal) :=
  Module.Basis.mk D.monomialBasis.1 D.monomialBasis.2.ge

/-- The basis element at row `i` and column `j` represents `X^j Y^i`. -/
theorem basis_apply (c : Cell (hookShape a b)) :
    D.basis c = Ideal.Quotient.mk D.ideal (cellMono c.val) :=
  Module.Basis.mk_apply _ _ _

/-- In the free basis, the two matrices above are multiplication by the
two plane variables, with the ordering used in the union chart. -/
theorem multMat_eq (d : Dir) : multMat D.basis d = mulMat (hookShape a b) D.chart d :=
  (mulMat_eq_multMat D.basis D.basis_apply D.isChartPoint D.pointIdeal_eq d).symm

end Data
end SymFun.HookRibbon.Nodal
