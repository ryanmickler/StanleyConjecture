import StanleyConj.HookRibbonNodal
import StanleyConj.HookRibbonNodalCharpoly

/-!
# The two characteristic polynomials of the nodal chart

We prove (7) and its exchange of axes in Codex, `bdd_hook_germ.md` at
`52e4bc7`, §2. Over a commutative ring, lift the data to a polynomial
ring in one variable by adding that variable to each pivot. Both lifted
pivots are monic and hence regular. Taking the constant coefficient in
the new variable gives the formula for all pivots on the original base.
-/

noncomputable section

namespace SymFun.HookRibbon.Nodal.Data

open UnionCorr Polynomial
open scoped Matrix

variable {R : Type*} [CommRing R] {a b : ℕ} (D : Data R a b)

/-- Reading from the leg to the arm gives the iterates of multiplication by `X`. -/
def axisX : Axis D.matX D.P D.Q D.U (D.U * D.V) where
  x := ex
  y := ey
  corner := rfl
  next _ h := D.matX_ex h
  prev _ h := D.matX_ey h
  last := D.matX_last
  label c := b + c.val.2 - c.val.1
  x_label i _ c h := by
    have he : c.val = (0,i) := by by_contra hn; exact h (ite_eq_right hn)
    simp [he]
  y_label j _ c h := by
    have he : c.val = (j,0) := by by_contra hn; exact h (ite_eq_right hn)
    simp [he]
  x_one i hi := ⟨cx b hi, ite_eq_left rfl⟩
  y_one j hj := ⟨cy a hj, ite_eq_left rfl⟩

/-- Reading from the arm to the leg gives the iterates of multiplication by `Y`. -/
def axisY : Axis D.matY D.Q D.P D.V (D.U * D.V) where
  x := ey
  y := ex
  corner := rfl
  next _ h := D.matY_ey h
  prev _ h := D.matY_ex h
  last := D.matY_last
  label c := a + c.val.1 - c.val.2
  x_label i _ c h := by
    have he : c.val = (i,0) := by by_contra hn; exact h (ite_eq_right hn)
    simp [he]
  y_label j _ c h := by
    have he : c.val = (0,j) := by by_contra hn; exact h (ite_eq_right hn)
    simp [he]
  x_one i hi := ⟨cy a hi, ite_eq_left rfl⟩
  y_one j hj := ⟨cx b hj, ite_eq_left rfl⟩

/-- Simultaneous lift of the two pivots to regular elements of a polynomial ring. -/
def lift : Data (Polynomial R) a b where
  P i := C (D.P i)
  Q j := C (D.Q j)
  U := X + C D.U
  V := X + C D.V

/-- The product of the lifted pivots is regular even over a base with zero divisors. -/
theorem lift_regular : IsRegular (D.lift.U * D.lift.V) :=
  (monic_X_add_C D.U).isRegular.mul (monic_X_add_C D.V).isRegular

/-- The border coordinates specialize to the original chart. -/
theorem chart_lift : constantCoeff ∘ D.lift.chart = D.chart := by
  have hi (p : Prop) [Decidable p] (f : Polynomial R) :
      (if p then f else 0).coeff 0 = if p then f.coeff 0 else 0 := by split <;> simp
  funext v
  change constantCoeff (D.lift.chart v) = D.chart v
  rcases v with ⟨⟨d,c,k⟩,h⟩
  cases d <;> simp only [chart] <;> split <;>
    simp [endX, endY, vecQ, vecP, Finset.sum_apply, Pi.smul_apply, ex, ey, lift,
      apply_ite constantCoeff, hi]

/-- Taking constant coefficients in the lift commutes with the chart matrices. -/
theorem mulMat_lift (d : Dir) :
    (mulMat _ D.lift.chart d).map constantCoeff = mulMat _ D.chart d := by
  have h := map_mulMat constantCoeff D.lift.chart d
  rw [D.chart_lift] at h
  exact h

/-- The hook cell index has the size of the proposed free basis. -/
theorem card_cells (a b : ℕ) : Fintype.card (Cell (hookShape a b)) = a+b+1 := by
  exact (Fintype.card_coe (hookShape a b).cells).trans (size_hookShape a b)

/-- Formula (7) for the horizontal multiplication matrix over any base
ring, including points where the two pivots have zero product. -/
theorem charpoly_matX : D.matX.charpoly = chi D.P D.Q D.U (D.U * D.V) := by
  nontriviality R
  have h := congrArg (Polynomial.map constantCoeff)
    (D.lift.axisX.charpoly_eq (card_cells a b) D.lift_regular)
  rw [← Matrix.charpoly_map, show D.lift.matX.map constantCoeff = D.matX from D.mulMat_lift .x]
    at h
  simpa [chi, ← C_mul', lift, Polynomial.map_sum] using h

/-- Formula (7) with the axes exchanged, in the same cell ordering as
the horizontal multiplication matrix. -/
theorem charpoly_matY : D.matY.charpoly = chi D.Q D.P D.V (D.U * D.V) := by
  nontriviality R
  have h := congrArg (Polynomial.map constantCoeff)
    (D.lift.axisY.charpoly_eq ((card_cells a b).trans (by omega)) D.lift_regular)
  rw [← Matrix.charpoly_map, show D.lift.matY.map constantCoeff = D.matY from D.mulMat_lift .y]
    at h
  simpa [chi, ← C_mul', lift, Polynomial.map_sum] using h

/-- The constant coefficient of (7) is `U z^b`; the reversed lower terms
all have positive exponents. -/
theorem chi_coeff_zero {r l : ℕ} (P : Fin r → R) (Q : Fin l → R) (U z : R) :
    (chi P Q U z).coeff 0 = U * z^l := by
  have h (j : Fin l) : 0 ≠ l - j.val := by omega
  simp [chi, finsetSum_coeff, coeff_X_pow, h]

/-- The determinant of multiplication by `X` has the sign and the two
pivot powers of (1), including when their product vanishes. -/
theorem det_matX :
    D.matX.det = (-1)^(a+b+1) * D.U * (D.U * D.V)^b := by
  rw [Matrix.det_eq_sign_charpoly_coeff, card_cells, charpoly_matX, chi_coeff_zero, mul_assoc]

/-- The other determinant exchanges the two pivots and the two ranks. -/
theorem det_matY :
    D.matY.det = (-1)^(a+b+1) * D.V * (D.U * D.V)^a := by
  rw [Matrix.det_eq_sign_charpoly_coeff, card_cells, charpoly_matY, chi_coeff_zero, mul_assoc]

/-- The two multiplication matrices with their pivots in an arbitrary
ordering of the hook cells. -/
def matrixPoint (D : Data ℂ a b) (e : Cell (hookShape a b) ≃ Fin (a+b+1)) :
    YCoord (a+b+1) → ℂ
  | .A i j => D.matX (e.symm i) (e.symm j)
  | .B i j => D.matY (e.symm i) (e.symm j)
  | .U => D.U
  | .V => D.V

/-- With nonzero pivot product the multiplication matrices themselves
give a point of the defining open set of the unreduced matrix germ. -/
theorem matrixPoint_mem_Yopen (D : Data ℂ a b) (e : Cell (hookShape a b) ≃ Fin (a+b+1))
    (h : D.U * D.V ≠ 0) : D.matrixPoint e ∈ Yopen a b := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ e
  have hx : ymatA (D.matrixPoint e) = E D.matX := rfl
  have hy : ymatB (D.matrixPoint e) = E D.matY := rfl
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [hx, hy, ← map_mul, matX_mul_matY, map_smul, map_one]
    rfl
  · rw [hy, hx, ← map_mul, matY_mul_matX, map_smul, map_one]
    rfl
  · change (Matrix.reindex e e D.matX).det = _
    rw [Matrix.det_reindex_self]
    exact D.det_matX

/-- The parameter origin has zero pivots and no lower coefficients in
either monic polynomial. -/
def origin (R : Type*) (a b : ℕ) [CommRing R] : Data R a b := ⟨0, 0, 0, 0⟩

/-- At the parameter origin all the border coordinates vanish. -/
theorem chart_origin (R : Type*) (a b : ℕ) [CommRing R] :
    (origin R a b).chart = 0 := by
  funext v
  change (origin R a b).chart v = (0 : R)
  rcases v with ⟨⟨d,c,k⟩,h⟩
  cases d <;> simp [chart, endX, endY, origin]

/-- The hook point at zero has precisely the monomial ideal generated by
`XY, X^(a+1), Y^(b+1)`, even if one of the generators is redundant. -/
theorem pointIdeal_origin (R : Type*) (a b : ℕ) [CommRing R] :
    pointIdeal (hookShape a b) (0 : ChartVar (hookShape a b) → R) =
      Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0 ^ (a+1),
        MvPolynomial.X 1 ^ (b+1)} := by
  rw [← chart_origin R a b, pointIdeal_eq]
  simp [ideal, origin, polyP, polyQ, pow_succ']

end SymFun.HookRibbon.Nodal.Data
