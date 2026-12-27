import StanleyConj.HookRibbonInitialDetOrder

/-!
# The Schur complement with denominator cleared

Codex, `bdd_circular_facets.md` §2, proof of Lemma 3 at 52e4bc7
(unpublished). These identities hold over a commutative ring. The order
estimate permits a pivot outside the subminor.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset Matrix

variable {R : Type} [CommRing R] {p r n k : ℕ}
  (A : Matrix (Fin p) (Fin p) R) (P Q : Fin r → Fin p)

/-- The pivot determinant times the matrix minus the rank r part
given by its pivot columns and rows. -/
def schurError : Matrix (Fin p) (Fin p) R :=
  (A.submatrix P Q).det • A -
    A.submatrix id Q * (A.submatrix P Q).adjugate * A.submatrix P id

/-- There is no error on a pivot row. -/
theorem schurError_row (i : Fin r) (j : Fin p) : schurError A P Q (P i) j = 0 := by
  let B := A.submatrix P Q
  have he : (A.submatrix id Q * B.adjugate * A.submatrix P id).submatrix P id =
      B.det • A.submatrix P id := by
    rw [submatrix_mul _ _ P id id Function.bijective_id,
      submatrix_mul _ _ P id id Function.bijective_id]
    change B * B.adjugate * A.submatrix P id = _
    rw [mul_adjugate,Matrix.smul_mul,Matrix.one_mul]
  exact sub_eq_zero.mpr (congrArg (fun M => M i j) he.symm)

/-- There is no error on a pivot column. -/
theorem schurError_col (i : Fin p) (j : Fin r) : schurError A P Q i (Q j) = 0 := by
  let B := A.submatrix P Q
  have he : (A.submatrix id Q * B.adjugate * A.submatrix P id).submatrix id Q =
      B.det • A.submatrix id Q := by
    rw [submatrix_mul _ _ id id Q Function.bijective_id]
    change A.submatrix id Q * B.adjugate * B = _
    rw [Matrix.mul_assoc,adjugate_mul,Matrix.mul_smul,Matrix.mul_one]
  exact sub_eq_zero.mpr (congrArg (fun M => M i j) he.symm)

/-- In any rectangle factoring through r indices and containing
the pivot, the error vanishes identically, even at a singular pivot. -/
theorem schurError_factor (U : Matrix (Fin p) (Fin r) R) (V : Matrix (Fin r) (Fin p) R)
    (i j : Fin p) (h : A i j = (U*V) i j)
    (hi : ∀ t, A i (Q t) = (U*V) i (Q t))
    (hj : ∀ t, A (P t) j = (U*V) (P t) j)
    (hp : ∀ s t, A (P s) (Q t) = (U*V) (P s) (Q t)) : schurError A P Q i j = 0 := by
  let X := U.submatrix P id
  let Y := V.submatrix id Q
  have he : A.submatrix P Q = X * Y := by
    ext s t
    exact hp s t
  have hm : (U*Y) * (X*Y).adjugate * (X*V) = (X*Y).det • (U*V) := by
    have hh : Y * (X*Y).adjugate * X = (X*Y).det • (1 : Matrix (Fin r) (Fin r) R) := by
      rw [adjugate_mul_distrib,← Matrix.mul_assoc Y,mul_adjugate,Matrix.smul_mul,
        Matrix.one_mul,Matrix.smul_mul,adjugate_mul,smul_smul,det_mul,mul_comm Y.det]
    rw [Matrix.mul_assoc U Y,Matrix.mul_assoc U,← Matrix.mul_assoc _ X V,
      hh,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]
  rw [schurError,Matrix.sub_apply,he,Matrix.smul_apply,h,sub_eq_zero]
  refine Eq.trans (congrArg (fun M => M i j) hm.symm) ?_
  simp only [Matrix.mul_apply,Matrix.submatrix_apply,id_eq,hi,hj]
  rfl

/-- If the errors in a rectangle are in I, then the selected minor
vanishes to order k after clearing its pivot denominators. -/
theorem schurError_order (I : Ideal R) (rows cols : Fin n → Fin p)
    (L D : Finset (Fin n)) (h : ∀ j ∈ D, ∀ i ∈ L, schurError A P Q (rows i) (cols j) ∈ I)
    (hc : k+n+r ≤ L.card + D.card) :
    (A.submatrix P Q).det^n * (A.submatrix rows cols).det ∈ I^k := by
  rw [← show ((A.submatrix P Q).det • (A.submatrix rows cols)).det =
      (A.submatrix P Q).det^n * (A.submatrix rows cols).det by rw [det_smul,Fintype.card_fin]]
  refine det_order_span (L := L) (D := D)
    ((A.submatrix id Q * (A.submatrix P Q).adjugate).submatrix rows id)
    (A.submatrix P cols) ?_ hc
  exact h

end SymFun.HookRibbon.Circular
