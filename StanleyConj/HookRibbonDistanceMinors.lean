import StanleyConj.HookRibbonMatchingMinors
import StanleyConj.HookRibbonPivotRank
import Mathlib.RingTheory.Nullstellensatz

/-!
# Minors at the two ends of the distance deformation

For a column at position `2j` and row at `2i+1`, put the absolute
distance in the exponent of the parameter. Subtracting or adding the
signed distance gives two polynomial matrices. At zero these retain
opposite triangles. Away from zero they are diagonal rescalings of
the original matrix, so the same minors are nonzero.

We work with an arbitrary coordinate index and field extension, as needed
for the specialization in *Exact prefix and circular counts*, §5
(unpublished `prefix_count.md` at `6ea539c`).
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours

open Matrix Finset MvPolynomial

variable {p : ℕ} {K R : Type*} [Field K] [CommRing R]
  {ι : Type*}

/-- The absolute distance from the column vertex to the row vertex. -/
def matrixDistance (i j : Fin p) : ℕ :=
  (2*i.val+1-2*j.val) + (2*j.val-(2*i.val+1))

/-- Subtract the signed distance on the first line and add it on
the reflected line. Only one triangle has positive exponents. -/
def triangleDistance (first : Bool) (i j : Fin p) : ℕ :=
  if first then 2*(2*j.val-(2*i.val+1)) else 2*(2*i.val+1-2*j.val)

/-- Multiply each entry by the indicated power of the parameter. -/
def distanceMatrix (d : Fin p → Fin p → ℕ) (u : ι) (A : Fin p → Fin p → ι)
    (z : ι → R) : Matrix (Fin p) (Fin p) R :=
  Matrix.of fun i j => z u ^ d i j * z (A i j)

/-- Evaluating a polynomial minor gives the same minor of the
matrix at that point. The row and column maps may repeat indices. -/
theorem aeval_distance_minor {F : Type*} [Field F] [Algebra K F]
    (d : Fin p → Fin p → ℕ) (u : ι) (A : Fin p → Fin p → ι)
    {I : Type*} [Fintype I] [DecidableEq I] (r c : I → Fin p) (z : ι → F) :
    aeval z (((distanceMatrix d u A (X : ι → MvPolynomial ι K)).submatrix r c).det) =
      ((distanceMatrix d u A z).submatrix r c).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp [AlgHom.mapMatrix_apply, distanceMatrix]

/-- A nonzero minor of either triangle away from zero gives a
nonzero minor of the distance matrix on exactly the same indices. -/
theorem distance_minor_ne_zero (first : Bool) (u : ι) (A : Fin p → Fin p → ι)
    {I : Type*} [Fintype I] [DecidableEq I] (r c : I → Fin p) {z : ι → K}
    (ht : z u ≠ 0)
    (h : ((distanceMatrix (triangleDistance first) u A z).submatrix r c).det ≠ 0) :
    ((distanceMatrix matrixDistance u A z).submatrix r c).det ≠ 0 := by
  let M := (distanceMatrix (triangleDistance first) u A z).submatrix r c
  let N := (distanceMatrix matrixDistance u A z).submatrix r c
  let w (i : I) := z u ^ (2*(r i).val+1)
  let v (j : I) := z u ^ (2*(c j).val)
  have hw : ∏ i, w i ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ ht
  have hv : ∏ j, v j ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ ht
  change M.det ≠ 0 at h
  change N.det ≠ 0
  intro he
  cases first
  · have eq : (Matrix.of fun i j => v j * M i j) = Matrix.of fun i j => w i * N i j := by
      ext i j
      simp only [v,w,M,N,submatrix_apply,distanceMatrix,of_apply,← mul_assoc,← pow_add]
      congr 2
      simp only [triangleDistance,matrixDistance,Bool.false_eq_true,ite_false]
      omega
    have hd := congrArg Matrix.det eq
    rw [det_mul_row,det_mul_column,he,mul_zero] at hd
    exact mul_ne_zero hv h hd
  · have eq : (Matrix.of fun i j => w i * M i j) = Matrix.of fun i j => v j * N i j := by
      ext i j
      simp only [v,w,M,N,submatrix_apply,distanceMatrix,of_apply,← mul_assoc,← pow_add]
      congr 2
      simp only [triangleDistance,matrixDistance,ite_true]
      omega
    have hd := congrArg Matrix.det eq
    rw [det_mul_column,det_mul_row,he,mul_zero] at hd
    exact mul_ne_zero hw h hd

/-- Whenever equations of a family hold at a point over a field
extension, a rank bound for the original distance matrices holds
there too. The argument uses minors of size `a+1`. -/
theorem distance_rank_le {F : Type*} [Field F] [Algebra K F]
    (u : ι) (A : Fin p → Fin p → ι) {a : ℕ} {V : Set (ι → K)}
    (hr : ∀ x ∈ V, (distanceMatrix matrixDistance u A x).rank ≤ a)
    {z : ι → F} (hz : ∀ f ∈ vanishingIdeal K V, aeval z f = 0) :
    (distanceMatrix matrixDistance u A z).rank ≤ a := by
  apply Nat.le_of_lt_succ
  apply Pivot.rank_lt_of_minors
  intro r c _ _
  rw [← aeval_distance_minor (K := K)]
  apply hz
  apply mem_vanishingIdeal_iff.mpr
  intro x hx
  rw [aeval_distance_minor]
  by_contra he
  have hb := ((distanceMatrix matrixDistance u A x).rank_submatrix_le r c).trans (hr x hx)
  rw [rank_of_det_ne_zero he, Fintype.card_fin] at hb
  omega

/-- If all polynomials nonzero at the special point remain nonzero
over the extension, every matching minor from the selected triangle
is nonzero in the distance matrix at a nonzero parameter. -/
theorem MatchingMinors.lift_distance {F : Type*} [Field F] [Algebra K F]
    {u : ι} {A : Fin p → Fin p → ι} {E : Finset (Fin p × Fin p)}
    {first : Bool} {w : ι → K} {z : ι → F}
    (h : MatchingMinors (distanceMatrix (triangleDistance first) u A w) E)
    (ht : z u ≠ 0)
    (hz : ∀ f : MvPolynomial ι K, aeval w f ≠ 0 → aeval z f ≠ 0) :
    MatchingMinors (distanceMatrix matrixDistance u A z) E := by
  intro U hU
  apply distance_minor_ne_zero first u A (fun e : U => e.val.2) (fun e : U => e.val.1) ht
  rw [← aeval_distance_minor (K := K)]
  apply hz
  rw [aeval_distance_minor]
  exact h U hU

/-- On a partial matching all selected minors are diagonal in arrow
order. Nonzero weights may vary independently between the arrows. -/
theorem matchingMinors_of_support {M : Matrix (Fin p) (Fin p) K} {E : Finset (Fin p × Fin p)}
    (hs : ∀ c r, M r c ≠ 0 ↔ (c,r) ∈ E)
    (hc : Set.InjOn Prod.fst (↑E : Set (Fin p × Fin p)))
    (hr : Set.InjOn Prod.snd (↑E : Set (Fin p × Fin p))) : MatchingMinors M E := by
  intro U hU
  let v (i : U) := M i.val.2 i.val.1
  have hd : arrowMatrix M U = diagonal v := by
    ext i j
    rw [diagonal_apply]
    split
    · next he => subst j; rfl
    · next he =>
      change M i.val.2 j.val.1 = 0
      by_contra hn
      have hm := (hs _ _).mp hn
      exact he (Subtype.ext ((hr (hU i.property) hm rfl).trans (hc hm (hU j.property) rfl)))
  rw [hd,det_diagonal]
  exact prod_ne_zero_iff.mpr fun i _ => (hs _ _).mpr (hU i.property)

end SymFun.HookRibbon.Circular.Tours
