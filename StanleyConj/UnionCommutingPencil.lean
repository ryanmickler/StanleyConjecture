import StanleyConj.UnionCyclicEndomorphism
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Polynomial pencils of commuting matrices

The cyclic-vector determinant and the determinant of traces of powers detect the two
open conditions in the commuting-variety deformation to pairs with distinct joint points.
-/

open Matrix Polynomial

namespace UnionCorr

noncomputable section

variable {K R n : Type*} [Field K] [CommRing R] [Fintype n] [DecidableEq n]

/-- Numbers the finite index set from zero to assign one matrix power to each orbit column. -/
private abbrev powerIndex (i : n) : ℕ := (Fintype.equivFin n i).val

/-- The columns are the first powers of a matrix applied to a vector. -/
def powerOrbitMatrix (A : Matrix n n R) (v : n → R) : Matrix n n R :=
  Matrix.of fun i j => (A ^ powerIndex j *ᵥ v) i

/-- The matrix with columns given by the successive iterates of a vector commutes with
specialization of the matrix and vector. -/
theorem map_powerOrbitMatrix {S : Type*} [CommRing S] (f : R →+* S)
    (A : Matrix n n R) (v : n → R) :
    f.mapMatrix (powerOrbitMatrix A v) = powerOrbitMatrix (f.mapMatrix A) (f ∘ v) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, powerOrbitMatrix, Matrix.of_apply]
  rw [← Matrix.map_pow]
  simp [Matrix.mulVec, dotProduct]

/-- A linear combination of power-orbit columns applies the same linear combination of matrix
powers to the orbit vector. -/
private theorem powerOrbitMatrix_mulVec (A : Matrix n n K) (v a : n → K) :
    powerOrbitMatrix A v *ᵥ a = (∑ i : n, a i • A ^ powerIndex i) *ᵥ v := by
  rw [Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    powerOrbitMatrix, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Evaluating a sum of one-variable monomials at a matrix gives the corresponding linear
combination of its powers. -/
private theorem aeval_sum_monomial (A : Matrix n n K) (a : n → K) :
    Polynomial.aeval A (∑ i : n, monomial (powerIndex i) (a i)) =
      ∑ i : n, a i • A ^ powerIndex i := by
  simp only [map_sum, Polynomial.aeval_monomial, Algebra.smul_def]

/-- The cyclic-vector condition is the nonvanishing of the determinant of the power columns. -/
theorem isCyclicVector_toLin_iff (A : Matrix n n K) (v : n → K) :
    IsCyclicVector (Matrix.toLinAlgEquiv' A) v ↔ (powerOrbitMatrix A v).det ≠ 0 := by
  have heval (p : K[X]) :
      Polynomial.aeval (Matrix.toLinAlgEquiv' A) p v = Polynomial.aeval A p *ᵥ v := by
    rw [Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' : Matrix n n K ≃ₐ[K] _)]
    rfl
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  constructor
  · intro hv w
    obtain ⟨p, hp⟩ := hv w
    change Polynomial.aeval (Matrix.toLinAlgEquiv' A) p v = w at hp
    cases isEmpty_or_nonempty n
    · exact ⟨0, Subsingleton.elim _ _⟩
    · let q := p %ₘ A.charpoly
      have hchar : A.charpoly ≠ 1 := by
        intro h
        have hc := A.charpoly_natDegree_eq_dim
        rw [h, Polynomial.natDegree_one] at hc
        exact (Fintype.card_ne_zero) hc.symm
      have hq : q.natDegree < Fintype.card n :=
        A.charpoly_natDegree_eq_dim ▸ Polynomial.natDegree_modByMonic_lt p A.charpoly_monic hchar
      have hsum : (∑ i : n, monomial (powerIndex i) (q.coeff (powerIndex i))) = q := by
        calc
          _ = ∑ i : Fin (Fintype.card n), monomial i.val (q.coeff i.val) :=
            (Fintype.equivFin n).sum_comp _
          _ = _ := (Finset.sum_range _).symm.trans (q.as_sum_range' _ hq).symm
      refine ⟨fun i => q.coeff (powerIndex i), ?_⟩
      rw [powerOrbitMatrix_mulVec, ← aeval_sum_monomial, hsum, ← A.aeval_eq_aeval_mod_charpoly,
        ← heval, hp]
  · intro hv w
    obtain ⟨a, ha⟩ := hv w
    refine ⟨∑ i : n, monomial (powerIndex i) (a i), ?_⟩
    change Polynomial.aeval (Matrix.toLinAlgEquiv' A) _ v = _
    rw [heval, aeval_sum_monomial, ← powerOrbitMatrix_mulVec, ha]

/-- The trace pairing on the first powers of a matrix. -/
def powerTraceMatrix (A : Matrix n n R) : Matrix n n R :=
  Matrix.of fun i j => (A ^ (powerIndex i + powerIndex j)).trace

/-- The matrix of traces of powers specializes entrywise. Its determinant can therefore be tested
along a polynomial pencil. -/
theorem map_powerTraceMatrix {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix n n R) :
    f.mapMatrix (powerTraceMatrix A) = powerTraceMatrix (f.mapMatrix A) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, powerTraceMatrix, Matrix.of_apply]
  rw [AddMonoidHom.map_trace f]
  change ((A ^ _).map f).trace = _
  rw [Matrix.map_pow]

/-- A diagonal matrix with pairwise distinct entries has nondegenerate trace pairing on its powers. -/
theorem det_powerTraceMatrix_diagonal_ne_zero (β : n → K) (hβ : Function.Injective β) :
    (powerTraceMatrix (Matrix.diagonal β)).det ≠ 0 := by
  let e := Fintype.equivFin n
  let V := (Matrix.vandermonde (β ∘ e.symm)).submatrix e e
  have hv (i j : n) : V i j = β i ^ powerIndex j := by
    simp [V, e, Matrix.vandermonde, powerIndex]
  have hV : V.det ≠ 0 := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr (fun h => (ne_of_gt (Finset.mem_Ioi.mp hj)) (e.symm.injective (hβ h)))
  have hT : powerTraceMatrix (Matrix.diagonal β) = Vᵀ * V := by
    ext i j
    change (Matrix.diagonal β ^ (powerIndex i + powerIndex j)).trace = _
    rw [Matrix.diagonal_pow, Matrix.trace_diagonal, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, hv, Pi.pow_apply, pow_add]
  rw [hT, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero hV hV

/-- Nondegeneracy of the power traces forces the listed eigenvalues to be distinct. -/
theorem injective_of_det_powerTraceMatrix_ne_zero {A : Matrix n n K} {β : n → K}
    (hA : (powerTraceMatrix A).det ≠ 0)
    (htrace : ∀ j : ℕ, (A ^ j).trace = ∑ i, β i ^ j) : Function.Injective β := by
  let V : Matrix n n K := Matrix.of fun i j => β i ^ powerIndex j
  have hT : powerTraceMatrix A = Vᵀ * V := by
    ext i j
    change (A ^ (powerIndex i + powerIndex j)).trace = _
    rw [htrace, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, V, Matrix.of_apply, pow_add]
  intro i j hij
  by_contra hne
  have hdet : Vᵀ.det = 0 := Matrix.det_zero_of_column_eq hne fun _ => by
    simp only [Matrix.transpose_apply, V, Matrix.of_apply, hij]
  exact hA (by rw [hT, Matrix.det_mul, hdet, zero_mul])

/-- The polynomial pencil with prescribed endpoints at zero and one. -/
def matrixPencil (A D : Matrix n n K) : Matrix n n K[X] :=
  ((1 : K[X]) - X) • (Polynomial.C : K →+* K[X]).mapMatrix A +
    (X : K[X]) • (Polynomial.C : K →+* K[X]).mapMatrix D

/-- At parameter `t`, the polynomial pencil evaluates to the affine combination of its two endpoint
matrices. -/
theorem eval_matrixPencil (A D : Matrix n n K) (t : K) :
    (Polynomial.aeval t).mapMatrix (matrixPencil A D) = (1 - t) • A + t • D := by
  ext i j
  simp [matrixPencil, RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul]
  exact mul_comm _ _

/-- If both endpoints commute with a fixed matrix, the entire pencil commutes with it. -/
theorem commute_matrixPencil {A B D : Matrix n n K} (hA : Commute B A) (hD : Commute B D) :
    Commute ((Polynomial.C : K →+* K[X]).mapMatrix B) (matrixPencil A D) := by
  let C : Matrix n n K →+* Matrix n n K[X] := (Polynomial.C : K →+* K[X]).mapMatrix
  unfold matrixPencil
  exact ((hA.map C).smul_right _).add_right ((hD.map C).smul_right _)

end

end UnionCorr
