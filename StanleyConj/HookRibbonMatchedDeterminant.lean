import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Linearizing a rank minor at a matching

Add one row and column to an invertible matching minor, choosing
a row and a column that vanish at the point. In the first-order
expansion the corner is the only entry with a nonzero cofactor.
This proves the kernel to cokernel condition of the matching
tangent calculation without choosing a local basis of matrices.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Matrix

variable {R K : Type*} [CommRing R] [Field K] {n : ℕ}

/-- A derivation at a point that annihilates a bordered determinant
also annihilates the corner when the first row and column vanish at
that point and the remaining minor is nonzero. -/
theorem corner_vanishes (φ : R →+* K) (D : R →+ K)
    (hD : ∀ x y, D (x*y) = φ x * D y + φ y * D x)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (hr : ∀ j, φ (A 0 j) = 0) (hc : ∀ i, φ (A i 0) = 0)
    (hm : φ (A.submatrix Fin.succ Fin.succ).det ≠ 0) (h : D A.det = 0) :
    D (A 0 0) = 0 := by
  rw [det_succ_row_zero, map_sum, Fintype.sum_eq_single 0] at h
  · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero] at h
    rw [hD,hr,zero_mul,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left hm
  · intro j hj
    have he : φ (A.submatrix Fin.succ j.succAbove).det = 0 := by
      obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hj.symm
      rw [RingHom.map_det]
      apply det_eq_zero_of_column_eq_zero k
      intro i
      change φ (A i.succ (j.succAbove k)) = 0
      rw [hk,hc]
    rw [hD, map_mul, hr, he, mul_zero, zero_mul, zero_mul, zero_add]

/-- A partial permutation matrix of rank `n` has a nonzero minor
on its matched rows and columns. The derivative of every entry
outside both lists is zero if the derivatives of all minors of
size `n+1` vanish. -/
theorem unmatched_entry_vanishes {I J : Type*} (φ : R →+* K) (D : R →+ K)
    (hD : ∀ x y, D (x*y) = φ x * D y + φ y * D x)
    (A : Matrix I J R) (r : Fin n → I) (c : Fin n → J)
    (hm : ∀ i j, φ (A (r i) (c j)) ≠ 0 ↔ i = j)
    (hd : ∀ (u : Fin (n+1) → I) (w : Fin (n+1) → J), D (A.submatrix u w).det = 0)
    (i : I) (j : J) (hr : ∀ k, φ (A i k) = 0) (hc : ∀ k, φ (A k j) = 0) :
    D (A i j) = 0 := by
  let r' : Fin (n+1) → I := Fin.cons i r
  let c' : Fin (n+1) → J := Fin.cons j c
  have h : φ ((A.submatrix r' c').submatrix Fin.succ Fin.succ).det ≠ 0 := by
    rw [RingHom.map_det]
    let v (k : Fin n) := φ (A (r k) (c k))
    have he : φ.mapMatrix ((A.submatrix r' c').submatrix Fin.succ Fin.succ) = diagonal v := by
      ext k l
      change φ (A (r' k.succ) (c' l.succ)) = _
      simp only [r',c',Fin.cons_succ,diagonal_apply]
      split
      · next hkl => subst l; rfl
      · next hkl => exact not_not.mp (mt (hm k l).mp hkl)
    rw [he,det_diagonal]
    exact prod_ne_zero_iff.mpr fun k _ => (hm k k).mpr rfl
  exact corner_vanishes φ D hD (A.submatrix r' c') (fun k => hr (c' k))
    (fun k => hc (r' k)) h (hd r' c')

end SymFun.HookRibbon.Circular.Tours
