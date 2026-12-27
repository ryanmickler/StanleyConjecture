import StanleyConj.HookRibbonNodalRecovery
import StanleyConj.UnionCommutingPencil

/-!
# Conjugacy on the cyclic locus of the matrix model

Codex, *The union germ and both limit dimensions for an arbitrary hook*,
`bdd_hook_germ.md` at `52e4bc7`, §3, proof of (9). We extend the
distinct-eigenvalue step to every point of (1) at which the first matrix
has a cyclic vector. Matching iterates intertwines that matrix by
Cayley–Hamilton. The scalar product then determines the other matrix.
-/

noncomputable section

namespace SymFun.HookRibbon.Nodal

open Polynomial UnionCorr
open scoped Matrix

variable {K ι κ : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {a b : ℕ}

/-- Matching the first `n` iterates of two vectors already matches all
iterates if the two matrices have the same characteristic polynomial of
positive degree `n`. -/
theorem match_powers [Nonempty ι] (A : Matrix ι ι K) (M : Matrix κ κ K)
    (T : Matrix ι κ K) (w : ι → K) (v : κ → K)
    (hc : A.charpoly = M.charpoly)
    (ht : ∀ i < Fintype.card ι, T *ᵥ (M^i *ᵥ v) = A^i *ᵥ w) (d : ℕ) :
    T *ᵥ (M^d *ᵥ v) = A^d *ᵥ w := by
  have hn : A.charpoly ≠ 1 := by
    intro he
    have h := A.charpoly_natDegree_eq_dim
    rw [he, natDegree_one] at h
    exact Fintype.card_ne_zero h.symm
  let q := X^d %ₘ A.charpoly
  have hd : q.natDegree < Fintype.card ι := by
    rw [← A.charpoly_natDegree_eq_dim]
    exact natDegree_modByMonic_lt _ A.charpoly_monic hn
  rw [M.pow_eq_aeval_mod_charpoly, A.pow_eq_aeval_mod_charpoly, ← hc]
  change T *ᵥ act M v q = act A w q
  rw [q.as_sum_range_C_mul_X_pow' hd, map_sum, map_sum, Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [C_mul', map_smul, map_smul, act_pow, act_pow, Matrix.mulVec_smul,
    ht i (Finset.mem_range.mp hi)]

/-- The horizontal iterates starting at the last leg cell, with columns
numbered in the same order as `UnionCorr.powerOrbitMatrix`. -/
def Data.orbit (D : Data K a b) (ι : Type*) [Fintype ι] :
    Matrix (Cell (hookShape a b)) ι K :=
  Matrix.of fun c j => (D.matX^(Fintype.equivFin ι j).val *ᵥ ey b) c

/-- Every hook basis vector occurs up to a nonzero scalar among the first
`a+b+1` horizontal iterates if the pivot product is nonzero. -/
theorem Data.orbit_covers (D : Data K a b) (hz : D.U * D.V ≠ 0)
    (hc : Fintype.card ι = a+b+1) (c : Cell (hookShape a b)) :
    ∃ v, D.orbit ι *ᵥ v = Pi.single c 1 := by
  have h (k : ℕ) (hk : k < Fintype.card ι) :
      D.orbit ι *ᵥ Pi.single ((Fintype.equivFin ι).symm ⟨k,hk⟩) 1 = D.matX^k *ᵥ ey b := by
    rw [Matrix.mulVec_single_one]
    ext
    simp [Matrix.col, orbit]
  rcases cell_cases c with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
  · have hk : b+i < Fintype.card ι := by omega
    refine ⟨((D.U*D.V)^b)⁻¹ • Pi.single ((Fintype.equivFin ι).symm ⟨b+i,hk⟩) 1, ?_⟩
    rw [Matrix.mulVec_smul, h _ hk, show D.matX^(b+i) *ᵥ ey b =
      (D.U*D.V)^b • ex i from D.axisX.pow_x i hi, inv_smul_smul₀ (pow_ne_zero _ hz), ex_eq b hi]
  · have hk : b-j < Fintype.card ι := by omega
    refine ⟨((D.U*D.V)^(b-j))⁻¹ • Pi.single ((Fintype.equivFin ι).symm ⟨b-j,hk⟩) 1, ?_⟩
    rw [Matrix.mulVec_smul, h _ hk, show D.matX^(b-j) *ᵥ ey b =
      (D.U*D.V)^(b-j) • ey (b-(b-j)) from D.axisX.pow_y (b-j) (by omega),
      inv_smul_smul₀ (pow_ne_zero _ hz), Nat.sub_sub_self hj, ey_eq a hj]

/-- The orbit matrix is invertible, with the row and column index types
kept distinct. No ordering of the hook cells has to be chosen. -/
theorem Data.orbit_inverse (D : Data K a b) (hz : D.U * D.V ≠ 0)
    (hc : Fintype.card ι = a+b+1) :
    ∃ S : Matrix ι (Cell (hookShape a b)) K,
      D.orbit ι * S = 1 ∧ S * D.orbit ι = 1 := by
  choose g hg using D.orbit_covers hz hc
  let S := Matrix.of fun j c => g c j
  have he : D.orbit ι * S = 1 := by
    ext i j
    change (D.orbit ι *ᵥ g j) i = _
    rw [hg, Pi.single_apply, Matrix.one_apply]
  exact ⟨S, he, (Matrix.mul_eq_one_comm_of_equiv
    (Fintype.equivOfCardEq ((card_cells a b).trans hc.symm))).mp he⟩

/-- A change of basis matching the two cyclic systems intertwines their
first matrices, including the last column of the cyclic basis. -/
theorem Data.intertwine_of_match [Nonempty ι] (D : Data K a b)
    (A : Matrix ι ι K) (w : ι → K) (T : Matrix ι (Cell (hookShape a b)) K)
    (hz : D.U * D.V ≠ 0) (hc : Fintype.card ι = a+b+1)
    (hp : A.charpoly = D.matX.charpoly) (ht : T * D.orbit ι = powerOrbitMatrix A w) :
    A * T = T * D.matX := by
  have hmatch (i : ℕ) (hi : i < Fintype.card ι) :
      T *ᵥ (D.matX^i *ᵥ ey b) = A^i *ᵥ w := by
    let j := (Fintype.equivFin ι).symm ⟨i,hi⟩
    have he : T *ᵥ (D.matX^(Fintype.equivFin ι j).val *ᵥ ey b) =
        A^(Fintype.equivFin ι j).val *ᵥ w :=
      congrArg (fun M : Matrix ι ι K => M.col j) ht
    simpa [j] using he
  have hall := match_powers A D.matX T w (ey b) hp hmatch
  have he : A * T * D.orbit ι = T * D.matX * D.orbit ι := by
    ext i j
    let k := (Fintype.equivFin ι j).val
    change ((A * T) *ᵥ (D.matX^k *ᵥ ey b)) i = ((T * D.matX) *ᵥ (D.matX^k *ᵥ ey b)) i
    rw [← Matrix.mulVec_mulVec, hall, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec (ey b) D.matX, ← pow_succ', ← pow_succ', hall]
  obtain ⟨S, hS, _⟩ := D.orbit_inverse hz hc
  simpa only [Matrix.mul_assoc, hS, Matrix.mul_one] using congrArg (· * S) he

/-- With invertible pivot product the opposite-axis intertwining
identity follows from the first. -/
theorem Data.intertwine_other (D : Data K a b)
    (A B : Matrix ι ι K) (T : Matrix ι (Cell (hookShape a b)) K)
    (hz : D.U * D.V ≠ 0) (hba : B * A = (D.U * D.V) • (1 : Matrix ι ι K))
    (ht : A * T = T * D.matX) : B * T = T * D.matY := by
  have he := congrArg (fun L => B * L * D.matY) ht
  simp only [← Matrix.mul_assoc, hba, Matrix.smul_mul, Matrix.one_mul] at he
  rw [Matrix.mul_assoc (B * T), D.matX_mul_matY, Matrix.mul_smul, Matrix.mul_one] at he
  simpa only [inv_smul_smul₀ hz] using congrArg ((D.U * D.V)⁻¹ • ·) he.symm

/-- Every point of (1) with cyclic first matrix is simultaneously
conjugate to the recovered multiplication matrices. No splitting or
simple-root hypothesis on the characteristic polynomial is needed. -/
theorem conjugate_recoverPoint {x : YCoord (a+b+1) → ℂ} (hx : x ∈ Yopen a b)
    (w : Fin (a+b+1) → ℂ) (hw : (powerOrbitMatrix (ymatA x) w).det ≠ 0) :
    ∃ (T : Matrix (Fin (a+b+1)) (Cell (hookShape a b)) ℂ)
      (S : Matrix (Cell (hookShape a b)) (Fin (a+b+1)) ℂ),
      T * S = 1 ∧ S * T = 1 ∧ ymatA x * T = T * (recoverPoint a b x).matX ∧
        ymatB x * T = T * (recoverPoint a b x).matY := by
  let D := recoverPoint a b x
  let W := powerOrbitMatrix (ymatA x) w
  have hu : IsUnit W.det := isUnit_iff_ne_zero.mpr hw
  have hz : D.U * D.V ≠ 0 := hx.1
  have hc := Fintype.card_fin (a+b+1)
  obtain ⟨S, hOS, hSO⟩ := D.orbit_inverse hz hc
  have ht : W * S * D.orbit (Fin (a+b+1)) = W := by
    rw [Matrix.mul_assoc, hSO, Matrix.mul_one]
  have he := D.intertwine_of_match (ymatA x) w (W * S) hz hc (recoverPoint_charpoly hx).1 ht
  refine ⟨W * S, D.orbit (Fin (a+b+1)) * W⁻¹, ?_, ?_, he,
    D.intertwine_other _ _ _ hz hx.2.2.1 he⟩
  · rw [← Matrix.mul_assoc, ht, Matrix.mul_nonsing_inv _ hu]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc (D.orbit (Fin (a+b+1))), Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_one, hOS]

end SymFun.HookRibbon.Nodal
