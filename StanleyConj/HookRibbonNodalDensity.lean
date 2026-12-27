import StanleyConj.HookRibbonNodalCyclic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Testing the matrix ideal on cyclic matrices

Codex, *The union germ and both limit dimensions for an arbitrary hook*,
`bdd_hook_germ.md` at `52e4bc7`, §3, proof of (9). We deform the first
matrix along a pencil ending at a cyclic matrix. Keeping the product of
the pivots fixed determines the second matrix and both pivots along the
pencil. This proves density for the reverse map of (9).
-/

noncomputable section

namespace SymFun.HookRibbon.Nodal

open UnionCorr Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b p : ℕ}

/-- A pencil through an arbitrary complex matrix whose first powers
applied to a fixed vector form a basis off a finite set. -/
theorem cyclic_pencil (A : Matrix ι ι ℂ) :
    ∃ (L : ℂ → Matrix ι ι ℂ) (w : ι → ℂ), Continuous L ∧ L 0 = A ∧
      ∀ᶠ t in cofinite, (powerOrbitMatrix (L t) w).det ≠ 0 := by
  let E : Matrix ι ι ℂ ≃ₐ[ℂ] Module.End ℂ (ι → ℂ) := Matrix.toLinAlgEquiv'
  obtain ⟨d, w, _, hw⟩ := exists_commute_isCyclicVector (E A)
  let D := E.symm d
  have hd : (powerOrbitMatrix D w).det ≠ 0 := by
    apply (isCyclicVector_toLin_iff D w).mp
    change IsCyclicVector (E (E.symm d)) w
    rwa [E.apply_symm_apply]
  let L := fun t : ℂ => (1-t) • A + t • D
  let q := (powerOrbitMatrix (matrixPencil A D) (Polynomial.C ∘ w)).det
  have hq (t : ℂ) : q.eval t = (powerOrbitMatrix (L t) w).det := by
    let e : Polynomial ℂ →+* ℂ := (Polynomial.aeval t).toRingHom
    change e (powerOrbitMatrix (matrixPencil A D) (Polynomial.C ∘ w)).det = _
    rw [RingHom.map_det, map_powerOrbitMatrix,
      show e ∘ (Polynomial.C ∘ w) = w from funext fun i => Polynomial.aeval_C (x := t) (w i)]
    rw [show e.mapMatrix (matrixPencil A D) = L t from eval_matrixPencil A D t]
  have hne : q ≠ 0 := by
    intro he
    have h := hq 1
    rw [he, Polynomial.eval_zero, show L 1 = D by simp [L]] at h
    exact hd h.symm
  exact ⟨L, w, by unfold L; fun_prop, by simp [L],
    (Polynomial.eventually_eval_ne_zero_cofinite hne).mono fun t ht => by rwa [← hq]⟩

/-- Assemble the two matrices and the two pivots in the coordinate order of (1). -/
def pointOf (A B : Matrix (Fin p) (Fin p) ℂ) (U V : ℂ) : YCoord p → ℂ
  | .A i j => A i j
  | .B i j => B i j
  | .U => U
  | .V => V

/-- Keeping `UV` fixed, use the determinant ratio to correct the two
pivots when the first matrix changes from `ymatA x` to `A`. -/
def atMatrix (x : YCoord p → ℂ) (A : Matrix (Fin p) (Fin p) ℂ) : YCoord p → ℂ :=
  pointOf A ((x .U * x .V) • A⁻¹)
    (x .U * (A.det / (ymatA x).det)) (x .V * ((ymatA x).det / A.det))

/-- The first matrix is nonsingular throughout (1). -/
theorem det_ne_zero {x : YCoord (a+b+1) → ℂ} (hx : x ∈ Yopen a b) :
    (ymatA x).det ≠ 0 := by
  rw [hx.2.2.2]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (left_ne_zero_of_mul hx.1)) (pow_ne_zero _ hx.1)

/-- On the invertible locus these changes preserve all equations of (1). -/
theorem atMatrix_mem {x : YCoord (a+b+1) → ℂ} (hx : x ∈ Yopen a b)
    {A : Matrix (Fin (a+b+1)) (Fin (a+b+1)) ℂ} (ha : A.det ≠ 0) :
    atMatrix x A ∈ Yopen a b := by
  have hd := det_ne_zero hx
  have hu := isUnit_iff_ne_zero.mpr ha
  have hz : atMatrix x A .U * atMatrix x A .V = x .U * x .V := by
    simp only [atMatrix, pointOf]
    field_simp
  have hab : ymatB (atMatrix x A) = (x .U * x .V) • A⁻¹ := rfl
  have haa : ymatA (atMatrix x A) = A := rfl
  refine ⟨by rw [hz]; exact hx.1, ?_, ?_, ?_⟩
  · rw [hz, haa, hab, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hu]
  · rw [hz, hab, haa, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hu]
  · rw [hz, haa]
    change _ = _ * (x .U * (A.det / (ymatA x).det)) * _
    calc
      _ = (ymatA x).det * (A.det / (ymatA x).det) := by field_simp
      _ = _ := by rw [hx.2.2.2]; ring

/-- At the initial matrix the inverse formula recovers the given
second matrix and both original pivots. -/
theorem atMatrix_self {x : YCoord (a+b+1) → ℂ} (hx : x ∈ Yopen a b) :
    atMatrix x (ymatA x) = x := by
  have hd := det_ne_zero hx
  have he : (x .U * x .V) • (ymatA x)⁻¹ = ymatB x := by
    have h := congrArg (fun M => (ymatA x)⁻¹ * M) hx.2.1
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
      Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h
    exact h.symm
  unfold atMatrix
  rw [he, div_self hd, mul_one, mul_one]
  funext c
  cases c <;> rfl

/-- The determinant ratios and inverse matrix are continuous at any
starting point of (1). -/
theorem continuousAt_atMatrix {x : YCoord (a+b+1) → ℂ} (hx : x ∈ Yopen a b) :
    ContinuousAt (atMatrix x) (ymatA x) := by
  have hd := det_ne_zero hx
  have hi := continuousAt_matrix_inv (ymatA x)
    (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hd)
  rw [continuousAt_pi]
  intro c
  cases c with
  | A i j => exact continuousAt_pi.mp (continuousAt_pi.mp continuousAt_id i) j
  | B i j =>
    have hs := (continuousAt_const (y := x .U * x .V)).smul hi
    exact continuousAt_pi.mp (continuousAt_pi.mp hs i) j
  | U =>
    exact continuousAt_const.mul (continuous_id.matrix_det.continuousAt.div
      continuousAt_const hd)
  | V =>
    exact continuousAt_const.mul (continuousAt_const.div
      continuous_id.matrix_det.continuousAt hd)

/-- Every point of (1) is a limit of points of (1) with cyclic first
matrix. In particular, imposing any additional open condition on the
starting point is compatible with using these approximations. -/
theorem mem_closure_cyclic {x : YCoord (a+b+1) → ℂ} (hx : x ∈ Yopen a b) :
    x ∈ closure {y ∈ Yopen a b | ∃ w, (powerOrbitMatrix (ymatA y) w).det ≠ 0} := by
  obtain ⟨L, w, hL, h0, hw⟩ := cyclic_pencil (ymatA x)
  have hc : Tendsto (fun t => atMatrix x (L t)) (𝓝[≠] (0 : ℂ)) (𝓝 x) := by
    have he := (continuousAt_atMatrix hx).tendsto.comp
      (show Tendsto L (𝓝[≠] (0 : ℂ)) (𝓝 (ymatA x)) by
        rw [← h0]; exact hL.continuousAt.continuousWithinAt)
    rw [atMatrix_self hx] at he
    exact he
  have hd := hL.matrix_det.continuousAt.eventually_ne
    (show (L 0).det ≠ 0 by rw [h0]; exact det_ne_zero hx)
  apply mem_closure_of_tendsto hc
  filter_upwards [hw.filter_mono (nhdsNE_le_cofinite (0 : ℂ)),
    hd.filter_mono nhdsWithin_le_nhds] with t ht ht'
  exact ⟨atMatrix_mem hx ht', w, ht⟩

/-- Testing a polynomial on the cyclic locus suffices for membership
in the whole reduced matrix ideal. -/
theorem mem_Yideal_of_cyclic (f : MvPolynomial (YCoord (a+b+1)) ℂ)
    (hf : ∀ x ∈ Yopen a b, ∀ w, (powerOrbitMatrix (ymatA x) w).det ≠ 0 →
      MvPolynomial.eval x f = 0) : f ∈ Yideal a b := by
  rw [Yideal, MvPolynomial.mem_vanishingIdeal_iff]
  intro x hx
  have hs : {y ∈ Yopen a b | ∃ w, (powerOrbitMatrix (ymatA y) w).det ≠ 0} ⊆
      {y | MvPolynomial.eval y f = 0} := by
    rintro y ⟨hy, w, hw⟩
    exact hf y hy w hw
  exact closure_minimal hs (isClosed_eq (MvPolynomial.continuous_eval f) continuous_const)
    (mem_closure_cyclic hx)

end SymFun.HookRibbon.Nodal
