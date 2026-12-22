import StanleyConj.FischerProduct
import StanleyConj.UnionYnClassDEP
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# `DetColon n`, proved for every `n ≥ 2`

Let `B` be the generic `n × n` matrix, `ℂ[B]` its coordinate ring (`BRing n`), `𝔭 = minorIdeal n`
the ideal of the minors of size `n - 1` (the entries of `adj(B)`), and
`F_k = ∑_e 𝔭^{k - 2e} det(B)^e` (`Fk n k`). This file proves `UnionCorr.DetColon n` for `n ≥ 2`:

  if `det(B) · h ∈ F_{k+2}`, then `h ∈ F_k`

(`UnionCorr.detColonN`). It uses no `sorry` and no published result on determinantal ideals. It
proves the colon statement only, not the description `𝔭^{(k)} = F_k` of the symbolic powers.

**Sources.** The proof is ours and unpublished. The statement `DetColon n` is the one that the
proof of Proposition 3.1 of `union_correspondence_note.tex` (version of 7 December 2026) deduces
from Theorem 7.1 (2), p. 158, of C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and
determinantal varieties*, Invent. Math. 56 (1980), 129–165, which describes the symbolic powers of
`𝔭`, and from the additivity of the order of vanishing along `𝔭` (W. Bruns, A. Conca, *Gröbner
bases and determinantal ideals*, arXiv:math/0302058v3, Section 2).

## The proof

The method is the highest weight argument for the action of `GL_n × GL_n` on `ℂ[B]`, with the Lie
algebra operators and the Fischer inner product.

* **Operators.** For `i ≠ j` let `E^{row}_{ij} = ∑_l B_il ∂/∂B_jl` (`Erow`) and
  `E^{col}_{ij} = ∑_l B_li ∂/∂B_lj` (`Ecol`). The coefficient of `t` of `f(B + t c(B))` is
  `(∑_s c_s ∂/∂B_s) f` (`flowSub_coeff_one`). For `E^{row}_{ij}` the substituted matrix is
  `(1 + t E_ji) B` (`flowSub_row_matrix`), and `det(1 + t E_ji) = 1`,
  `adj(1 + t E_ji) = 1 - t E_ji` (`adjugate_transvection`). Hence
  `E^{row}_{ij} det B = 0` and `E^{row}_{ij} adj(B)_{kl} = -δ_{il} adj(B)_{kj}` (`Erow_det`,
  `Erow_adj`), and likewise for the columns (`Ecol_det`, `Ecol_adj`). So the operators preserve
  every `F_k` (`Erow_mem_Fk`, `Ecol_mem_Fk`) and the colon ideal
  `X_k = {h : det(B) h ∈ F_{k+2}}` (`deriv_colon`).
* **Weights.** `ℂ[B]` is graded by the weights `(a, b) ∈ ℕⁿ × ℕⁿ` of the diagonal torus, `B_ij`
  having weight `(e_i, e_j)` (`wt`). The weight spaces are finite-dimensional
  (`finiteDimensional_weight`). The determinant of a matrix `(B_{ρ(a) τ(b)})` is a weight vector
  (`det_of_X_isWH`), so `det B` and the entries of `adj(B)` are weight vectors (`det_isWH`,
  `adj_isWH`) and `F_k` is homogeneous (`Fk_homogeneous`). For `i < j` the raising operators
  `E^{row}_{ij}`, `E^{col}_{ij}` map weight `(a, b)` to `(a + e_i - e_j, b)`, resp.
  `(a, b + e_i - e_j)` (`Erow_isWH`, `Ecol_isWH`), and decrease
  `μ(a, b) = ∑_k k (a_k + b_k)` (`μ_shiftRow`, `μ_shiftCol`).
* **Fischer inner product.** `⟪f, g⟫ = ∑_m m! conj(f_m) g_m` (`Fischer.fis`), with
  `E^{row}_{ij}` adjoint to `E^{row}_{ji}` (`fis_Erow`) and likewise for the columns
  (`fis_Ecol`).
* **Highest weight vectors.** If the raising operators vanish on `z`, then `z(M)` is unchanged by
  adding a multiple of an earlier row to a later row, or of an earlier column to a later column
  (`aeval_rowop`, `aeval_colop`, `inv_aeval`), and so are the leading principal minors `Δ_m`
  (`lmin_rowop`, `lmin_colop`). Gaussian elimination by these operations over the field of
  fractions (`elim`, `elim_diag`) brings the generic matrix to a diagonal matrix `diag(d)` with
  `Δ_m = ∏_{i < m} d_i`. On a diagonal matrix a weight vector of row weight `a` is
  `c ∏_i d_i^{a_i}` (`aeval_diagM`). This gives
  `z ∏_{i < n} Δ_i^{a_i} = c ∏_{i < n} Δ_{i+1}^{a_i}` (`hwv_identity`). The same invariance at
  the matrix that is the identity except for the block `[[t, 1], [1, 0]]` in rows and columns
  `i, i + 1` gives `a_{i+1} ≤ a_i` when `c ≠ 0` (`hwv_dominant`). Hence
  `z = c ∏_{i < n} Δ_{i+1}^{a_i - a_{i+1}}` with `a_n = 0` (`hwv_form`).
* **Order bound.** The substitution `B ↦ diag(1, …, 1, t, t)` (`n - 2` ones, `psi`) maps
  `Δ_m ↦ 1` for `m ≤ n - 2`, `Δ_{n-1} ↦ t`, `det B ↦ t²` and `F_m` into `(t^m)` (`psi_Fk`). So
  `det(B) z ∈ F_{k+2}` gives `c = 0` or `(a_{n-2} - a_{n-1}) + 2 a_{n-1} ≥ k`, and then
  `z ∈ 𝔭^{a_{n-2} - a_{n-1}} det(B)^{a_{n-1}} ⊆ F_k`, since `Δ_{n-1} = adj(B)_{n-1, n-1} ∈ 𝔭`
  (`lead_pred_mem`, `hwv_mem`). For `n = 2` the substitution is `B ↦ diag(t, t)` and `𝔭` is the
  ideal of all entries; the same lemmas apply.
* **Induction on `μ`** (`weight_induction`). Let `f` have weight `w` with `det(B) f ∈ F_{k+2}`.
  Write `f = y + z` with `y ∈ F_k ∩ R_w` and `z` orthogonal to `F_k ∩ R_w` (`orth_decomp`). For a
  raising operator `E` with adjoint `E'`, `E z ∈ X_k` has smaller `μ`, so `E z ∈ F_k` by
  induction, `E' E z ∈ F_k ∩ R_w`, and `⟪E z, E z⟫ = ⟪z, E' E z⟫ = 0` (`raise_eq_zero`). So `z`
  is a highest weight vector, `z ∈ F_k` by `hwv_mem`, `⟪z, z⟫ = 0`, and `f = y ∈ F_k`.
* **Conclusion** (`detColonN`). For arbitrary `h` with `det(B) h ∈ F_{k+2}`, each weighted
  homogeneous component of `h` lies in `F_k` by the induction (`det_comp_mem`), so `h ∈ F_k`
  (`mem_Fk_of_comp`).

Library inputs: `Geo.BRing`, `Geo.Bgen`, `UnionCorr.minorIdeal`, `UnionCorr.FkTerm`,
`UnionCorr.Fk`, `UnionCorr.DetColon`, `UnionCorr.YnClass.Fk_mul`, and from `FischerProduct.lean`
the Fischer inner product (`Fischer.fis` and its lemmas) and the lemmas
`Fischer.deriv_mem_span`, `deriv_mem_pow`, `deriv_mem_mul_span`, `deriv_mem_iSup` on derivations
and ideals. Everything else is Mathlib.
-/

open MvPolynomial Geo UnionCorr ComplexConjugate

namespace UnionCorr

namespace DetColonNProof

noncomputable section

set_option linter.unusedSectionVars false

open UnionCorr.Fischer (fis fis_X_mul fis_sum_left fis_sum_right fis_pderiv_left
  fis_conj_symm fis_definite fisCore deriv_mem_span deriv_mem_pow deriv_mem_mul_span
  deriv_mem_iSup)

variable {n : ℕ}

/-! ## The operators `E^{row}_{ij}` and `E^{col}_{ij}` -/

/-- The derivation `∑_s c_s ∂/∂B_s` of `ℂ[B]`. -/
def vf (c : Fin n × Fin n → BRing n) : Derivation ℂ (BRing n) (BRing n) := ∑ s, c s • pderiv s

/-- `(∑_s c_s ∂/∂B_s) f = ∑_s c_s ∂f/∂B_s`, by `map_sum` for `Derivation.coeFnAddMonoidHom`. -/
theorem vf_apply (c : Fin n × Fin n → BRing n) (f : BRing n) :
    vf c f = ∑ s, c s * pderiv s f := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := BRing n)
    (M := BRing n)) (fun s => c s • pderiv s) Finset.univ) f
  simp only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.coe_smul,
    Pi.smul_apply, smul_eq_mul] at h
  exact h

/-- The coefficients `B_il` at `∂/∂B_jl` of `E^{row}_{ij}`. -/
def rowField (i j : Fin n) : Fin n × Fin n → BRing n :=
  fun s => if s.1 = j then X (i, s.2) else 0

/-- The coefficients `B_li` at `∂/∂B_lj` of `E^{col}_{ij}`. -/
def colField (i j : Fin n) : Fin n × Fin n → BRing n :=
  fun s => if s.2 = j then X (s.1, i) else 0

/-- The row operator `E^{row}_{ij} = ∑_l B_il ∂/∂B_jl`, the derivative at `t = 0` of the
substitution that adds `t` times row `i` to row `j`. -/
def Erow (i j : Fin n) : Derivation ℂ (BRing n) (BRing n) := vf (rowField i j)

/-- The column operator `E^{col}_{ij} = ∑_l B_li ∂/∂B_lj`, the derivative at `t = 0` of the
substitution that adds `t` times column `i` to column `j`. -/
def Ecol (i j : Fin n) : Derivation ℂ (BRing n) (BRing n) := vf (colField i j)

/-- `E^{row}_{ij} f = ∑_l B_il ∂f/∂B_jl`, by `vf_apply`. -/
theorem Erow_apply (i j : Fin n) (f : BRing n) :
    Erow i j f = ∑ l, X (i, l) * pderiv (j, l) f := by
  rw [Erow, vf_apply, Fintype.sum_prod_type, Fintype.sum_eq_single j]
  · simp [rowField]
  · intro x hx
    simp [rowField, hx]

/-- `E^{col}_{ij} f = ∑_l B_li ∂f/∂B_lj`, by `vf_apply`. -/
theorem Ecol_apply (i j : Fin n) (f : BRing n) :
    Ecol i j f = ∑ l, X (l, i) * pderiv (l, j) f := by
  rw [Ecol, vf_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [colField, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- `⟪E^{row}_{ij} f, g⟫ = ⟪f, E^{row}_{ji} g⟫` for the Fischer inner product, by
`Fischer.fis_X_mul` and `Fischer.fis_pderiv_left`. -/
theorem fis_Erow (i j : Fin n) (f g : BRing n) : fis (Erow i j f) g = fis f (Erow j i g) := by
  rw [Erow_apply, Erow_apply, fis_sum_left, fis_sum_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fis_X_mul, fis_pderiv_left]

/-- `⟪E^{col}_{ij} f, g⟫ = ⟪f, E^{col}_{ji} g⟫` for the Fischer inner product, by
`Fischer.fis_X_mul` and `Fischer.fis_pderiv_left`. -/
theorem fis_Ecol (i j : Fin n) (f g : BRing n) : fis (Ecol i j f) g = fis f (Ecol j i g) := by
  rw [Ecol_apply, Ecol_apply, fis_sum_left, fis_sum_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fis_X_mul, fis_pderiv_left]

/-! ## The chain rule -/

section Chain

variable {K : Type*} [CommRing K] [Algebra ℂ K]

/-- `(f ∘ g)(t) = f(g(t))` for a polynomial map `g : K → K^{n×n}` (induction on `f`). -/
theorem eval_aeval (g : Fin n × Fin n → Polynomial K) (t : K) (f : BRing n) :
    Polynomial.eval t (aeval g f) = aeval (fun r => Polynomial.eval t (g r)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, Polynomial.algebraMap_apply, Polynomial.eval_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp, aeval_X, aeval_X]

/-- The chain rule `d/dt f(g(t)) = ∑_s (∂f/∂B_s)(g(t)) g_s'(t)` (induction on `f`,
`Polynomial.derivative_mul`, `Derivation.leibniz`). -/
theorem derivative_aeval (g : Fin n × Fin n → Polynomial K) (f : BRing n) :
    Polynomial.derivative (aeval g f) =
      ∑ s, aeval g (pderiv s f) * Polynomial.derivative (g s) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, Polynomial.algebraMap_apply, Polynomial.derivative_C]
    simp
  | add p q hp hq =>
    rw [map_add, Polynomial.derivative_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_add, map_add, add_mul]
  | mul_X p s hp =>
    rw [map_mul, aeval_X, Polynomial.derivative_mul, hp, Finset.sum_mul]
    have h : ∀ r, aeval g (pderiv r (p * X s)) * Polynomial.derivative (g r) =
        aeval g (pderiv r p) * Polynomial.derivative (g r) * g s +
          (if r = s then aeval g p * Polynomial.derivative (g s) else 0) := by
      intro r
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        aeval_X]
      by_cases hrs : r = s
      · subst hrs
        simp only [Pi.single_eq_same, map_one, if_true]
        ring
      · simp only [Pi.single_apply, Ne.symm hrs, hrs, if_false, map_zero]
        ring
    rw [Finset.sum_congr rfl fun r _ => h r, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp

end Chain

/-! ## The operators on `det B` and on the entries of `adj(B)` -/

/-- The substitution `B ↦ B + t c(B)` of `ℂ[B]` into `ℂ[B][t]`. -/
def flowSub (c : Fin n × Fin n → BRing n) : BRing n →ₐ[ℂ] Polynomial (BRing n) :=
  aeval fun r => Polynomial.C (X r) + Polynomial.X * Polynomial.C (c r)

/-- The coefficient of `t` of `f(B + t c(B))` is `(∑_s c_s ∂/∂B_s) f`: by the chain rule
`derivative_aeval` at `t = 0` (`Polynomial.coeff_derivative`, `eval_aeval`,
`MvPolynomial.aeval_X_left_apply`). -/
theorem flowSub_coeff_one (c : Fin n × Fin n → BRing n) (f : BRing n) :
    (flowSub c f).coeff 1 = vf c f := by
  have h1 : (flowSub c f).coeff 1 = (Polynomial.derivative (flowSub c f)).eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  rw [h1, flowSub, derivative_aeval, Polynomial.eval_finsetSum, vf_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Polynomial.eval_mul, eval_aeval]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
    Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, mul_zero, add_zero,
    Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, zero_mul,
    aeval_X_left_apply]
  ring

/-- The adjugate of a transvection: `adj(1 + c E_ij) = 1 - c E_ij` for `i ≠ j`
(`Matrix.mul_adjugate`, `Matrix.det_transvection_of_ne`,
`Matrix.transvection_mul_transvection_same`). -/
theorem adjugate_transvection {R : Type*} [CommRing R] {i j : Fin n} (h : i ≠ j) (c : R) :
    (Matrix.transvection i j c).adjugate = Matrix.transvection i j (-c) := by
  have h1 : Matrix.transvection i j (-c) * Matrix.transvection i j c = 1 := by
    rw [Matrix.transvection_mul_transvection_same _ _ h, neg_add_cancel,
      Matrix.transvection_zero]
  calc (Matrix.transvection i j c).adjugate
      = (Matrix.transvection i j (-c) * Matrix.transvection i j c) *
          (Matrix.transvection i j c).adjugate := by rw [h1, one_mul]
    _ = Matrix.transvection i j (-c) := by
        rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.det_transvection_of_ne _ _ h, one_smul,
          Matrix.mul_one]

/-- The matrix of the substitution `B ↦ B + t c(B)` of `E^{row}_{ij}` is
`(1 + t E_ji) B`: row `j` becomes row `j` plus `t` times row `i`
(`Matrix.transvection_mul_apply_same`, `Matrix.transvection_mul_apply_of_ne`). -/
theorem flowSub_row_matrix (i j : Fin n) :
    (flowSub (rowField i j)).toRingHom.mapMatrix (Bgen n) =
      Matrix.transvection j i Polynomial.X *
        (Polynomial.C : BRing n →+* Polynomial (BRing n)).mapMatrix (Bgen n) := by
  refine Matrix.ext fun a b => ?_
  by_cases ha : a = j
  · subst ha
    rw [Matrix.transvection_mul_apply_same]
    simp [flowSub, rowField, Bgen, aeval_X]
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ ha]
    simp [flowSub, rowField, Bgen, aeval_X, ha]

/-- The matrix of the substitution `B ↦ B + t c(B)` of `E^{col}_{ij}` is
`B (1 + t E_ij)`: column `j` becomes column `j` plus `t` times column `i`
(`Matrix.mul_transvection_apply_same`, `Matrix.mul_transvection_apply_of_ne`). -/
theorem flowSub_col_matrix (i j : Fin n) :
    (flowSub (colField i j)).toRingHom.mapMatrix (Bgen n) =
      (Polynomial.C : BRing n →+* Polynomial (BRing n)).mapMatrix (Bgen n) *
        Matrix.transvection i j Polynomial.X := by
  refine Matrix.ext fun a b => ?_
  by_cases hb : b = j
  · subst hb
    rw [Matrix.mul_transvection_apply_same]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, flowSub, colField, Bgen, aeval_X, if_true]
  · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hb]
    simp [flowSub, colField, Bgen, aeval_X, hb]

/-- `E^{row}_{ij} det B = 0` for `i ≠ j`: the substitution of `E^{row}_{ij}` maps `det B` to
`det(1 + t E_ji) det B = det B` (`flowSub_coeff_one`, `flowSub_row_matrix`, `RingHom.map_det`,
`Matrix.det_transvection_of_ne`), whose coefficient of `t` is `0`. -/
theorem Erow_det (i j : Fin n) (hij : i ≠ j) : Erow i j (Bgen n).det = 0 := by
  rw [Erow, ← flowSub_coeff_one]
  have h := RingHom.map_det (flowSub (rowField i j)).toRingHom (Bgen n)
  rw [flowSub_row_matrix, Matrix.det_mul, Matrix.det_transvection_of_ne _ _ hij.symm, one_mul,
    ← RingHom.map_det] at h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [h, Polynomial.coeff_C]
  simp

/-- `E^{col}_{ij} det B = 0` for `i ≠ j`: the substitution of `E^{col}_{ij}` maps `det B` to
`det B det(1 + t E_ij) = det B` (`flowSub_coeff_one`, `flowSub_col_matrix`, `RingHom.map_det`,
`Matrix.det_transvection_of_ne`). -/
theorem Ecol_det (i j : Fin n) (hij : i ≠ j) : Ecol i j (Bgen n).det = 0 := by
  rw [Ecol, ← flowSub_coeff_one]
  have h := RingHom.map_det (flowSub (colField i j)).toRingHom (Bgen n)
  rw [flowSub_col_matrix, Matrix.det_mul, Matrix.det_transvection_of_ne _ _ hij, mul_one,
    ← RingHom.map_det] at h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [h, Polynomial.coeff_C]
  simp

/-- `E^{row}_{ij} adj(B)_{kl} = -δ_{il} adj(B)_{kj}` for `i ≠ j`: the substitution of
`E^{row}_{ij}` maps `adj(B)` to `adj((1 + t E_ji) B) = adj(B) (1 - t E_ji)`
(`flowSub_coeff_one`, `flowSub_row_matrix`, `RingHom.map_adjugate`,
`Matrix.adjugate_mul_distrib`, `adjugate_transvection`). -/
theorem Erow_adj (i j : Fin n) (hij : i ≠ j) (k l : Fin n) :
    Erow i j ((Bgen n).adjugate k l) = if l = i then -(Bgen n).adjugate k j else 0 := by
  rw [Erow, ← flowSub_coeff_one]
  have h := congrFun (congrFun
    (RingHom.map_adjugate (flowSub (rowField i j)).toRingHom (Bgen n)) k) l
  rw [flowSub_row_matrix, Matrix.adjugate_mul_distrib, adjugate_transvection hij.symm,
    ← RingHom.map_adjugate] at h
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe] at h
  rw [h]
  by_cases hl : l = i
  · subst hl
    rw [Matrix.mul_transvection_apply_same, if_pos rfl]
    simp
  · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hl, if_neg hl]
    simp

/-- `E^{col}_{ij} adj(B)_{kl} = -δ_{ki} adj(B)_{jl}` for `i ≠ j`: the substitution of
`E^{col}_{ij}` maps `adj(B)` to `adj(B (1 + t E_ij)) = (1 - t E_ij) adj(B)`
(`flowSub_coeff_one`, `flowSub_col_matrix`, `RingHom.map_adjugate`,
`Matrix.adjugate_mul_distrib`, `adjugate_transvection`). -/
theorem Ecol_adj (i j : Fin n) (hij : i ≠ j) (k l : Fin n) :
    Ecol i j ((Bgen n).adjugate k l) = if k = i then -(Bgen n).adjugate j l else 0 := by
  rw [Ecol, ← flowSub_coeff_one]
  have h := congrFun (congrFun
    (RingHom.map_adjugate (flowSub (colField i j)).toRingHom (Bgen n)) k) l
  rw [flowSub_col_matrix, Matrix.adjugate_mul_distrib, adjugate_transvection hij,
    ← RingHom.map_adjugate] at h
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe] at h
  rw [h]
  by_cases hk : k = i
  · subst hk
    rw [Matrix.transvection_mul_apply_same, if_pos rfl]
    simp
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hk, if_neg hk]
    simp

/-! ## Derivations that preserve the ideals `F_k` -/

/-- A derivation of `ℂ[B]` that maps the entries of `adj(B)` into `𝔭` and vanishes on `det B`
preserves every `F_k` (`Fischer.deriv_mem_span`, `Fischer.deriv_mem_pow`,
`Fischer.deriv_mem_mul_span`, `Fischer.deriv_mem_iSup`,
`Derivation.leibniz_pow`). -/
theorem deriv_mem_Fk (D : Derivation ℂ (BRing n) (BRing n))
    (hp : ∀ k l : Fin n, D ((Bgen n).adjugate k l) ∈ minorIdeal n) (hd : D (Bgen n).det = 0)
    (j : ℕ) : ∀ x ∈ Fk n j, D x ∈ Fk n j := by
  have hI : ∀ x ∈ minorIdeal n, D x ∈ minorIdeal n := by
    refine deriv_mem_span D _ ?_
    rintro _ ⟨kl, rfl⟩
    exact hp kl.1 kl.2
  refine deriv_mem_iSup D (FkTerm n j) fun e => ?_
  refine deriv_mem_mul_span D _ (deriv_mem_pow D _ hI _) _ ?_
  rw [Derivation.leibniz_pow, hd, smul_zero, smul_zero]

/-- The entries of `adj(B)` lie in `𝔭`. -/
theorem adj_mem_minorIdeal (k l : Fin n) : (Bgen n).adjugate k l ∈ minorIdeal n :=
  Ideal.subset_span ⟨(k, l), rfl⟩

/-- `E^{row}_{ij}` preserves `F_m` for `i ≠ j` (`deriv_mem_Fk`, `Erow_adj`, `Erow_det`). -/
theorem Erow_mem_Fk (i j : Fin n) (hij : i ≠ j) (m : ℕ) :
    ∀ x ∈ Fk n m, Erow i j x ∈ Fk n m := by
  refine deriv_mem_Fk _ (fun k l => ?_) (Erow_det i j hij) m
  rw [Erow_adj i j hij k l]
  split_ifs
  · exact neg_mem (adj_mem_minorIdeal _ _)
  · exact zero_mem _

/-- `E^{col}_{ij}` preserves `F_m` for `i ≠ j` (`deriv_mem_Fk`, `Ecol_adj`, `Ecol_det`). -/
theorem Ecol_mem_Fk (i j : Fin n) (hij : i ≠ j) (m : ℕ) :
    ∀ x ∈ Fk n m, Ecol i j x ∈ Fk n m := by
  refine deriv_mem_Fk _ (fun k l => ?_) (Ecol_det i j hij) m
  rw [Ecol_adj i j hij k l]
  split_ifs
  · exact neg_mem (adj_mem_minorIdeal _ _)
  · exact zero_mem _

/-- If `det(B) h ∈ F_m` then `det(B) · D h ∈ F_m`, for a derivation `D` that preserves `F_m` and
vanishes on `det B` (`Derivation.leibniz`). -/
theorem deriv_colon (D : Derivation ℂ (BRing n) (BRing n)) (hd : D (Bgen n).det = 0) (m : ℕ)
    (hF : ∀ x ∈ Fk n m, D x ∈ Fk n m) (h : BRing n) (hh : (Bgen n).det * h ∈ Fk n m) :
    (Bgen n).det * D h ∈ Fk n m := by
  have := hF _ hh
  rwa [Derivation.leibniz, hd, smul_zero, add_zero, smul_eq_mul] at this

/-! ## Invariance under row and column operations -/

section Flow

variable {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]

/-- If `vf c` vanishes on `f` and the coefficients `c` are constant along the substitution
`B ↦ B + t c(B)`, then `f(M + t c(M)) = f(M)`. Proof: `t ↦ f(M + t c(M))` has derivative
`(vf c f)(M + t c(M)) = 0` (`derivative_aeval`), hence is constant
(`Polynomial.eq_C_of_derivative_eq_zero`), and `eval_aeval` evaluates it at `t` and at `0`. -/
theorem aeval_flow (c : Fin n × Fin n → BRing n) (f : BRing n) (hf : vf c f = 0)
    (M : Fin n × Fin n → K)
    (hc : ∀ s, aeval (fun r => Polynomial.C (M r) + Polynomial.X * Polynomial.C (aeval M (c r)))
      (c s) = Polynomial.C (aeval M (c s))) (t : K) :
    aeval (fun r => M r + t * aeval M (c r)) f = aeval M f := by
  set g : Fin n × Fin n → Polynomial K :=
    fun r => Polynomial.C (M r) + Polynomial.X * Polynomial.C (aeval M (c r)) with hg
  have hd : Polynomial.derivative (aeval g f) = 0 := by
    rw [derivative_aeval]
    have h1 : ∀ s, aeval g (pderiv s f) * Polynomial.derivative (g s) =
        aeval g (c s * pderiv s f) := by
      intro s
      rw [hg]
      simp only [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
        Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, mul_zero, add_zero]
      rw [map_mul, ← hg, hc s, mul_comm]
    rw [Finset.sum_congr rfl fun s _ => h1 s, ← map_sum, ← vf_apply, hf, map_zero]
  have hP := Polynomial.eq_C_of_derivative_eq_zero hd
  have e1 := eval_aeval g t f
  have e0 := eval_aeval g 0 f
  rw [hP, Polynomial.eval_C] at e1 e0
  have e4 := e1.symm.trans e0
  have e2 : (fun r => Polynomial.eval t (g r)) = fun r => M r + t * aeval M (c r) := by
    funext r
    show Polynomial.eval t (Polynomial.C (M r) + Polynomial.X * Polynomial.C (aeval M (c r))) = _
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  have e3 : (fun r => Polynomial.eval 0 (g r)) = M := by
    funext r
    show Polynomial.eval 0 (Polynomial.C (M r) + Polynomial.X * Polynomial.C (aeval M (c r))) = _
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      zero_mul, add_zero]
  rw [e2, e3] at e4
  exact e4

/-- Add `t` times row `i` to row `j` of the matrix `M`. -/
def rowop (i j : Fin n) (t : K) (M : Fin n × Fin n → K) : Fin n × Fin n → K :=
  fun r => M r + if r.1 = j then t * M (i, r.2) else 0

/-- Add `t` times column `i` to column `j` of the matrix `M`. -/
def colop (i j : Fin n) (t : K) (M : Fin n × Fin n → K) : Fin n × Fin n → K :=
  fun r => M r + if r.2 = j then t * M (r.1, i) else 0

/-- If `E^{row}_{ij} f = 0` with `i ≠ j`, then `f` is unchanged by adding `t` times row `i` to
row `j` (`aeval_flow`; row `i` does not change along the substitution). -/
theorem aeval_rowop (i j : Fin n) (hij : i ≠ j) (f : BRing n) (hf : Erow i j f = 0)
    (M : Fin n × Fin n → K) (t : K) : aeval (rowop i j t M) f = aeval M f := by
  have e : rowop i j t M = fun r => M r + t * aeval M (rowField i j r) := by
    funext r
    simp only [rowop, rowField]
    split_ifs <;> simp
  rw [e]
  refine aeval_flow (rowField i j) f hf M ?_ t
  intro s
  simp only [rowField]
  split_ifs with hs
  · simp [hij]
  · simp

/-- If `E^{col}_{ij} f = 0` with `i ≠ j`, then `f` is unchanged by adding `t` times column `i`
to column `j` (`aeval_flow`; column `i` does not change along the substitution). -/
theorem aeval_colop (i j : Fin n) (hij : i ≠ j) (f : BRing n) (hf : Ecol i j f = 0)
    (M : Fin n × Fin n → K) (t : K) : aeval (colop i j t M) f = aeval M f := by
  have e : colop i j t M = fun r => M r + t * aeval M (colField i j r) := by
    funext r
    simp only [colop, colField]
    split_ifs <;> simp
  rw [e]
  refine aeval_flow (colField i j) f hf M ?_ t
  intro s
  simp only [colField]
  split_ifs with hs
  · simp [hij]
  · simp

end Flow

/-! ## Torus weights -/

/-- The weights of the diagonal torus of `GL_n × GL_n` acting on `ℂ[B]`: pairs (row weight,
column weight). -/
abbrev WtM (n : ℕ) := (Fin n → ℕ) × (Fin n → ℕ)

/-- The weight `(e_i, e_j)` of the variable `B_ij`. -/
def wt (s : Fin n × Fin n) : WtM n := (Pi.single s.1 1, Pi.single s.2 1)

/-- The row weight of a monomial is the vector of its row degrees (`Finsupp.weight_apply`). -/
theorem weight_fst (d : Fin n × Fin n →₀ ℕ) (k : Fin n) :
    (Finsupp.weight wt d).1 k = ∑ l, d (k, l) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype d (fun i c => c • wt i) (by simp)]
  rw [Prod.fst_sum, Finset.sum_apply, Fintype.sum_prod_type, Fintype.sum_eq_single k]
  · simp [wt]
  · intro x hx
    simp [wt, Ne.symm hx]

/-- There are finitely many monomials of a given weight: their total degree is fixed
(`weight_fst`, `Finsupp.finite_of_nat_weight_eq`). -/
theorem finite_weight (w : WtM n) :
    {d : Fin n × Fin n →₀ ℕ | Finsupp.weight wt d = w}.Finite := by
  refine (Finsupp.finite_of_nat_weight_eq (fun _ => 1) (fun _ => one_ne_zero)
    (∑ k, w.1 k)).subset ?_
  intro d hd
  change Finsupp.weight wt d = w at hd
  change Finsupp.weight (fun _ => 1) d = ∑ k, w.1 k
  rw [← hd]
  simp only [weight_fst]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype d (fun i c => c • (1 : ℕ)) (by simp),
    Fintype.sum_prod_type]
  simp

/-- Each weight space of `ℂ[B]` is finite-dimensional (`finite_weight`,
`MvPolynomial.basisRestrictSupport`). -/
instance finiteDimensional_weight (w : WtM n) :
    FiniteDimensional ℂ (weightedHomogeneousSubmodule ℂ (wt (n := n)) w) := by
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  have := (finite_weight w).to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport ℂ {d | Finsupp.weight wt d = w})

/-- `B_s` has weight `wt s`. -/
theorem isWH_X (s : Fin n × Fin n) : IsWeightedHomogeneous wt (X s : BRing n) (wt s) :=
  isWeightedHomogeneous_X ℂ wt s

/-- For maps `ρ, τ : Fin m → Fin n`, the determinant of the `m × m` matrix `(B_{ρ(a) τ(b)})` has
weight `(∑_a e_{ρ(a)}, ∑_b e_{τ(b)})`: each term `sign(σ) ∏_a B_{ρ(σ a) τ(a)}` of the Leibniz
formula (`Matrix.det_apply`) has this weight (`IsWeightedHomogeneous.prod`, `Equiv.sum_comp`). -/
theorem det_of_X_isWH {m : ℕ} (ρ τ : Fin m → Fin n) :
    IsWeightedHomogeneous wt (Matrix.of fun a b => (X (ρ a, τ b) : BRing n)).det
      (∑ a, Pi.single (ρ a) 1, ∑ a, Pi.single (τ a) 1) := by
  rw [Matrix.det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  have hp : IsWeightedHomogeneous wt (∏ a, (Matrix.of fun a b => (X (ρ a, τ b) : BRing n)) (σ a) a)
      (∑ a, wt (ρ (σ a), τ a)) :=
    IsWeightedHomogeneous.prod _ _ _ fun a _ => isWH_X _
  have hw : (∑ a, wt (ρ (σ a), τ a) : WtM n) =
      (∑ a, Pi.single (ρ a) 1, ∑ a, Pi.single (τ a) 1) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      exact Equiv.sum_comp σ (fun a => (Pi.single (ρ a) 1 : Fin n → ℕ))
    · rw [Prod.snd_sum]
      rfl
  rw [hw] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]
    exact hp
  · rw [h, Units.neg_smul, one_smul]
    exact hp.neg

/-- `det B` has weight `((1, …, 1), (1, …, 1))`, written `(∑_a e_a, ∑_a e_a)`
(`det_of_X_isWH`). -/
theorem det_isWH : IsWeightedHomogeneous wt (Bgen n).det
    (∑ a, Pi.single a 1, ∑ a, Pi.single a 1) :=
  det_of_X_isWH id id

/-- Each entry of `adj(B)` is a weight vector: it is `±` the determinant of a submatrix of `B`
(`Matrix.adjugate_fin_succ_eq_det_submatrix`, `det_of_X_isWH`). -/
theorem adj_isWH (k l : Fin n) : ∃ w, IsWeightedHomogeneous wt ((Bgen n).adjugate k l) w := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by have := k.pos; omega⟩
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact ⟨_, ((isWeightedHomogeneous_one ℂ wt).neg.pow _).mul
    (det_of_X_isWH l.succAbove k.succAbove)⟩

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Powers of a homogeneous ideal are homogeneous (`Ideal.IsHomogeneous.mul`). -/
theorem isHomogeneous_pow {I : Ideal (BRing n)}
    (hI : I.IsHomogeneous (weightedHomogeneousSubmodule ℂ wt)) (c : ℕ) :
    (I ^ c).IsHomogeneous (weightedHomogeneousSubmodule ℂ wt) := by
  induction c with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Ideal.IsHomogeneous.top _
  | succ c ih =>
    rw [pow_succ]
    exact ih.mul hI

/-- `𝔭` is homogeneous (`Ideal.homogeneous_span`, `adj_isWH`). -/
theorem minorIdeal_homogeneous :
    (minorIdeal n).IsHomogeneous (weightedHomogeneousSubmodule ℂ wt) := by
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨kl, rfl⟩
  obtain ⟨w, hw⟩ := adj_isWH kl.1 kl.2
  exact ⟨w, hw⟩

/-- `F_k` is homogeneous for the torus weights (`Ideal.IsHomogeneous.iSup`,
`minorIdeal_homogeneous`, `isHomogeneous_pow`, `det_isWH`). -/
theorem Fk_homogeneous (m : ℕ) :
    (Fk n m).IsHomogeneous (weightedHomogeneousSubmodule ℂ wt) := by
  refine Ideal.IsHomogeneous.iSup fun e => ?_
  refine (isHomogeneous_pow minorIdeal_homogeneous _).mul (Ideal.homogeneous_span _ _ ?_)
  rintro _ rfl
  exact ⟨_, det_isWH.pow e⟩

/-- The weighted homogeneous components of an element of `F_k` lie in `F_k`
(`weightedHomogeneousComponent_mem_of_mem`, `Fk_homogeneous`). -/
theorem comp_mem_Fk {m : ℕ} {f : BRing n} (hf : f ∈ Fk n m) (w : WtM n) :
    weightedHomogeneousComponent wt w f ∈ Fk n m :=
  weightedHomogeneousComponent_mem_of_mem ℂ wt (Fk_homogeneous m) hf w

/-- If all weighted homogeneous components of `f` lie in `F_k`, then `f ∈ F_k`
(`mem_iff_weightedHomogeneousComponent_mem`, `Fk_homogeneous`). -/
theorem mem_Fk_of_comp {m : ℕ} {f : BRing n}
    (hf : ∀ w : WtM n, weightedHomogeneousComponent wt w f ∈ Fk n m) : f ∈ Fk n m :=
  (mem_iff_weightedHomogeneousComponent_mem ℂ wt (Fk_homogeneous m) f).mpr hf

/-- For `p` of weight `u`, the component of weight `u + w` of `p q` is `p` times the component of
weight `w` of `q` (`coeff_mul`, `coeff_weightedHomogeneousComponent`, cancellation in
`ℕⁿ × ℕⁿ`). -/
theorem comp_mul_of_isWH {p : BRing n} {u : WtM n} (hp : IsWeightedHomogeneous wt p u)
    (q : BRing n) (w : WtM n) :
    weightedHomogeneousComponent wt (u + w) (p * q) =
      p * weightedHomogeneousComponent wt w q := by
  classical
  ext m
  rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hm
  · refine Finset.sum_congr rfl fun ab hab => ?_
    rw [coeff_weightedHomogeneousComponent]
    by_cases ha : coeff ab.1 p = 0
    · rw [ha, zero_mul, zero_mul]
    · have h1 := hp ha
      have h2 : Finsupp.weight wt ab.1 + Finsupp.weight wt ab.2 = u + w := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hab, hm]
      rw [h1] at h2
      rw [if_pos (add_left_cancel h2)]
  · refine (Finset.sum_eq_zero fun ab hab => ?_).symm
    rw [coeff_weightedHomogeneousComponent]
    by_cases ha : coeff ab.1 p = 0
    · rw [ha, zero_mul]
    · have h1 := hp ha
      rw [if_neg, mul_zero]
      intro hb
      apply hm
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hab, map_add, h1, hb]

/-- If `det(B) f ∈ F_m`, then `det(B)` times each weighted homogeneous component of `f` lies in
`F_m` (`comp_mul_of_isWH`, `det_isWH`, `comp_mem_Fk`). -/
theorem det_comp_mem {m : ℕ} {f : BRing n} (hf : (Bgen n).det * f ∈ Fk n m) (w : WtM n) :
    (Bgen n).det * weightedHomogeneousComponent wt w f ∈ Fk n m := by
  rw [← comp_mul_of_isWH det_isWH]
  exact comp_mem_Fk hf _

/-- If `f` has weight `w` and `w'' + wt s = w + wt s'`, then `B_{s'} ∂f/∂B_s` has weight `w''`
(`coeff_X_mul'`, `coeff_pderiv`, `Finsupp.weight_single`). -/
theorem isWH_X_mul_pderiv {f : BRing n} {w w'' : WtM n} (hf : IsWeightedHomogeneous wt f w)
    (s s' : Fin n × Fin n) (h : w'' + wt s = w + wt s') :
    IsWeightedHomogeneous wt (X s' * pderiv s f) w'' := by
  classical
  intro m hm
  rw [coeff_X_mul'] at hm
  split_ifs at hm with hs
  · rw [coeff_pderiv] at hm
    have h1 := hf (left_ne_zero_of_mul hm)
    have hle : Finsupp.single s' 1 ≤ m := Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs))
    obtain ⟨n', rfl⟩ : ∃ n', m = n' + Finsupp.single s' 1 :=
      ⟨m - Finsupp.single s' 1, (tsub_add_cancel_of_le hle).symm⟩
    rw [add_tsub_cancel_right] at h1
    apply add_right_cancel (b := wt s)
    rw [h, ← h1, map_add, map_add, Finsupp.weight_single, Finsupp.weight_single, one_smul,
      one_smul]
    abel
  · exact absurd rfl hm

/-- If `f` has weight `w` and no monomial of `f` contains row `s.1` (`w.1 s.1 = 0`), then
`∂f/∂B_s = 0` (`coeff_pderiv`). -/
theorem pderiv_eq_zero_of_isWH {f : BRing n} {w : WtM n} (hf : IsWeightedHomogeneous wt f w)
    (s : Fin n × Fin n) (h0 : w.1 s.1 = 0) : pderiv s f = 0 := by
  ext m
  rw [coeff_pderiv, coeff_zero]
  by_contra hm
  have h1 := hf (left_ne_zero_of_mul hm)
  have h2 := congrArg (fun v : WtM n => v.1 s.1) h1
  simp only [map_add, Finsupp.weight_single, one_smul, Prod.fst_add, Pi.add_apply, wt,
    Pi.single_eq_same] at h2
  omega

/-- If `f` has weight `w` and no monomial of `f` contains column `s.2` (`w.2 s.2 = 0`), then
`∂f/∂B_s = 0` (`coeff_pderiv`). -/
theorem pderiv_eq_zero_of_isWH' {f : BRing n} {w : WtM n} (hf : IsWeightedHomogeneous wt f w)
    (s : Fin n × Fin n) (h0 : w.2 s.2 = 0) : pderiv s f = 0 := by
  ext m
  rw [coeff_pderiv, coeff_zero]
  by_contra hm
  have h1 := hf (left_ne_zero_of_mul hm)
  have h2 := congrArg (fun v : WtM n => v.2 s.2) h1
  simp only [map_add, Finsupp.weight_single, one_smul, Prod.snd_add, Pi.add_apply, wt,
    Pi.single_eq_same] at h2
  omega

/-- The linear form `L(a) = ∑_k k a_k` on `ℕⁿ`. -/
def lin (a : Fin n → ℕ) : ℕ := ∑ k : Fin n, (k : ℕ) * a k

/-- `L(a + b) = L(a) + L(b)` (`Finset.sum_add_distrib`). -/
theorem lin_add (a b : Fin n → ℕ) : lin (a + b) = lin a + lin b := by
  simp only [lin, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- `L(e_i) = i` (`Finset.sum_eq_single`). -/
theorem lin_single (i : Fin n) : lin (Pi.single i 1 : Fin n → ℕ) = i := by
  rw [lin, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- The measure `μ(a, b) = L(a) + L(b) = ∑_k k (a_k + b_k)`; the raising operators decrease it
(`μ_shiftRow`, `μ_shiftCol`). -/
def μ (w : WtM n) : ℕ := lin w.1 + lin w.2

/-- The weight `(a + e_i - e_j, b)`. -/
def shiftRow (i j : Fin n) (w : WtM n) : WtM n := (w.1 + Pi.single i 1 - Pi.single j 1, w.2)

/-- The weight `(a, b + e_i - e_j)`. -/
def shiftCol (i j : Fin n) (w : WtM n) : WtM n := (w.1, w.2 + Pi.single i 1 - Pi.single j 1)

/-- `(a + e_i - e_j) + e_j = a + e_i` when `a_j ≥ 1` and `i ≠ j`. -/
theorem shift_add (a : Fin n → ℕ) (i j : Fin n) (hij : i ≠ j) (h : 1 ≤ a j) :
    a + Pi.single i 1 - Pi.single j 1 + Pi.single j 1 = a + Pi.single i 1 := by
  funext k
  simp only [Pi.add_apply, Pi.sub_apply]
  by_cases hki : k = i
  · subst hki
    simp [hij]
  · by_cases hkj : k = j
    · subst hkj
      simp only [Pi.single_apply, hki, if_false, if_true, add_zero]
      omega
    · simp [hki, hkj]

/-- `shiftRow i j w + wt (j, l) = w + wt (i, l)` when `w.1 j ≥ 1` (`shift_add`). -/
theorem shiftRow_add (i j l : Fin n) (hij : i ≠ j) (w : WtM n) (h : 1 ≤ w.1 j) :
    shiftRow i j w + wt (j, l) = w + wt (i, l) := by
  refine Prod.ext ?_ rfl
  show w.1 + Pi.single i 1 - Pi.single j 1 + Pi.single j 1 = w.1 + Pi.single i 1
  exact shift_add w.1 i j hij h

/-- `shiftCol i j w + wt (l, j) = w + wt (l, i)` when `w.2 j ≥ 1` (`shift_add`). -/
theorem shiftCol_add (i j l : Fin n) (hij : i ≠ j) (w : WtM n) (h : 1 ≤ w.2 j) :
    shiftCol i j w + wt (l, j) = w + wt (l, i) := by
  refine Prod.ext rfl ?_
  show w.2 + Pi.single i 1 - Pi.single j 1 + Pi.single j 1 = w.2 + Pi.single i 1
  exact shift_add w.2 i j hij h

/-- For `i ≠ j`, `E^{row}_{ij}` maps a vector of weight `(a, b)` to `0` or to a vector of weight
`(a + e_i - e_j, b)` with `a_j ≥ 1` (`pderiv_eq_zero_of_isWH`, `isWH_X_mul_pderiv`,
`shiftRow_add`). -/
theorem Erow_isWH {f : BRing n} {w : WtM n} (hf : IsWeightedHomogeneous wt f w) (i j : Fin n)
    (hij : i ≠ j) : Erow i j f = 0 ∨
      (1 ≤ w.1 j ∧ IsWeightedHomogeneous wt (Erow i j f) (shiftRow i j w)) := by
  by_cases h0 : w.1 j = 0
  · left
    rw [Erow_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [pderiv_eq_zero_of_isWH hf (j, l) h0, mul_zero]
  · right
    refine ⟨Nat.one_le_iff_ne_zero.mpr h0, ?_⟩
    rw [Erow_apply]
    exact IsWeightedHomogeneous.sum _ _ _ fun l _ => isWH_X_mul_pderiv hf (j, l) (i, l)
      (shiftRow_add i j l hij w (Nat.one_le_iff_ne_zero.mpr h0))

/-- For `i ≠ j`, `E^{col}_{ij}` maps a vector of weight `(a, b)` to `0` or to a vector of weight
`(a, b + e_i - e_j)` with `b_j ≥ 1` (`pderiv_eq_zero_of_isWH'`, `isWH_X_mul_pderiv`,
`shiftCol_add`). -/
theorem Ecol_isWH {f : BRing n} {w : WtM n} (hf : IsWeightedHomogeneous wt f w) (i j : Fin n)
    (hij : i ≠ j) : Ecol i j f = 0 ∨
      (1 ≤ w.2 j ∧ IsWeightedHomogeneous wt (Ecol i j f) (shiftCol i j w)) := by
  by_cases h0 : w.2 j = 0
  · left
    rw [Ecol_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [pderiv_eq_zero_of_isWH' hf (l, j) h0, mul_zero]
  · right
    refine ⟨Nat.one_le_iff_ne_zero.mpr h0, ?_⟩
    rw [Ecol_apply]
    exact IsWeightedHomogeneous.sum _ _ _ fun l _ => isWH_X_mul_pderiv hf (l, j) (l, i)
      (shiftCol_add i j l hij w (Nat.one_le_iff_ne_zero.mpr h0))

/-- `μ(a + e_i - e_j, b) < μ(a, b)` for `i < j` and `a_j ≥ 1`: `L(a + e_i - e_j) + j = L(a) + i`
(`shift_add`, `lin_add`, `lin_single`). -/
theorem μ_shiftRow (i j : Fin n) (hij : i < j) (w : WtM n) (h : 1 ≤ w.1 j) :
    μ (shiftRow i j w) < μ w := by
  have e := congrArg lin (shift_add w.1 i j (ne_of_lt hij) h)
  rw [lin_add, lin_add, lin_single, lin_single] at e
  have : (i : ℕ) < j := hij
  simp only [μ, shiftRow]
  omega

/-- `μ(a, b + e_i - e_j) < μ(a, b)` for `i < j` and `b_j ≥ 1`: `L(b + e_i - e_j) + j = L(b) + i`
(`shift_add`, `lin_add`, `lin_single`). -/
theorem μ_shiftCol (i j : Fin n) (hij : i < j) (w : WtM n) (h : 1 ≤ w.2 j) :
    μ (shiftCol i j w) < μ w := by
  have e := congrArg lin (shift_add w.2 i j (ne_of_lt hij) h)
  rw [lin_add, lin_add, lin_single, lin_single] at e
  have : (i : ℕ) < j := hij
  simp only [μ, shiftCol]
  omega

/-- The lowering operator `E^{row}_{ji}` maps weight `(a + e_i - e_j, b)` to `(a, b)`
(`isWH_X_mul_pderiv`, `shiftRow_add`). -/
theorem Erow_isWH_back {f : BRing n} {w : WtM n} (i j : Fin n) (hij : i ≠ j) (h1 : 1 ≤ w.1 j)
    (hf : IsWeightedHomogeneous wt f (shiftRow i j w)) :
    IsWeightedHomogeneous wt (Erow j i f) w := by
  rw [Erow_apply]
  exact IsWeightedHomogeneous.sum _ _ _ fun l _ => isWH_X_mul_pderiv hf (i, l) (j, l)
    (shiftRow_add i j l hij w h1).symm

/-- The lowering operator `E^{col}_{ji}` maps weight `(a, b + e_i - e_j)` to `(a, b)`
(`isWH_X_mul_pderiv`, `shiftCol_add`). -/
theorem Ecol_isWH_back {f : BRing n} {w : WtM n} (i j : Fin n) (hij : i ≠ j) (h1 : 1 ≤ w.2 j)
    (hf : IsWeightedHomogeneous wt f (shiftCol i j w)) :
    IsWeightedHomogeneous wt (Ecol j i f) w := by
  rw [Ecol_apply]
  exact IsWeightedHomogeneous.sum _ _ _ fun l _ => isWH_X_mul_pderiv hf (l, i) (l, j)
    (shiftCol_add i j l hij w h1).symm

/-! ## Leading principal minors -/

/-- The index `min(a, n - 1)` of `Fin n`; it is `a` for `a < n` (`cl_val`). -/
def cl (n : ℕ) [NeZero n] (a : ℕ) : Fin n := ⟨min a (n - 1), by have := NeZero.ne n; omega⟩

/-- `cl n a = a` for `a < n`. -/
theorem cl_val [NeZero n] {a : ℕ} (h : a < n) : (cl n a : ℕ) = a := by
  simp only [cl]
  omega

/-- `cl n i = i` for `i : Fin n` (`cl_val`). -/
theorem cl_fin [NeZero n] (i : Fin n) : cl n i = i := Fin.ext (cl_val i.isLt)

/-- The leading principal minor of size `m` of the `n × n` matrix `M` (for `m ≤ n`): the
determinant of `(M_{ab})_{a, b < m}`. -/
def lmin [NeZero n] {R : Type*} [CommRing R] (m : ℕ) (M : Fin n × Fin n → R) : R :=
  (Matrix.of fun a b : Fin m => M (cl n a, cl n b)).det

/-- The diagonal matrix with diagonal `δ`. -/
def diagM {R : Type*} [Zero R] (δ : Fin n → R) : Fin n × Fin n → R :=
  fun r => if r.1 = r.2 then δ r.1 else 0

/-- `lmin 0 M = 1`: the determinant of the empty matrix (`Matrix.det_isEmpty`). -/
theorem lmin_zero [NeZero n] {R : Type*} [CommRing R] (M : Fin n × Fin n → R) : lmin 0 M = 1 :=
  Matrix.det_isEmpty

/-- If the entries `M_{ab}` with `a ≠ b` and `a, b < m` vanish, then the leading principal minor
of size `m ≤ n` is `∏_{i < m} M_{ii}` (`Matrix.det_diagonal`, `Fin.prod_univ_eq_prod_range`). -/
theorem lmin_eq_prod [NeZero n] {R : Type*} [CommRing R] (m : ℕ) (hm : m ≤ n)
    (M : Fin n × Fin n → R)
    (hM : ∀ a b : Fin n, a ≠ b → (a : ℕ) < m → (b : ℕ) < m → M (a, b) = 0) :
    lmin m M = ∏ i ∈ Finset.range m, M (cl n i, cl n i) := by
  have e : (Matrix.of fun a b : Fin m => M (cl n a, cl n b)) =
      Matrix.diagonal fun a : Fin m => M (cl n a, cl n a) := by
    refine Matrix.ext fun a b => ?_
    by_cases hab : a = b
    · subst hab
      simp
    · rw [Matrix.diagonal_apply_ne _ hab, Matrix.of_apply]
      have ha : (a : ℕ) < n := lt_of_lt_of_le a.isLt hm
      have hb : (b : ℕ) < n := lt_of_lt_of_le b.isLt hm
      refine hM _ _ ?_ ?_ ?_
      · intro h
        apply hab
        have := congrArg Fin.val h
        rw [cl_val ha, cl_val hb] at this
        exact Fin.ext this
      · rw [cl_val ha]; exact a.isLt
      · rw [cl_val hb]; exact b.isLt
  rw [lmin, e, Matrix.det_diagonal]
  exact Fin.prod_univ_eq_prod_range (fun i => M (cl n i, cl n i)) m

/-- The leading principal minor of size `m ≤ n` of `diag(δ)` is `∏_{i < m} δ_i`
(`lmin_eq_prod`). -/
theorem lmin_diagM [NeZero n] {R : Type*} [CommRing R] (m : ℕ) (hm : m ≤ n) (δ : Fin n → R) :
    lmin m (diagM δ) = ∏ i ∈ Finset.range m, δ (cl n i) := by
  rw [lmin_eq_prod m hm _ fun a b hab _ _ => by simp [diagM, hab]]
  simp [diagM]

section Elim

variable {K : Type*} [Field K]

/-- `φ` is unchanged by adding a multiple of an earlier row to a later row, and by adding a
multiple of an earlier column to a later column. -/
def Inv (φ : (Fin n × Fin n → K) → K) : Prop :=
  ∀ i j : Fin n, i < j → ∀ (t : K) (M : Fin n × Fin n → K),
    φ (rowop i j t M) = φ M ∧ φ (colop i j t M) = φ M

/-- The leading principal minor of size `m ≤ n` is unchanged by adding `t` times row `i` to row
`j` for `i < j`: if `j < m` this adds `t` times row `i` to row `j` of the leading block
(`Matrix.det_updateRow_add_smul_self`), and otherwise the leading block does not change. -/
theorem lmin_rowop [NeZero n] (m : ℕ) (hm : m ≤ n) (i j : Fin n) (hij : i < j) (t : K)
    (M : Fin n × Fin n → K) : lmin m (rowop i j t M) = lmin m M := by
  have hij' : (i : ℕ) < j := hij
  by_cases hj : (j : ℕ) < m
  · set A : Matrix (Fin m) (Fin m) K := Matrix.of fun a b : Fin m => M (cl n a, cl n b) with hA
    let j' : Fin m := ⟨j, hj⟩
    let i' : Fin m := ⟨i, by omega⟩
    have hne : j' ≠ i' := by
      intro h
      have := congrArg Fin.val h
      simp only [j', i'] at this
      omega
    have e : (Matrix.of fun a b : Fin m => rowop i j t M (cl n a, cl n b)) =
        A.updateRow j' (A j' + t • A i') := by
      refine Matrix.ext fun a b => ?_
      by_cases ha : a = j'
      · subst ha
        simp [Matrix.updateRow_self, rowop, A, j', i', cl_fin]
      · rw [Matrix.updateRow_ne ha]
        have hcl : cl n a ≠ j := by
          intro h
          apply ha
          have := congrArg Fin.val h
          rw [cl_val (lt_of_lt_of_le a.isLt hm)] at this
          exact Fin.ext this
        simp [rowop, A, hcl]
    rw [lmin, e, Matrix.det_updateRow_add_smul_self A hne]
    rfl
  · have e : (Matrix.of fun a b : Fin m => rowop i j t M (cl n a, cl n b)) =
        Matrix.of fun a b : Fin m => M (cl n a, cl n b) := by
      refine Matrix.ext fun a b => ?_
      have hcl : cl n a ≠ j := by
        intro h
        have := congrArg Fin.val h
        rw [cl_val (lt_of_lt_of_le a.isLt hm)] at this
        have := a.isLt
        omega
      simp [rowop, hcl]
    rw [lmin, e, lmin]

/-- The leading principal minor of size `m ≤ n` is unchanged by adding `t` times column `i` to
column `j` for `i < j` (`Matrix.det_updateCol_add_smul_self`; as `lmin_rowop`). -/
theorem lmin_colop [NeZero n] (m : ℕ) (hm : m ≤ n) (i j : Fin n) (hij : i < j) (t : K)
    (M : Fin n × Fin n → K) : lmin m (colop i j t M) = lmin m M := by
  have hij' : (i : ℕ) < j := hij
  by_cases hj : (j : ℕ) < m
  · set A : Matrix (Fin m) (Fin m) K := Matrix.of fun a b : Fin m => M (cl n a, cl n b) with hA
    let j' : Fin m := ⟨j, hj⟩
    let i' : Fin m := ⟨i, by omega⟩
    have hne : j' ≠ i' := by
      intro h
      have := congrArg Fin.val h
      simp only [j', i'] at this
      omega
    have e : (Matrix.of fun a b : Fin m => colop i j t M (cl n a, cl n b)) =
        A.updateCol j' (fun a => A a j' + t • A a i') := by
      refine Matrix.ext fun a b => ?_
      by_cases hb : b = j'
      · subst hb
        simp [Matrix.updateCol_self, colop, A, j', i', cl_fin]
      · rw [Matrix.updateCol_ne hb]
        have hcl : cl n b ≠ j := by
          intro h
          apply hb
          have := congrArg Fin.val h
          rw [cl_val (lt_of_lt_of_le b.isLt hm)] at this
          exact Fin.ext this
        simp [colop, A, hcl]
    rw [lmin, e, Matrix.det_updateCol_add_smul_self A hne]
    rfl
  · have e : (Matrix.of fun a b : Fin m => colop i j t M (cl n a, cl n b)) =
        Matrix.of fun a b : Fin m => M (cl n a, cl n b) := by
      refine Matrix.ext fun a b => ?_
      have hcl : cl n b ≠ j := by
        intro h
        have := congrArg Fin.val h
        rw [cl_val (lt_of_lt_of_le b.isLt hm)] at this
        have := b.isLt
        omega
      simp [colop, hcl]
    rw [lmin, e, lmin]

/-- The leading principal minors of size `m ≤ n` are unchanged by the allowed operations
(`lmin_rowop`, `lmin_colop`). -/
theorem inv_lmin [NeZero n] (m : ℕ) (hm : m ≤ n) : Inv (lmin (n := n) (R := K) m) :=
  fun i j hij t M => ⟨lmin_rowop m hm i j hij t M, lmin_colop m hm i j hij t M⟩

/-- For the rows `r ∈ J`, subtract `M_{rk}/M_{kk}` times row `k` from row `r`. -/
def rowClearOn (J : Finset (Fin n)) (k : Fin n) (M : Fin n × Fin n → K) : Fin n × Fin n → K :=
  fun r => if r.1 ∈ J then M r - M (r.1, k) / M (k, k) * M (k, r.2) else M r

/-- For the columns `l ∈ J`, subtract `M_{kl}/M_{kk}` times column `k` from column `l`. -/
def colClearOn (J : Finset (Fin n)) (k : Fin n) (M : Fin n × Fin n → K) : Fin n × Fin n → K :=
  fun r => if r.2 ∈ J then M r - M (k, r.2) / M (k, k) * M (r.1, k) else M r

/-- Clearing the rows of `insert j J` is clearing the rows of `J` and then adding
`-M_{jk}/M_{kk}` times row `k` to row `j`, for `j, k ∉ J` and `j ≠ k`. -/
theorem rowClearOn_insert (J : Finset (Fin n)) (k j : Fin n) (hk : k ∉ J) (hj : j ∉ J)
    (M : Fin n × Fin n → K) :
    rowClearOn (insert j J) k M = rowop k j (-(M (j, k) / M (k, k))) (rowClearOn J k M) := by
  funext r
  obtain ⟨a, b⟩ := r
  by_cases ha : a = j
  · subst ha
    simp [rowClearOn, rowop, hj, hk]
    ring
  · simp [rowClearOn, rowop, ha]

/-- Clearing the columns of `insert j J` is clearing the columns of `J` and then adding
`-M_{kj}/M_{kk}` times column `k` to column `j`, for `j, k ∉ J`. -/
theorem colClearOn_insert (J : Finset (Fin n)) (k j : Fin n) (hk : k ∉ J) (hj : j ∉ J)
    (M : Fin n × Fin n → K) :
    colClearOn (insert j J) k M = colop k j (-(M (k, j) / M (k, k))) (colClearOn J k M) := by
  funext r
  obtain ⟨a, b⟩ := r
  by_cases hb : b = j
  · subst hb
    simp [colClearOn, colop, hj, hk]
    ring
  · simp [colClearOn, colop, hb]

/-- An invariant `φ` is unchanged by clearing the rows `J` below the pivot `k`, when every
`j ∈ J` satisfies `k < j` (induction on `J`, `rowClearOn_insert`). -/
theorem inv_rowClearOn {φ : (Fin n × Fin n → K) → K} (hφ : Inv φ) (k : Fin n) :
    ∀ J : Finset (Fin n), (∀ j ∈ J, k < j) → ∀ M, φ (rowClearOn J k M) = φ M := by
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro _ M
    have e : rowClearOn ∅ k M = M := by
      funext r
      simp [rowClearOn]
    rw [e]
  | insert j J hj ih =>
    intro hJ M
    have hkj : k < j := hJ j (Finset.mem_insert_self _ _)
    have hk : k ∉ J := fun h => lt_irrefl k (hJ k (Finset.mem_insert_of_mem h))
    rw [rowClearOn_insert J k j hk hj, (hφ k j hkj _ _).1,
      ih (fun j' hj' => hJ j' (Finset.mem_insert_of_mem hj')) M]

/-- An invariant `φ` is unchanged by clearing the columns `J` to the right of the pivot `k`,
when every `j ∈ J` satisfies `k < j` (induction on `J`, `colClearOn_insert`). -/
theorem inv_colClearOn {φ : (Fin n × Fin n → K) → K} (hφ : Inv φ) (k : Fin n) :
    ∀ J : Finset (Fin n), (∀ j ∈ J, k < j) → ∀ M, φ (colClearOn J k M) = φ M := by
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro _ M
    have e : colClearOn ∅ k M = M := by
      funext r
      simp [colClearOn]
    rw [e]
  | insert j J hj ih =>
    intro hJ M
    have hkj : k < j := hJ j (Finset.mem_insert_self _ _)
    have hk : k ∉ J := fun h => lt_irrefl k (hJ k (Finset.mem_insert_of_mem h))
    rw [colClearOn_insert J k j hk hj, (hφ k j hkj _ _).2,
      ih (fun j' hj' => hJ j' (Finset.mem_insert_of_mem hj')) M]

/-- One elimination step with pivot `(k, k)`: clear column `k` below the pivot, then row `k` to
the right of the pivot. -/
def step (k : Fin n) (M : Fin n × Fin n → K) : Fin n × Fin n → K :=
  colClearOn (Finset.univ.filter (k < ·)) k (rowClearOn (Finset.univ.filter (k < ·)) k M)

/-- An invariant `φ` is unchanged by an elimination step (`inv_rowClearOn`,
`inv_colClearOn`). -/
theorem inv_step {φ : (Fin n × Fin n → K) → K} (hφ : Inv φ) (k : Fin n)
    (M : Fin n × Fin n → K) : φ (step k M) = φ M := by
  rw [step, inv_colClearOn hφ k _ (fun j hj => (Finset.mem_filter.mp hj).2),
    inv_rowClearOn hφ k _ (fun j hj => (Finset.mem_filter.mp hj).2)]

/-- `M` is diagonal in its first `k` rows and its first `k` columns: `M_{ab} = 0` for `a ≠ b`
with `a < k` or `b < k`. -/
def DiagBelow (k : ℕ) (M : Fin n × Fin n → K) : Prop :=
  ∀ a b : Fin n, a ≠ b → ((a : ℕ) < k ∨ (b : ℕ) < k) → M (a, b) = 0

/-- If `M` is diagonal in its first `k` rows and columns and `M_{kk} ≠ 0`, then the elimination
step with pivot `(k, k)` makes it diagonal in its first `k + 1` rows and columns (computation of
the entries). -/
theorem step_diag (k : Fin n) (M : Fin n × Fin n → K) (hM : DiagBelow k M)
    (hk : M (k, k) ≠ 0) : DiagBelow ((k : ℕ) + 1) (step k M) := by
  intro a b hab hlt
  have hkk : ¬ k < k := lt_irrefl k
  have hab' : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
  simp only [step, colClearOn, rowClearOn, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_trichotomy b k with hb | rfl | hb
  · have hb' : (b : ℕ) < k := hb
    rw [if_neg (not_lt.mpr hb.le)]
    have h1 := hM a b hab (Or.inr hb')
    have h2 := hM k b (fun h => by rw [h] at hb'; omega) (Or.inr hb')
    split_ifs <;> simp [h1, h2]
  · rw [if_neg hkk]
    by_cases ha : b < a
    · rw [if_pos ha, div_mul_cancel₀ _ hk, sub_self]
    · rw [if_neg ha]
      have ha' : (a : ℕ) < b := by
        have : (a : ℕ) ≤ b := not_lt.mp ha
        omega
      exact hM a b hab (Or.inl ha')
  · have hb' : (k : ℕ) < b := hb
    rw [if_pos hb, if_neg hkk, if_neg hkk]
    have ha : (a : ℕ) ≤ k := by omega
    have ha2 : ¬ k < a := fun h => by
      have : (k : ℕ) < a := h
      omega
    rw [if_neg ha2]
    rcases Nat.lt_or_eq_of_le ha with ha' | ha'
    · have h1 := hM a b hab (Or.inl ha')
      have h2 := hM a k (fun h => by rw [h] at ha'; omega) (Or.inl ha')
      simp [h1, h2]
    · have : a = k := Fin.ext ha'
      subst this
      rw [if_neg hkk, div_mul_cancel₀ _ hk, sub_self]

/-- **Gaussian elimination by the allowed operations.** If all leading principal minors of `x`
are nonzero, then for every `k ≤ n` there is a matrix `M`, diagonal in its first `k` rows and
columns, with `φ(M) = φ(x)` for every invariant `φ`. Induction on `k`: the pivot `M_{kk}` is
nonzero because `lmin (k + 1) M = ∏_{i ≤ k} M_{ii}` (`lmin_eq_prod`) equals `lmin (k + 1) x`
(`inv_lmin`); then `step_diag` and `inv_step`. -/
theorem elim [NeZero n] (x : Fin n × Fin n → K) (hx : ∀ m, m ≤ n → lmin m x ≠ 0) :
    ∀ k, k ≤ n → ∃ M, DiagBelow k M ∧ ∀ φ, Inv φ → φ M = φ x := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨x, fun a b _ h => ?_, fun φ _ => rfl⟩
    omega
  | succ k ih =>
    intro hk
    obtain ⟨M, hM, hφ⟩ := ih (by omega)
    let kf : Fin n := ⟨k, by omega⟩
    have hpiv : M (kf, kf) ≠ 0 := by
      have h1 : lmin (k + 1) M = lmin (k + 1) x := hφ _ (inv_lmin (k + 1) hk)
      have h2 : lmin (k + 1) M = ∏ i ∈ Finset.range (k + 1), M (cl n i, cl n i) :=
        lmin_eq_prod (k + 1) hk M fun a b hab ha hb =>
          hM a b hab (by have := fun h => hab (Fin.ext h); omega)
      have h3 : ∏ i ∈ Finset.range (k + 1), M (cl n i, cl n i) ≠ 0 := by
        rw [← h2, h1]
        exact hx _ hk
      have h4 := Finset.prod_ne_zero_iff.mp h3 k (Finset.self_mem_range_succ k)
      have : cl n k = kf := Fin.ext (cl_val (by omega))
      rwa [this] at h4
    refine ⟨step kf M, step_diag kf M hM hpiv, fun φ hφ' => ?_⟩
    rw [inv_step hφ', hφ φ hφ']

/-- If all leading principal minors of `x` are nonzero, there is `d : Fin n → K` with
`φ(diag(d)) = φ(x)` for every invariant `φ` (`elim` with `k = n`). -/
theorem elim_diag [NeZero n] (x : Fin n × Fin n → K) (hx : ∀ m, m ≤ n → lmin m x ≠ 0) :
    ∃ d : Fin n → K, ∀ φ, Inv φ → φ (diagM d) = φ x := by
  obtain ⟨M, hM, hφ⟩ := elim x hx n le_rfl
  refine ⟨fun i => M (i, i), fun φ h => ?_⟩
  have e : diagM (fun i => M (i, i)) = M := by
    funext r
    obtain ⟨a, b⟩ := r
    by_cases hab : a = b
    · subst hab
      simp [diagM]
    · simp only [diagM, if_neg hab]
      exact (hM a b hab (Or.inl a.isLt)).symm
  rw [e]
  exact hφ φ h

end Elim

/-! ## Highest weight vectors -/

/-- `z` is a highest weight vector: `E^{row}_{ij} z = 0` and `E^{col}_{ij} z = 0` for all
`i < j`. -/
def IsHWV (z : BRing n) : Prop := ∀ i j : Fin n, i < j → Erow i j z = 0 ∧ Ecol i j z = 0

/-- For a highest weight vector `z`, the evaluation `M ↦ z(M)` is an invariant
(`aeval_rowop`, `aeval_colop`). -/
theorem inv_aeval {K : Type*} [Field K] [CharZero K] [Algebra ℂ K] {z : BRing n}
    (hz : IsHWV z) : Inv (fun M : Fin n × Fin n → K => aeval M z) :=
  fun i j hij t M => ⟨aeval_rowop i j (ne_of_lt hij) z (hz i j hij).1 M t,
    aeval_colop i j (ne_of_lt hij) z (hz i j hij).2 M t⟩

/-- The exponent vector of the diagonal monomial `∏_i B_ii^{a_i}`. -/
def diagExp (a : Fin n → ℕ) : Fin n × Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun r => if r.1 = r.2 then a r.1 else 0

/-- The entries of `diagExp a`. -/
theorem diagExp_apply (a : Fin n → ℕ) (r : Fin n × Fin n) :
    diagExp a r = if r.1 = r.2 then a r.1 else 0 := by
  simp [diagExp]

/-- A monomial of row weight `a` with no off-diagonal variable is `∏_i B_ii^{a_i}`
(`weight_fst`). -/
theorem eq_diagExp {d : Fin n × Fin n →₀ ℕ} {w : WtM n} (hd : Finsupp.weight wt d = w)
    (h : ∀ r : Fin n × Fin n, r.1 ≠ r.2 → d r = 0) : d = diagExp w.1 := by
  ext ⟨k, l⟩
  rw [diagExp_apply]
  by_cases hkl : k = l
  · subst hkl
    simp only [if_true]
    rw [← hd, weight_fst, Fintype.sum_eq_single k]
    intro l' hl'
    exact h (k, l') (Ne.symm hl')
  · rw [if_neg hkl]
    exact h (k, l) hkl

/-- The value of a weight vector `z` of row weight `a` at `diag(δ)` is `c ∏_i δ_i^{a_i}`, with
`c` the coefficient of `∏_i B_ii^{a_i}` in `z`: the other monomials of `z` contain an
off-diagonal variable (`MvPolynomial.eval₂_eq'`, `eq_diagExp`). -/
theorem aeval_diagM {K : Type*} [CommRing K] [Algebra ℂ K] {z : BRing n} {w : WtM n}
    (hz : IsWeightedHomogeneous wt z w) (δ : Fin n → K) :
    aeval (diagM δ) z = algebraMap ℂ K (coeff (diagExp w.1) z) * ∏ i, δ i ^ w.1 i := by
  classical
  rw [aeval_def, eval₂_eq']
  rw [Finset.sum_eq_single (diagExp w.1)]
  · congr 1
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_eq_single i]
    · simp [diagM, diagExp_apply]
    · intro j _ hj
      simp [diagM, diagExp_apply, Ne.symm hj]
    · simp
  · intro d hd hne
    have hw := hz (mem_support_iff.mp hd)
    have hex : ∃ r : Fin n × Fin n, r.1 ≠ r.2 ∧ d r ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (eq_diagExp hw hc)
    obtain ⟨r, hr, hdr⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ r), mul_zero]
    rw [diagM, if_neg hr, zero_pow hdr]
  · intro hn
    rw [notMem_support_iff.mp hn, map_zero, zero_mul]

/-- The field of fractions of `ℂ[B]`. -/
abbrev KF (n : ℕ) := FractionRing (BRing n)

/-- The entry `B_s` of the generic matrix, in the field of fractions. -/
def xK (s : Fin n × Fin n) : KF n := algebraMap (BRing n) (KF n) (X s)

/-- The value of `z` at the generic matrix, in the field of fractions, is the image of `z`
(`MvPolynomial.comp_aeval`, `MvPolynomial.aeval_X_left`). -/
theorem aeval_xK (z : BRing n) : aeval xK z = algebraMap (BRing n) (KF n) z := by
  have h := MvPolynomial.comp_aeval (R := ℂ) (X : Fin n × Fin n → BRing n)
    (IsScalarTower.toAlgHom ℂ (BRing n) (KF n))
  have h2 := congrArg (fun φ : BRing n →ₐ[ℂ] KF n => φ z) h
  simp only [AlgHom.comp_apply, aeval_X_left, AlgHom.id_apply,
    IsScalarTower.coe_toAlgHom'] at h2
  exact h2.symm

/-- The leading principal minor `Δ_m` of size `m` of the generic matrix `B`, a polynomial. -/
def lead [NeZero n] (m : ℕ) : BRing n := lmin m fun r => (X r : BRing n)

/-- `Δ_m(M)` is the leading principal minor of size `m` of `M` (`RingHom.map_det`). -/
theorem aeval_lead [NeZero n] {R : Type*} [CommRing R] [Algebra ℂ R] (m : ℕ)
    (M : Fin n × Fin n → R) : aeval M (lead m) = lmin m M := by
  rw [lead, lmin, lmin, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  refine Matrix.ext fun a b => ?_
  simp [aeval_X]

/-- `Δ_m ≠ 0` for `m ≤ n`: its value at the identity matrix is `1` (`aeval_lead`,
`lmin_diagM`). -/
theorem lead_ne_zero [NeZero n] (m : ℕ) (hm : m ≤ n) : lead (n := n) m ≠ 0 := by
  intro h
  have := congrArg (aeval (diagM fun _ : Fin n => (1 : ℂ))) h
  rw [aeval_lead, lmin_diagM m hm, map_zero] at this
  simp at this

/-- `Δ_0 = 1` (`lmin_zero`). -/
theorem lead_zero [NeZero n] : lead (n := n) 0 = 1 := lmin_zero _

/-- `Δ_n = det B` (`cl_fin`). -/
theorem lead_n [NeZero n] : lead (n := n) n = (Bgen n).det := by
  rw [lead, lmin]
  congr 1
  refine Matrix.ext fun a b => ?_
  simp [cl_fin, Bgen]

/-- `Δ_{n-1} ∈ 𝔭`: `Δ_{n-1} = adj(B)_{n-1, n-1}` (`Matrix.adjugate_fin_succ_eq_det_submatrix`,
`Fin.succAbove_last`). -/
theorem lead_pred_mem (N : ℕ) : lead (n := N + 1) N ∈ minorIdeal (N + 1) := by
  have h := Matrix.adjugate_fin_succ_eq_det_submatrix (Bgen (N + 1)) (Fin.last N) (Fin.last N)
  rw [Fin.succAbove_last, Fin.val_last, ← two_mul, pow_mul] at h
  have e : lead (n := N + 1) N = ((Bgen (N + 1)).submatrix Fin.castSucc Fin.castSucc).det := by
    rw [lead, lmin]
    congr 1
    refine Matrix.ext fun a b => ?_
    have ha : cl (N + 1) (a : ℕ) = Fin.castSucc a := Fin.ext (cl_val (by omega))
    have hb : cl (N + 1) (b : ℕ) = Fin.castSucc b := Fin.ext (cl_val (by omega))
    simp [ha, hb, Bgen]
  rw [e]
  have h2 : ((Bgen (N + 1)).submatrix Fin.castSucc Fin.castSucc).det =
      (Bgen (N + 1)).adjugate (Fin.last N) (Fin.last N) := by
    rw [h]
    simp
  rw [h2]
  exact adj_mem_minorIdeal _ _

/-- The row weight `a` of `w`, extended by `0` to `ℕ`: `A w i = a_i` for `i < n`, and `0`
otherwise. -/
def A (w : WtM n) (i : ℕ) : ℕ := if h : i < n then w.1 ⟨i, h⟩ else 0

/-- **A highest weight vector `z` of weight `(a, b)` satisfies
`z · ∏_{i < n} Δ_i^{a_i} = c · ∏_{i < n} Δ_{i+1}^{a_i}`**, with `c` the coefficient of
`∏_i B_ii^{a_i}` in `z`. Proof: in the field of fractions, Gaussian elimination by the allowed
operations (`elim_diag`) brings the generic matrix to `diag(d)` without changing `z(B)`
(`inv_aeval`) or the leading principal minors (`inv_lmin`). So `Δ_m = ∏_{i < m} d_i`
(`lmin_diagM`) and `z = c ∏_i d_i^{a_i}` (`aeval_diagM`), which give the identity
(`IsFractionRing.injective`). -/
theorem hwv_identity [NeZero n] {z : BRing n} {w : WtM n} (hz : IsWeightedHomogeneous wt z w)
    (hE : IsHWV z) :
    z * ∏ i ∈ Finset.range n, lead i ^ A w i =
      C (coeff (diagExp w.1) z) * ∏ i ∈ Finset.range n, lead (i + 1) ^ A w i := by
  have hinj := IsFractionRing.injective (BRing n) (KF n)
  have hx : ∀ m, m ≤ n → lmin m (xK (n := n)) ≠ 0 := by
    intro m hm
    rw [← aeval_lead, aeval_xK]
    exact (map_ne_zero_iff _ hinj).mpr (lead_ne_zero m hm)
  obtain ⟨d, hd⟩ := elim_diag xK hx
  set g : ℕ → KF n := fun i => d (cl n i) with hg
  have hmin : ∀ m, m ≤ n →
      algebraMap (BRing n) (KF n) (lead m) = ∏ i ∈ Finset.range m, g i := by
    intro m hm
    rw [← aeval_xK, aeval_lead, ← hd _ (inv_lmin m hm), lmin_diagM m hm]
  have hzv : algebraMap (BRing n) (KF n) z =
      algebraMap ℂ (KF n) (coeff (diagExp w.1) z) * ∏ i ∈ Finset.range n, g i ^ A w i := by
    rw [← aeval_xK, ← hd _ (inv_aeval hE), aeval_diagM hz]
    congr 1
    rw [← Fin.prod_univ_eq_prod_range (fun i => g i ^ A w i) n]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hg]
    simp only [cl_fin, A, dif_pos i.isLt]
  have hC : algebraMap (BRing n) (KF n) (C (coeff (diagExp w.1) z)) =
      algebraMap ℂ (KF n) (coeff (diagExp w.1) z) := by
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have e1 : ∀ i ∈ Finset.range n, algebraMap (BRing n) (KF n) (lead i ^ A w i) =
      (∏ j ∈ Finset.range i, g j) ^ A w i := by
    intro i hi
    rw [map_pow, hmin i (by have := Finset.mem_range.mp hi; omega)]
  have e2 : ∀ i ∈ Finset.range n, algebraMap (BRing n) (KF n) (lead (i + 1) ^ A w i) =
      (∏ j ∈ Finset.range i, g j) ^ A w i * g i ^ A w i := by
    intro i hi
    rw [map_pow, hmin (i + 1) (by have := Finset.mem_range.mp hi; omega),
      Finset.prod_range_succ, mul_pow]
  apply hinj
  rw [map_mul, map_mul, map_prod, map_prod, hzv, hC, Finset.prod_congr rfl e1,
    Finset.prod_congr rfl e2, Finset.prod_mul_distrib]
  ring

/-- **Dominance.** If `z` is a highest weight vector of weight `(a, b)` and the coefficient of
`∏_i B_ii^{a_i}` in `z` is nonzero, then `a_{i+1} ≤ a_i`. Proof: over `ℂ(t)`, with `p = i` and
`q = i + 1`, the operations `rowop p q (-1/t)` and `colop p q (-1/t)` bring the matrix
`P(t)`, equal to the identity except for the block `[[t, 1], [1, 0]]` in rows and columns
`p, q`, to `diag(1, …, t, -1/t, …, 1)`. So `z(P(t)) = c t^{a_p} (-1/t)^{a_q}` (`inv_aeval`,
`aeval_diagM`), and `z(P(t))` is a polynomial in `t`; hence `a_q ≤ a_p`
(`Polynomial.natDegree_le_of_dvd`). -/
theorem hwv_dominant [NeZero n] {z : BRing n} {w : WtM n} (hz : IsWeightedHomogeneous wt z w)
    (hE : IsHWV z) (hc : coeff (diagExp w.1) z ≠ 0) (i : ℕ) (hi : i + 1 < n) :
    A w (i + 1) ≤ A w i := by
  classical
  set K' := FractionRing (Polynomial ℂ)
  have hinj := IsFractionRing.injective (Polynomial ℂ) K'
  set t : K' := algebraMap (Polynomial ℂ) K' Polynomial.X with ht_def
  have ht : t ≠ 0 := (map_ne_zero_iff _ hinj).mpr Polynomial.X_ne_zero
  let p : Fin n := ⟨i, by omega⟩
  let q : Fin n := ⟨i + 1, hi⟩
  have hpq : p < q := by
    show (p : ℕ) < q
    simp [p, q]
  have hpq' : p ≠ q := ne_of_lt hpq
  set δ : Fin n → K' := fun r => if r = p then t else if r = q then -t⁻¹ else 1 with hδ
  set P : Fin n × Fin n → Polynomial ℂ := fun r =>
    if r.1 = r.2 then (if r.1 = p then Polynomial.X else if r.1 = q then 0 else 1)
    else if (r.1 = p ∧ r.2 = q) ∨ (r.1 = q ∧ r.2 = p) then 1 else 0 with hP
  have hmat : colop p q (-t⁻¹) (rowop p q (-t⁻¹) (algebraMap (Polynomial ℂ) K' ∘ P)) =
      diagM δ := by
    have key : -t⁻¹ * t = -1 := by rw [neg_mul, inv_mul_cancel₀ ht]
    have hqp := hpq'.symm
    funext r
    obtain ⟨a, b⟩ := r
    simp only [colop, rowop, diagM, Function.comp_apply, hP, hδ]
    clear_value P δ
    clear hP hδ
    rcases eq_or_ne a p with rfl | ha
    · rcases eq_or_ne b p with rfl | hb
      · simp [hpq', ← ht_def]
      · rcases eq_or_ne b q with rfl | hb'
        · norm_num [hpq', hqp, ← ht_def, key]
        · simp [hpq', hb, hb', Ne.symm hb]
    · rcases eq_or_ne a q with rfl | ha'
      · rcases eq_or_ne b p with rfl | hb
        · norm_num [hpq', hqp, ← ht_def, key]
        · rcases eq_or_ne b q with rfl | hb'
          · norm_num [hpq', hqp, ha, ← ht_def, key]
          · simp [hpq', hqp, hb, hb', Ne.symm hb, Ne.symm hb']
      · rcases eq_or_ne b p with rfl | hb
        · simp [hpq', ha, ha']
        · rcases eq_or_ne b q with rfl | hb'
          · simp [hpq', hqp, ha, ha']
          · simp [ha, ha', hb, hb']
  have hval : algebraMap (Polynomial ℂ) K' (aeval P z) =
      algebraMap ℂ K' (coeff (diagExp w.1) z) * (t ^ w.1 p * (-t⁻¹) ^ w.1 q) := by
    have h1 := aeval_rowop p q hpq' z (hE p q hpq).1
      (algebraMap (Polynomial ℂ) K' ∘ P) (-t⁻¹)
    have h2 := aeval_colop p q hpq' z (hE p q hpq).2
      (rowop p q (-t⁻¹) (algebraMap (Polynomial ℂ) K' ∘ P)) (-t⁻¹)
    rw [← aeval_algebraMap_apply, ← h1, ← h2, hmat, aeval_diagM hz]
    congr 1
    have e : ∀ r : Fin n, δ r ^ w.1 r =
        (if r = p then t ^ w.1 p else 1) * (if r = q then (-t⁻¹) ^ w.1 q else 1) := by
      intro r
      by_cases hr : r = p
      · subst hr
        simp [hδ, hpq']
      · by_cases hr' : r = q
        · subst hr'
          simp [hδ, hpq'.symm]
        · simp [hδ, hr, hr']
    rw [Finset.prod_congr rfl fun r _ => e r, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      Finset.prod_ite_eq']
    simp
  set c := coeff (diagExp w.1) z
  have hpoly : aeval P z * Polynomial.X ^ w.1 q =
      Polynomial.C (c * (-1) ^ w.1 q) * Polynomial.X ^ w.1 p := by
    have hCK : ∀ x : ℂ, algebraMap (Polynomial ℂ) K' (Polynomial.C x) = algebraMap ℂ K' x :=
      fun x => by rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) K', Polynomial.algebraMap_eq]
    apply hinj
    rw [map_mul, hval, map_mul, map_pow, map_pow, ← ht_def, hCK, map_mul, map_pow, map_neg,
      map_one, neg_pow t⁻¹, inv_pow]
    have htq : (t ^ w.1 q)⁻¹ * t ^ w.1 q = 1 := inv_mul_cancel₀ (pow_ne_zero _ ht)
    calc _ = algebraMap ℂ K' c * (-1) ^ w.1 q * t ^ w.1 p * ((t ^ w.1 q)⁻¹ * t ^ w.1 q) := by
          ring
      _ = _ := by rw [htq, mul_one]
  have hAp : A w i = w.1 p := dif_pos _
  have hAq : A w (i + 1) = w.1 q := dif_pos hi
  rw [hAp, hAq]
  by_contra hlt
  push Not at hlt
  have hdvd : Polynomial.X ^ w.1 q ∣ Polynomial.C (c * (-1) ^ w.1 q) * Polynomial.X ^ w.1 p :=
    ⟨aeval P z, by rw [← hpoly, mul_comm]⟩
  have hne : Polynomial.C (c * (-1) ^ w.1 q) * Polynomial.X ^ w.1 p ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero hc (pow_ne_zero _ (by norm_num))))
      (pow_ne_zero _ Polynomial.X_ne_zero)
  have h2 := Polynomial.natDegree_le_of_dvd hdvd hne
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C_mul_X_pow _ _
    (mul_ne_zero hc (pow_ne_zero _ (by norm_num)))] at h2
  omega

/-- **The form of a highest weight vector.** If `z` is a highest weight vector of weight `(a, b)`
and the coefficient `c` of `∏_i B_ii^{a_i}` in `z` is nonzero, then
`z = c ∏_{i < n} Δ_{i+1}^{a_i - a_{i+1}}`, with `a_n = 0`. Proof: in `hwv_identity` the left
product is `∏_{i < n} Δ_{i+1}^{a_{i+1}}` (`lead_zero`, `a_n = 0`), and by `hwv_dominant` the
right product is that product times `∏_{i < n} Δ_{i+1}^{a_i - a_{i+1}}`. The common factor is
nonzero (`lead_ne_zero`). -/
theorem hwv_form [NeZero n] {z : BRing n} {w : WtM n} (hz : IsWeightedHomogeneous wt z w)
    (hE : IsHWV z) (hc : coeff (diagExp w.1) z ≠ 0) :
    z = C (coeff (diagExp w.1) z) *
      ∏ i ∈ Finset.range n, lead (i + 1) ^ (A w i - A w (i + 1)) := by
  have hid := hwv_identity hz hE
  have hAn : A w n = 0 := dif_neg (lt_irrefl n)
  have hL : ∏ i ∈ Finset.range n, lead (n := n) i ^ A w i =
      ∏ i ∈ Finset.range n, lead (n := n) (i + 1) ^ A w (i + 1) := by
    have h1 := Finset.prod_range_succ (fun i => lead (n := n) i ^ A w i) n
    have h2 := Finset.prod_range_succ' (fun i => lead (n := n) i ^ A w i) n
    rw [hAn, pow_zero, mul_one] at h1
    rw [lead_zero, one_pow, mul_one] at h2
    rw [← h1, h2]
  have hR : ∏ i ∈ Finset.range n, lead (n := n) (i + 1) ^ A w i =
      (∏ i ∈ Finset.range n, lead (n := n) (i + 1) ^ A w (i + 1)) *
        ∏ i ∈ Finset.range n, lead (n := n) (i + 1) ^ (A w i - A w (i + 1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← pow_add]
    congr 1
    have hi' := Finset.mem_range.mp hi
    have : A w (i + 1) ≤ A w i := by
      by_cases h : i + 1 < n
      · exact hwv_dominant hz hE hc i h
      · rw [show i + 1 = n by omega, hAn]
        exact Nat.zero_le _
    omega
  have hP : ∏ i ∈ Finset.range n, lead (n := n) (i + 1) ^ A w (i + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi =>
      pow_ne_zero _ (lead_ne_zero _ (by have := Finset.mem_range.mp hi; omega))
  rw [hL, hR] at hid
  refine mul_right_cancel₀ hP ?_
  rw [hid]
  ring

/-! ## An upper bound for the order: the substitution `B ↦ diag(1, …, 1, t, t)` -/

/-- The diagonal `(1, …, 1, t, t)` (`n - 2` ones). -/
def psiδ (n : ℕ) : Fin n → Polynomial ℂ := fun r => if (r : ℕ) + 2 < n then 1 else Polynomial.X

/-- The substitution `B ↦ diag(1, …, 1, t, t)`. -/
def psi (n : ℕ) : BRing n →ₐ[ℂ] Polynomial ℂ := aeval (diagM (psiδ n))

/-- `psi Δ_m = ∏_{i < m} psiδ_i` for `m ≤ n` (`aeval_lead`, `lmin_diagM`). -/
theorem psi_lead [NeZero n] (m : ℕ) (hm : m ≤ n) :
    psi n (lead m) = ∏ i ∈ Finset.range m, psiδ n (cl n i) := by
  rw [psi, aeval_lead, lmin_diagM m hm]

/-- `psiδ_i` for `i < n` (`cl_val`). -/
theorem psiδ_cl [NeZero n] {i : ℕ} (hi : i < n) :
    psiδ n (cl n i) = if i + 2 < n then 1 else Polynomial.X := by
  simp only [psiδ, cl_val hi]

/-- `psi Δ_m = 1` for `m ≤ n - 2` (`psi_lead`, `psiδ_cl`). -/
theorem psi_lead_low (N m : ℕ) (hm : m ≤ N) : psi (N + 2) (lead m) = 1 := by
  rw [psi_lead m (by omega)]
  refine Finset.prod_eq_one fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [psiδ_cl (by omega), if_pos (by omega)]

/-- `psi Δ_{n-1} = t` (`psi_lead`, `psi_lead_low`, `psiδ_cl`). -/
theorem psi_lead_pred (N : ℕ) : psi (N + 2) (lead (N + 1)) = Polynomial.X := by
  rw [psi_lead (N + 1) (by omega), Finset.prod_range_succ, ← psi_lead N (by omega),
    psi_lead_low N N le_rfl, psiδ_cl (by omega), if_neg (by omega), one_mul]

/-- `psi (det B) = t²` (`lead_n`, `psi_lead`, `psi_lead_pred`, `psiδ_cl`). -/
theorem psi_det (N : ℕ) : psi (N + 2) (Bgen (N + 2)).det = Polynomial.X ^ 2 := by
  rw [← lead_n, psi_lead (N + 2) le_rfl, Finset.prod_range_succ, ← psi_lead (N + 1) (by omega),
    psi_lead_pred, psiδ_cl (by omega), if_neg (by omega), sq]

/-- `psi` maps `B` to the diagonal matrix `diag(1, …, 1, t, t)`. -/
theorem psi_mapMatrix (n : ℕ) :
    (psi n).toRingHom.mapMatrix (Bgen n) = Matrix.diagonal (psiδ n) := by
  refine Matrix.ext fun a b => ?_
  simp [psi, Bgen, aeval_X, diagM, Matrix.diagonal_apply]

/-- `psi` maps the entries of `adj(B)` into `(t)`: `adj(diag(δ))` is diagonal with entries
`∏_{j ≠ i} δ_j` (`Matrix.adjugate_diagonal`, `RingHom.map_adjugate`), and for each `i` one of the
last two indices `j ∈ {n - 2, n - 1}` differs from `i`, with `δ_j = t`. -/
theorem psi_adj (N : ℕ) (k l : Fin (N + 2)) :
    psi (N + 2) ((Bgen (N + 2)).adjugate k l) ∈ Ideal.span {Polynomial.X} := by
  have h := congrFun (congrFun
    (RingHom.map_adjugate (psi (N + 2)).toRingHom (Bgen (N + 2))) k) l
  rw [psi_mapMatrix, Matrix.adjugate_diagonal] at h
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe] at h
  rw [h, Matrix.diagonal_apply, Ideal.mem_span_singleton]
  split_ifs with hkl
  · have key : ∀ j0 : Fin (N + 2), j0 ≠ k → N ≤ (j0 : ℕ) →
        Polynomial.X ∣ ∏ j ∈ Finset.univ.erase k, psiδ (N + 2) j := by
      intro j0 hj0 hN
      have hX : psiδ (N + 2) j0 = Polynomial.X := by
        simp only [psiδ]
        rw [if_neg (by omega)]
      rw [← hX]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩)
    by_cases hk : (k : ℕ) = N
    · refine key ⟨N + 1, by omega⟩ (fun h => ?_) (by simp)
      have := congrArg Fin.val h
      simp only at this
      omega
    · exact key ⟨N, by omega⟩ (fun h => hk (by rw [← h])) le_rfl
  · exact dvd_zero _

/-- `psi` maps `F_m` into `(t^m)`: it maps `𝔭^{m - 2e} det(B)^e` into `(t)^{m-2e} (t^{2e})`
(`psi_adj`, `psi_det`). -/
theorem psi_Fk (N m : ℕ) :
    Fk (N + 2) m ≤ Ideal.comap (psi (N + 2)) (Ideal.span {Polynomial.X ^ m}) := by
  refine iSup_le fun e => Ideal.map_le_iff_le_comap.mp ?_
  rw [FkTerm, Ideal.map_mul, Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_pow,
    psi_det]
  have hmap : Ideal.map (psi (N + 2)) (minorIdeal (N + 2)) ≤
      Ideal.span {(Polynomial.X : Polynomial ℂ)} := by
    rw [minorIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨kl, rfl⟩, rfl⟩
    exact psi_adj N kl.1 kl.2
  calc _ ≤ Ideal.span {(Polynomial.X : Polynomial ℂ)} ^ (m - 2 * e) *
          Ideal.span {(Polynomial.X ^ 2) ^ e} :=
        Ideal.mul_mono_left (Ideal.pow_right_mono hmap _)
    _ = Ideal.span {(Polynomial.X : Polynomial ℂ) ^ (m - 2 * e + 2 * e)} := by
        rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton, ← pow_mul,
          ← pow_add]
    _ ≤ _ := by
        rw [Ideal.span_singleton_le_span_singleton]
        exact pow_dvd_pow _ (by omega)

/-- **A highest weight vector `z` with `det(B) z ∈ F_{k+2}` lies in `F_k`**, for `n = N + 2`.
If `c = 0`, then `z = 0` by `hwv_identity` and `lead_ne_zero`. Otherwise
`z = c ∏_{i < n} Δ_{i+1}^{e_i}` with `e_i = a_i - a_{i+1}` (`hwv_form`). Under `psi`, `Δ_m ↦ 1`
for `m ≤ n - 2`, `Δ_{n-1} ↦ t` and `Δ_n = det B ↦ t²` (`psi_lead_low`, `psi_lead_pred`,
`psi_det`), so `det(B) z ↦ c t^{e_{n-2} + 2 e_{n-1} + 2}`, which lies in `(t^{k+2})`
(`psi_Fk`). Hence `e_{n-2} + 2 e_{n-1} ≥ k` (`Polynomial.natDegree_le_of_dvd`), and
`z ∈ 𝔭^{e_{n-2}} det(B)^{e_{n-1}} ⊆ F_k`, since `Δ_{n-1} ∈ 𝔭` (`lead_pred_mem`). -/
theorem hwv_mem (N : ℕ) {z : BRing (N + 2)} {w : WtM (N + 2)}
    (hz : IsWeightedHomogeneous wt z w) (hE : IsHWV z) (k : ℕ)
    (hdz : (Bgen (N + 2)).det * z ∈ Fk (N + 2) (k + 2)) : z ∈ Fk (N + 2) k := by
  by_cases hc : coeff (diagExp w.1) z = 0
  · have hid := hwv_identity hz hE
    rw [hc, C_0, zero_mul] at hid
    have hP : ∏ i ∈ Finset.range (N + 2), lead (n := N + 2) i ^ A w i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi =>
        pow_ne_zero _ (lead_ne_zero _ (by have := Finset.mem_range.mp hi; omega))
    rw [(mul_eq_zero.mp hid).resolve_right hP]
    exact zero_mem _
  have hform := hwv_form hz hE hc
  have hlast : lead (n := N + 2) (N + 1 + 1) = (Bgen (N + 2)).det := lead_n
  rw [Finset.prod_range_succ, Finset.prod_range_succ, hlast] at hform
  set c := coeff (diagExp w.1) z with hc_def
  set Q := ∏ i ∈ Finset.range N, lead (n := N + 2) (i + 1) ^ (A w i - A w (i + 1)) with hQ
  set e1 := A w N - A w (N + 1) with he1
  set e2 := A w (N + 1) - A w (N + 1 + 1) with he2
  have hlow : psi (N + 2) Q = 1 := by
    rw [hQ, map_prod]
    refine Finset.prod_eq_one fun i hi => ?_
    rw [map_pow, psi_lead_low N (i + 1) (by have := Finset.mem_range.mp hi; omega), one_pow]
  have h1 := psi_Fk N (k + 2) hdz
  rw [Ideal.mem_comap, Ideal.mem_span_singleton] at h1
  have hval : psi (N + 2) ((Bgen (N + 2)).det * z) =
      Polynomial.C c * Polynomial.X ^ (e1 + 2 * e2 + 2) := by
    rw [hform]
    simp only [map_mul, map_pow, psi_det, hlow, psi_lead_pred, algHom_C,
      Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  rw [hval] at h1
  have h2 := Polynomial.natDegree_le_of_dvd h1
    (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero _ Polynomial.X_ne_zero))
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C_mul_X_pow _ _ hc] at h2
  refine (le_iSup (FkTerm (N + 2) k) e2) ?_
  show z ∈ minorIdeal (N + 2) ^ (k - 2 * e2) * Ideal.span {(Bgen (N + 2)).det ^ e2}
  have hΔ : lead (n := N + 2) (N + 1) ∈ minorIdeal (N + 2) := lead_pred_mem (N + 1)
  have h3 : C c * (Q * lead (n := N + 2) (N + 1) ^ e1) ∈ minorIdeal (N + 2) ^ (k - 2 * e2) :=
    Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
      (Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow hΔ e1)))
  have h4 := Ideal.mul_mem_mul h3 (Ideal.mem_span_singleton_self ((Bgen (N + 2)).det ^ e2))
  rw [hform]
  convert h4 using 1
  ring

/-! ## Orthogonal decomposition

`MvPolynomial` already has a uniform structure (the coefficientwise one), so the inner product
space structure of the Fischer inner product is put on the type synonym `Fis n`. -/

/-- `ℂ[B]` as a type synonym, for the Fischer inner product space structure. -/
def Fis (n : ℕ) : Type := BRing n

instance : AddCommGroup (Fis n) := inferInstanceAs (AddCommGroup (BRing n))

instance : Module ℂ (Fis n) := inferInstanceAs (Module ℂ (BRing n))

/-- The Fischer inner product on `Fis n` (`Fischer.fisCore`). -/
@[instance_reducible]
def fisCoreF : InnerProductSpace.Core ℂ (Fis n) := fisCore (σ := Fin n × Fin n)

instance : NormedAddCommGroup (Fis n) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (Fis n) _ _ _ fisCoreF

instance : InnerProductSpace ℂ (Fis n) := InnerProductSpace.ofCore fisCoreF.toCore

/-- The identity `ℂ[B] → Fis n`. -/
def toF : BRing n ≃ₗ[ℂ] Fis n := LinearEquiv.refl ℂ (BRing n)

/-- **Orthogonal decomposition.** For a finite-dimensional subspace `Y` of `ℂ[B]`, every `f` is
`y + z` with `y ∈ Y` and `⟪u, z⟫ = 0` for all `u ∈ Y`, for the Fischer inner product
(`Submodule.exists_add_mem_mem_orthogonal`, `FiniteDimensional.complete`). -/
theorem orth_decomp (Y : Submodule ℂ (BRing n)) [FiniteDimensional ℂ Y] (f : BRing n) :
    ∃ y ∈ Y, ∃ z : BRing n, f = y + z ∧ ∀ u ∈ Y, fis u z = 0 := by
  set Y' : Submodule ℂ (Fis n) := Y.map toF.toLinearMap
  have : FiniteDimensional ℂ Y' := Module.Finite.map Y toF.toLinearMap
  have : CompleteSpace Y' := FiniteDimensional.complete ℂ Y'
  obtain ⟨y', hy', z', hz', e⟩ := Submodule.exists_add_mem_mem_orthogonal (K := Y') (toF f)
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hy'
  refine ⟨y, hy, toF.symm z', ?_, fun u hu => ?_⟩
  · have := congrArg toF.symm e
    rw [map_add] at this
    simpa using this
  · have h := (Submodule.mem_orthogonal _ z').mp hz' (toF u) (Submodule.mem_map_of_mem hu)
    rw [← toF.apply_symm_apply z'] at h
    exact h

/-- For a raising operator `E` with adjoint `E'`: if `z` is orthogonal to `F_k ∩ R_w`, and
`E' E z ∈ F_k` has weight `w`, then `E z = 0`, since `⟪E z, E z⟫ = ⟪z, E' E z⟫ = 0`
(`Fischer.fis_conj_symm`, `Fischer.fis_definite`). -/
theorem raise_eq_zero {k : ℕ} {w : WtM n} {z : BRing n}
    (hz : ∀ u ∈ (Fk n k).restrictScalars ℂ ⊓ weightedHomogeneousSubmodule ℂ wt w, fis u z = 0)
    (E E' : BRing n → BRing n) (hadj : fis (E z) (E z) = fis z (E' (E z)))
    (hY : E' (E z) ∈ Fk n k) (hw : IsWeightedHomogeneous wt (E' (E z)) w) : E z = 0 := by
  refine fis_definite _ ?_
  rw [hadj, ← fis_conj_symm, hz (E' (E z)) ⟨hY, hw⟩, map_zero]

/-- `det B ∈ F_2`: it is the summand `𝔭^0 det(B)^1`. -/
theorem det_mem_Fk2 : (Bgen n).det ∈ Fk n 2 := by
  refine (le_iSup (FkTerm n 2) 1) ?_
  show (Bgen n).det ∈ minorIdeal n ^ (2 - 2 * 1) * Ideal.span {(Bgen n).det ^ 1}
  have h1 : (1 : BRing n) ∈ minorIdeal n ^ (2 - 2 * 1) := by simp [Ideal.one_eq_top]
  have h2 := Ideal.mul_mem_mul h1 (Ideal.mem_span_singleton_self ((Bgen n).det ^ 1))
  simpa only [one_mul, pow_one] using h2

/-- **Induction on the weight**, for `n = N + 2`. If `f` has weight `w` and
`det(B) f ∈ F_{k+2}`, then `f ∈ F_k`. By strong induction on `μ(w)`: write `f = y + z` with
`y ∈ F_k ∩ R_w` and `z` orthogonal to `F_k ∩ R_w` (`orth_decomp`). Then `det(B) z ∈ F_{k+2}`
(`det_mem_Fk2`, `YnClass.Fk_mul`). Each raising operator `E` maps `z` to `0` or to a vector of
smaller `μ` (`Erow_isWH`, `μ_shiftRow`) with `det(B) E z ∈ F_{k+2}` (`deriv_colon`), hence
`E z ∈ F_k` by induction, and `E z = 0` by `raise_eq_zero` (`fis_Erow`, `Erow_mem_Fk`,
`Erow_isWH_back`, and the same for the columns). So `z` is a highest weight vector,
`z ∈ F_k` by `hwv_mem`, `⟪z, z⟫ = 0`, and `z = 0`. -/
theorem weight_induction (N k : ℕ) : ∀ (m : ℕ) (w : WtM (N + 2)), μ w = m →
    ∀ f : BRing (N + 2), IsWeightedHomogeneous wt f w →
      (Bgen (N + 2)).det * f ∈ Fk (N + 2) (k + 2) → f ∈ Fk (N + 2) k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro w hwm f hf hdf
  set Y : Submodule ℂ (BRing (N + 2)) :=
    (Fk (N + 2) k).restrictScalars ℂ ⊓ weightedHomogeneousSubmodule ℂ wt w with hY
  have : FiniteDimensional ℂ Y := Submodule.finiteDimensional_of_le inf_le_right
  obtain ⟨y, hy, z, rfl, hz⟩ := orth_decomp Y f
  have hyF : y ∈ Fk (N + 2) k := hy.1
  have hyw : IsWeightedHomogeneous wt y w := hy.2
  have hzw : IsWeightedHomogeneous wt z w := by
    have : z = (y + z) - y := by ring
    rw [this]
    exact hf.sub hyw
  have hdz : (Bgen (N + 2)).det * z ∈ Fk (N + 2) (k + 2) := by
    have h1 : (Bgen (N + 2)).det * y ∈ Fk (N + 2) (k + 2) := by
      have := YnClass.Fk_mul (n := N + 2) 2 k (Ideal.mul_mem_mul det_mem_Fk2 hyF)
      rwa [Nat.add_comm 2 k] at this
    have : (Bgen (N + 2)).det * z =
        (Bgen (N + 2)).det * (y + z) - (Bgen (N + 2)).det * y := by ring
    rw [this]
    exact sub_mem hdf h1
  have hrow : ∀ i j : Fin (N + 2), i < j → Erow i j z = 0 := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    rcases Erow_isWH hzw i j hne with h0 | ⟨h1, hw'⟩
    · exact h0
    · have hEz : Erow i j z ∈ Fk (N + 2) k :=
        ih _ (hwm ▸ μ_shiftRow i j hij w h1) _ rfl _ hw'
          (deriv_colon _ (Erow_det i j hne) _ (Erow_mem_Fk i j hne _) z hdz)
      exact raise_eq_zero hz (Erow i j) (Erow j i) (fis_Erow i j z (Erow i j z))
        (Erow_mem_Fk j i hne.symm _ _ hEz) (Erow_isWH_back i j hne h1 hw')
  have hcol : ∀ i j : Fin (N + 2), i < j → Ecol i j z = 0 := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    rcases Ecol_isWH hzw i j hne with h0 | ⟨h1, hw'⟩
    · exact h0
    · have hEz : Ecol i j z ∈ Fk (N + 2) k :=
        ih _ (hwm ▸ μ_shiftCol i j hij w h1) _ rfl _ hw'
          (deriv_colon _ (Ecol_det i j hne) _ (Ecol_mem_Fk i j hne _) z hdz)
      exact raise_eq_zero hz (Ecol i j) (Ecol j i) (fis_Ecol i j z (Ecol i j z))
        (Ecol_mem_Fk j i hne.symm _ _ hEz) (Ecol_isWH_back i j hne h1 hw')
  have hE : IsHWV z := fun i j hij => ⟨hrow i j hij, hcol i j hij⟩
  have hzF : z ∈ Fk (N + 2) k := hwv_mem N hzw hE k hdz
  have hz0 : z = 0 := fis_definite z (hz z ⟨hzF, hzw⟩)
  rw [hz0, add_zero]
  exact hyF

end

end DetColonNProof

open DetColonNProof in
/-- **`DetColon n` for every `n ≥ 2`**: if `det(B) h ∈ F_{k+2}`, then `h ∈ F_k`, for the generic
`n × n` matrix `B`. With `n = N + 2`, each weighted homogeneous component `h_w` of `h` satisfies
`det(B) h_w ∈ F_{k+2}` (`DetColonNProof.det_comp_mem`), hence `h_w ∈ F_k`
(`DetColonNProof.weight_induction`), and `h ∈ F_k` because `F_k` is homogeneous
(`DetColonNProof.mem_Fk_of_comp`). -/
theorem detColonN (n : ℕ) (hn : 2 ≤ n) : DetColon n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  intro k h hh
  refine mem_Fk_of_comp fun w => ?_
  exact weight_induction N k (μ w) w rfl _
    (weightedHomogeneousComponent_isWeightedHomogeneous _ _) (det_comp_mem hh w)

end UnionCorr
