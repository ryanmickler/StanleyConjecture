import StanleyConj.UnionYnClassDEP
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# `DetColon 3`, proved

Let `B` be the generic `3 × 3` matrix, `ℂ[B]` its coordinate ring (`BRing 3`), `𝔭 = minorIdeal 3`
the ideal of the minors of size `2` (the entries of `adj(B)`), and
`F_k = ∑_e 𝔭^{k - 2e} det(B)^e` (`Fk 3 k`). This file proves `UnionCorr.DetColon 3`:

  if `det(B) · h ∈ F_{k+2}`, then `h ∈ F_k`

(`UnionCorr.detColon3`), without the cited statements `de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors_holds` and `bruns_conca_math_0302058v3_sec_2_order_additive_minors_holds`
of `UnionDetColon.lean`. The axioms are `propext`, `Classical.choice`, `Quot.sound`.
`UnionYnDetColonN.lean` proves `DetColon n` for every `n ≥ 2`.

**Sources.** The statement is the one that the proof of Proposition 3.1 of
`union_correspondence_note.tex` (version of 7 December 2026) deduces from published results:
* [DEP80] C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. 56 (1980), 129–165, Theorem 7.1 (2) (p. 158).
* [BC03] W. Bruns, A. Conca, *Gröbner bases and determinantal ideals*, arXiv:math/0302058v3,
  Section 2.

The proof in this file is ours and unpublished. It is not in the note and uses no external source.

## The proof

The method is the highest weight argument for the action of `GL_3 × GL_3` on `ℂ[B]`, with the
Lie algebra operators and the Fischer inner product. It uses neither [DEP80] nor [BC03]. It proves
the colon statement only, not the description `𝔭^{(k)} = F_k` of the symbolic powers.

* **Operators.** For `i ≠ j` let `E^{row}_{ij} = ∑_l B_il ∂/∂B_jl` (`Erow`) and
  `E^{col}_{ij} = ∑_l B_li ∂/∂B_lj` (`Ecol`). They are derivations that map the minors of size `2`
  to minors of size `2` (`Erow_adj`, `Ecol_adj`) and `det B` to `0` (`Erow_det`, `Ecol_det`).
  Hence they preserve every `F_k` (`Erow_mem_Fk`, `Ecol_mem_Fk`) and the colon ideal
  `X_k = {h : det(B) h ∈ F_{k+2}}` (`deriv_colon`).
* **Weights.** `ℂ[B]` is graded by the weights `(a, b) ∈ ℕ³ × ℕ³` of the diagonal torus, `B_ij`
  having weight `(e_i, e_j)` (`wt`). The weight spaces are finite-dimensional
  (`finiteDimensional_weight`), `F_k` is homogeneous (`Fk_homogeneous`), and so is `X_k`
  (`det_comp_mem`). For `i < j` the operators `E^{row}_{ij}`, `E^{col}_{ij}` (raising operators)
  map weight `(a, b)` to `(a + e_i - e_j, b)`, resp. `(a, b + e_i - e_j)` (`Erow_isWH`,
  `Ecol_isWH`), and decrease `μ(a, b) = a_1 + 2a_2 + b_1 + 2b_2` (`μ_shiftRow`, `μ_shiftCol`).
* **Fischer inner product.** `⟪f, g⟫ = ∑_m m! conj(f_m) g_m` is positive definite (`fis_definite`),
  and `B_s` and `∂/∂B_s` are adjoint (`fis_X_mul`). So `E^{row}_{ij}` and `E^{row}_{ji}` are adjoint
  (`fis_Erow`), and likewise for the columns (`fis_Ecol`).
* **Highest weight vectors.** If `z` has weight `(a, b)` and the six raising operators vanish on
  `z`, then `z(B)` is unchanged by adding a multiple of an earlier row to a later row, or of an
  earlier column to a later column (`aeval_rowop`, `aeval_colop`). Gaussian elimination over the
  field of fractions brings `B` to `diag(B_00, Δ/B_00, det(B)/Δ)`, with `Δ = B_00 B_11 - B_01 B_10`
  (`elim_eq`), and on a diagonal matrix `z` is a monomial (`aeval_diagM`). This gives
  `z = c · B_00^p Δ^q det(B)^r` (`hwv_form`). The substitution `B ↦ diag(1, t, t)` maps `F_m` into
  `(t^m)` (`psi_Fk`) and `det(B) z` to `c t^{q + 2r + 2}`, so `det(B) z ∈ F_{k+2}` gives `c = 0` or
  `q + 2r ≥ k`, and then `z ∈ 𝔭^q det(B)^r ⊆ F_k` (`hwv_mem`).
* **Induction on `μ`** (`weight_induction`). Let `f` have weight `w` with `det(B) f ∈ F_{k+2}`.
  Write `f = y + z` with `y ∈ F_k ∩ R_w` and `z` orthogonal to `F_k ∩ R_w` (`orth_decomp`). For a
  raising operator `E` with adjoint `E'`, `E z ∈ X_k` has smaller `μ`, so `E z ∈ F_k` by
  induction, `E' E z ∈ F_k ∩ R_w`, and `⟪E z, E z⟫ = ⟪z, E' E z⟫ = 0` (`raise_eq_zero`). So `z` is a
  highest weight vector, `z ∈ F_k` by `hwv_mem`, `⟪z, z⟫ = 0`, and `f = y ∈ F_k`.
* **Conclusion.** For arbitrary `h` with `det(B) h ∈ F_{k+2}`, each weighted homogeneous component
  of `h` lies in `F_k` by the induction, so `h ∈ F_k` (`mem_Fk_of_comp`).

Library inputs: `Geo.BRing`, `Geo.Bgen`, `UnionCorr.minorIdeal`, `UnionCorr.FkTerm`,
`UnionCorr.Fk`, `UnionCorr.DetColon`, `UnionCorr.YnClass.Fk_mul`. Everything else is Mathlib.
-/

open MvPolynomial Geo UnionCorr ComplexConjugate

namespace UnionCorr

namespace DetColon3Proof

noncomputable section

set_option linter.unusedSectionVars false

/-! ## The Fischer inner product on `ℂ[x_s : s ∈ σ]` -/

section Fischer

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `m! = ∏_s (m_s)!` for an exponent vector `m`. -/
def fac (m : σ →₀ ℕ) : ℕ := ∏ s, (m s).factorial

/-- `m! > 0`, by `Nat.factorial_pos`. -/
theorem fac_pos (m : σ →₀ ℕ) : 0 < fac m :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

/-- `(m + e_s)! = m! · (m_s + 1)`, by `Finset.mul_prod_erase` and `Nat.factorial_succ`. -/
theorem fac_add_single (m : σ →₀ ℕ) (s : σ) :
    fac (m + Finsupp.single s 1) = fac m * (m s + 1) := by
  unfold fac
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s),
    ← Finset.mul_prod_erase _ (fun t => (m t).factorial) (Finset.mem_univ s)]
  have h : ∀ t ∈ (Finset.univ : Finset σ).erase s,
      ((m + Finsupp.single s 1 : σ →₀ ℕ) t).factorial = (m t).factorial := by
    intro t ht
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase ht), add_zero]
  rw [Finset.prod_congr rfl h, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  ring

/-- The Fischer inner product `⟪f, g⟫ = ∑_m m! · conj(f_m) · g_m`. -/
def fis (f g : MvPolynomial σ ℂ) : ℂ :=
  ∑ m ∈ f.support, (fac m : ℂ) * conj (coeff m f) * coeff m g

/-- `⟪f, g⟫` is the same sum over any finite set of exponents containing the support of `f`
(`Finset.sum_subset`). -/
theorem fis_eq_sum (f g : MvPolynomial σ ℂ) {S : Finset (σ →₀ ℕ)} (h : f.support ⊆ S) :
    fis f g = ∑ m ∈ S, (fac m : ℂ) * conj (coeff m f) * coeff m g := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]
  simp

/-- `⟪f + g, h⟫ = ⟪f, h⟫ + ⟪g, h⟫`, by `fis_eq_sum` over `f.support ∪ g.support`. -/
theorem fis_add_left (f g h : MvPolynomial σ ℂ) : fis (f + g) h = fis f h + fis g h := by
  classical
  rw [fis_eq_sum (f + g) h (S := f.support ∪ g.support) support_add,
    fis_eq_sum f h Finset.subset_union_left, fis_eq_sum g h Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_add, map_add]
  ring

/-- `⟪r f, g⟫ = conj(r) ⟪f, g⟫`, by `fis_eq_sum`. -/
theorem fis_smul_left (f g : MvPolynomial σ ℂ) (r : ℂ) : fis (r • f) g = conj r * fis f g := by
  rw [fis_eq_sum (r • f) g (S := f.support) (support_smul), fis, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_smul, smul_eq_mul, map_mul]
  ring

/-- `conj ⟪g, f⟫ = ⟪f, g⟫`, by `fis_eq_sum` over `f.support ∪ g.support`. -/
theorem fis_conj_symm (f g : MvPolynomial σ ℂ) : conj (fis g f) = fis f g := by
  classical
  rw [fis_eq_sum g f (S := f.support ∪ g.support) Finset.subset_union_right,
    fis_eq_sum f g (S := f.support ∪ g.support) Finset.subset_union_left, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [map_mul, Complex.conj_natCast, Complex.conj_conj]
  ring

/-- `⟪f, f⟫ = ∑_m m! |f_m|²`, a real number (`Complex.normSq_eq_conj_mul_self`). -/
theorem fis_self (f : MvPolynomial σ ℂ) :
    fis f f = ((∑ m ∈ f.support, (fac m : ℝ) * Complex.normSq (coeff m f) : ℝ) : ℂ) := by
  rw [fis, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_assoc, ← Complex.normSq_eq_conj_mul_self]
  push_cast
  ring

/-- `re ⟪f, f⟫ ≥ 0`, by `fis_self`. -/
theorem fis_re_nonneg (f : MvPolynomial σ ℂ) : 0 ≤ RCLike.re (fis f f) := by
  rw [fis_self, RCLike.re_to_complex, Complex.ofReal_re]
  exact Finset.sum_nonneg fun m _ =>
    mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)

/-- `⟪f, f⟫ = 0` implies `f = 0`, by `fis_self`, `fac_pos` and
`Finset.sum_eq_zero_iff_of_nonneg`. -/
theorem fis_definite (f : MvPolynomial σ ℂ) (h : fis f f = 0) : f = 0 := by
  rw [fis_self, Complex.ofReal_eq_zero] at h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ =>
    mul_nonneg (Nat.cast_nonneg (fac m)) (Complex.normSq_nonneg (coeff m f))).mp h
  ext m
  rw [coeff_zero]
  by_contra hm
  have h3 := h2 m (mem_support_iff.mpr hm)
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact (fac_pos m).ne' (by exact_mod_cast h4)
  · exact hm (Complex.normSq_eq_zero.mp h4)

/-- `⟪c x^n, g⟫ = n! conj(c) g_n`, by `fis_eq_sum` over `{n}`. -/
theorem fis_monomial_left (n : σ →₀ ℕ) (c : ℂ) (g : MvPolynomial σ ℂ) :
    fis (monomial n c) g = (fac n : ℂ) * conj c * coeff n g := by
  classical
  rw [fis_eq_sum _ g (S := {n}) (support_monomial_subset), Finset.sum_singleton, coeff_monomial,
    if_pos rfl]

/-- **Multiplication by `x_s` and `∂/∂x_s` are adjoint:** `⟪x_s f, g⟫ = ⟪f, ∂g/∂x_s⟫`. By
additivity (`fis_add_left`) it suffices to take `f` a monomial; then `fis_monomial_left`,
`coeff_pderiv` and `fac_add_single`. -/
theorem fis_X_mul (s : σ) (f g : MvPolynomial σ ℂ) :
    fis (X s * f) g = fis f (pderiv s g) := by
  induction f using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [X, monomial_mul, one_mul, fis_monomial_left, fis_monomial_left, coeff_pderiv,
      add_comm (Finsupp.single s 1) n, fac_add_single]
    push_cast
    ring
  | add p q hp hq =>
    rw [mul_add, fis_add_left, fis_add_left, hp, hq]

/-- `⟪∑_i F_i, g⟫ = ∑_i ⟪F_i, g⟫`, by `fis_add_left`. -/
theorem fis_sum_left {ι : Type*} (S : Finset ι) (F : ι → MvPolynomial σ ℂ) (g : MvPolynomial σ ℂ) :
    fis (∑ i ∈ S, F i) g = ∑ i ∈ S, fis (F i) g := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, fis, support_zero, Finset.sum_empty]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, fis_add_left, ih]

/-- `⟪f, ∑_i G_i⟫ = ∑_i ⟪f, G_i⟫`, by `fis_sum_left` and `fis_conj_symm`. -/
theorem fis_sum_right {ι : Type*} (S : Finset ι) (f : MvPolynomial σ ℂ) (G : ι → MvPolynomial σ ℂ) :
    fis f (∑ i ∈ S, G i) = ∑ i ∈ S, fis f (G i) := by
  rw [← fis_conj_symm, fis_sum_left, map_sum]
  exact Finset.sum_congr rfl fun i _ => fis_conj_symm _ _

/-- `⟪∂f/∂x_s, g⟫ = ⟪f, x_s g⟫`, by `fis_X_mul` and `fis_conj_symm`. -/
theorem fis_pderiv_left (s : σ) (f g : MvPolynomial σ ℂ) :
    fis (pderiv s f) g = fis f (X s * g) := by
  rw [← fis_conj_symm, ← fis_X_mul, fis_conj_symm]

/-- The Fischer inner product as an `InnerProductSpace.Core` (`fis_conj_symm`, `fis_re_nonneg`,
`fis_add_left`, `fis_smul_left`, `fis_definite`). -/
@[instance_reducible]
def fisCore : InnerProductSpace.Core ℂ (MvPolynomial σ ℂ) where
  inner := fis
  conj_inner_symm := fis_conj_symm
  re_inner_nonneg := fis_re_nonneg
  add_left := fis_add_left
  smul_left := fis_smul_left
  definite := fis_definite

end Fischer

/-! ## The operators `E^{row}_{ij}` and `E^{col}_{ij}` -/

/-- The coordinate ring `ℂ[B]` of `3 × 3` matrices, the variable `(j, i)` being `B_ji`. -/
abbrev R3 := BRing 3

/-- The derivation `∑_s c_s ∂/∂B_s` of `ℂ[B]`. -/
def vf (c : Fin 3 × Fin 3 → R3) : Derivation ℂ R3 R3 := ∑ s, c s • pderiv s

/-- `(∑_s c_s ∂/∂B_s) f = ∑_s c_s ∂f/∂B_s`, by `map_sum` for `Derivation.coeFnAddMonoidHom`. -/
theorem vf_apply (c : Fin 3 × Fin 3 → R3) (f : R3) : vf c f = ∑ s, c s * pderiv s f := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := R3) (M := R3))
    (fun s => c s • pderiv s) Finset.univ) f
  simp only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.coe_smul,
    Pi.smul_apply, smul_eq_mul] at h
  exact h

/-- The row operator `E^{row}_{ij} = ∑_l B_il ∂/∂B_jl`, the derivative at `t = 0` of the
substitution that adds `t` times row `i` to row `j`. -/
def Erow (i j : Fin 3) : Derivation ℂ R3 R3 := vf fun s => if s.1 = j then X (i, s.2) else 0

/-- The column operator `E^{col}_{ij} = ∑_l B_li ∂/∂B_lj`, the derivative at `t = 0` of the
substitution that adds `t` times column `i` to column `j`. -/
def Ecol (i j : Fin 3) : Derivation ℂ R3 R3 := vf fun s => if s.2 = j then X (s.1, i) else 0

/-- `E^{row}_{ij} f = ∑_l B_il ∂f/∂B_jl`, by `vf_apply`. -/
theorem Erow_apply (i j : Fin 3) (f : R3) : Erow i j f = ∑ l, X (i, l) * pderiv (j, l) f := by
  rw [Erow, vf_apply, Fintype.sum_prod_type, Fintype.sum_eq_single j]
  · simp
  · intro x hx
    simp [hx]

/-- `E^{col}_{ij} f = ∑_l B_li ∂f/∂B_lj`, by `vf_apply`. -/
theorem Ecol_apply (i j : Fin 3) (f : R3) : Ecol i j f = ∑ l, X (l, i) * pderiv (l, j) f := by
  rw [Ecol, vf_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- `⟪E^{row}_{ij} f, g⟫ = ⟪f, E^{row}_{ji} g⟫`, by `fis_X_mul` and `fis_pderiv_left`. -/
theorem fis_Erow (i j : Fin 3) (f g : R3) : fis (Erow i j f) g = fis f (Erow j i g) := by
  rw [Erow_apply, Erow_apply, fis_sum_left, fis_sum_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fis_X_mul, fis_pderiv_left]

/-- `⟪E^{col}_{ij} f, g⟫ = ⟪f, E^{col}_{ji} g⟫`, by `fis_X_mul` and `fis_pderiv_left`. -/
theorem fis_Ecol (i j : Fin 3) (f g : R3) : fis (Ecol i j f) g = fis f (Ecol j i g) := by
  rw [Ecol_apply, Ecol_apply, fis_sum_left, fis_sum_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fis_X_mul, fis_pderiv_left]

/-- The entry `(j, i)` of the generic matrix is the variable `B_ji`. -/
theorem Bgen_apply (j i : Fin 3) : Bgen 3 j i = X (j, i) := rfl

set_option maxHeartbeats 400000 in
/-- `E^{row}_{ij} adj(B)_{kl} = -δ_{il} adj(B)_{kj}` for `i ≠ j`. By `Matrix.adjugate_fin_three`
and computation in each of the `81` cases. -/
theorem Erow_adj (i j k l : Fin 3) (hij : i ≠ j) :
    Erow i j ((Bgen 3).adjugate k l) = if l = i then -(Bgen 3).adjugate k j else 0 := by
  rw [Erow_apply, Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp (config := { decide := true }) [Bgen_apply, Fin.sum_univ_three, pderiv_X,
      Pi.single_apply] at hij ⊢ <;> ring

set_option maxHeartbeats 400000 in
/-- `E^{col}_{ij} adj(B)_{kl} = -δ_{ki} adj(B)_{jl}` for `i ≠ j`. By `Matrix.adjugate_fin_three`
and computation in each of the `81` cases. -/
theorem Ecol_adj (i j k l : Fin 3) (hij : i ≠ j) :
    Ecol i j ((Bgen 3).adjugate k l) = if k = i then -(Bgen 3).adjugate j l else 0 := by
  rw [Ecol_apply, Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp (config := { decide := true }) [Bgen_apply, Fin.sum_univ_three, pderiv_X,
      Pi.single_apply] at hij ⊢ <;> ring

/-- `E^{row}_{ij} det B = 0` for `i ≠ j`, by `Matrix.det_fin_three`. -/
theorem Erow_det (i j : Fin 3) (hij : i ≠ j) : Erow i j (Bgen 3).det = 0 := by
  rw [Erow_apply, Matrix.det_fin_three]
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [Bgen_apply, Fin.sum_univ_three, pderiv_X,
      Pi.single_apply] at hij ⊢ <;> ring

/-- `E^{col}_{ij} det B = 0` for `i ≠ j`, by `Matrix.det_fin_three`. -/
theorem Ecol_det (i j : Fin 3) (hij : i ≠ j) : Ecol i j (Bgen 3).det = 0 := by
  rw [Ecol_apply, Matrix.det_fin_three]
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [Bgen_apply, Fin.sum_univ_three, pderiv_X,
      Pi.single_apply] at hij ⊢ <;> ring

/-! ## Derivations that preserve the ideals `F_k` -/

section DerivIdeal

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- A derivation that maps a generating set of an ideal into the ideal preserves the ideal
(`Submodule.span_induction`, `Derivation.leibniz`). -/
theorem deriv_mem_span (D : Derivation ℂ A A) (S : Set A)
    (hS : ∀ s ∈ S, D s ∈ Ideal.span S) : ∀ x ∈ Ideal.span S, D x ∈ Ideal.span S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem s hs => exact hS s hs
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a b hb ihb =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ a ihb) (Ideal.mul_mem_right (D a) _ hb)

/-- A derivation that preserves `I` preserves `I^c` (induction on `c`,
`Submodule.mul_induction_on`, `Derivation.leibniz`). -/
theorem deriv_mem_pow (D : Derivation ℂ A A) (I : Ideal A) (hI : ∀ x ∈ I, D x ∈ I) :
    ∀ c : ℕ, ∀ x ∈ I ^ c, D x ∈ I ^ c := by
  intro c
  induction c with
  | zero =>
    intro x _
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ c ih =>
    intro x hx
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_mul ha (hI b hb))
        (by rw [mul_comm b (D a)]; exact Ideal.mul_mem_mul (ih a ha) hb)
    · rw [map_add]
      exact add_mem ha hb

/-- A derivation that preserves `I` and vanishes on `g` preserves `I · (g)`
(`Ideal.mem_mul_span_singleton`, `Derivation.leibniz`). -/
theorem deriv_mem_mul_span (D : Derivation ℂ A A) (I : Ideal A) (hI : ∀ x ∈ I, D x ∈ I)
    (g : A) (hg : D g = 0) : ∀ x ∈ I * Ideal.span {g}, D x ∈ I * Ideal.span {g} := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_mul_span_singleton.mp hx
  have e : D (z * g) = D z * g := by
    rw [Derivation.leibniz, hg, smul_zero, zero_add, smul_eq_mul, mul_comm g (D z)]
  rw [e]
  exact Ideal.mul_mem_mul (hI z hz) (Ideal.mem_span_singleton_self g)

/-- A derivation that preserves each `T e` preserves `⨆ e, T e` (`Submodule.iSup_induction`). -/
theorem deriv_mem_iSup (D : Derivation ℂ A A) (T : ℕ → Ideal A)
    (hT : ∀ e, ∀ x ∈ T e, D x ∈ T e) : ∀ x ∈ ⨆ e, T e, D x ∈ ⨆ e, T e := by
  intro x hx
  refine Submodule.iSup_induction (motive := fun x => D x ∈ ⨆ e, T e) T hx
    (fun e y hy => (le_iSup T e) (hT e y hy)) ?_ ?_
  · rw [map_zero]; exact zero_mem _
  · intro a b ha hb
    rw [map_add]
    exact add_mem ha hb

end DerivIdeal

/-- A derivation of `ℂ[B]` that maps the minors of size `2` into `𝔭` and vanishes on `det B`
preserves every `F_k` (`deriv_mem_span`, `deriv_mem_pow`, `deriv_mem_mul_span`, `deriv_mem_iSup`,
`Derivation.leibniz_pow`). -/
theorem deriv_mem_Fk (D : Derivation ℂ R3 R3)
    (hp : ∀ k l : Fin 3, D ((Bgen 3).adjugate k l) ∈ minorIdeal 3) (hd : D (Bgen 3).det = 0)
    (j : ℕ) : ∀ x ∈ Fk 3 j, D x ∈ Fk 3 j := by
  have hI : ∀ x ∈ minorIdeal 3, D x ∈ minorIdeal 3 := by
    refine deriv_mem_span D _ ?_
    rintro _ ⟨kl, rfl⟩
    exact hp kl.1 kl.2
  refine deriv_mem_iSup D (FkTerm 3 j) fun e => ?_
  refine deriv_mem_mul_span D _ (deriv_mem_pow D _ hI _) _ ?_
  rw [Derivation.leibniz_pow, hd, smul_zero, smul_zero]

/-- The entries of `adj(B)` lie in `𝔭`. -/
theorem adj_mem_minorIdeal (k l : Fin 3) : (Bgen 3).adjugate k l ∈ minorIdeal 3 :=
  Ideal.subset_span ⟨(k, l), rfl⟩

/-- `E^{row}_{ij}` preserves `F_m` for `i ≠ j` (`deriv_mem_Fk`, `Erow_adj`, `Erow_det`). -/
theorem Erow_mem_Fk (i j : Fin 3) (hij : i ≠ j) (m : ℕ) :
    ∀ x ∈ Fk 3 m, Erow i j x ∈ Fk 3 m := by
  refine deriv_mem_Fk _ (fun k l => ?_) (Erow_det i j hij) m
  rw [Erow_adj i j k l hij]
  split_ifs
  · exact neg_mem (adj_mem_minorIdeal _ _)
  · exact zero_mem _

/-- `E^{col}_{ij}` preserves `F_m` for `i ≠ j` (`deriv_mem_Fk`, `Ecol_adj`, `Ecol_det`). -/
theorem Ecol_mem_Fk (i j : Fin 3) (hij : i ≠ j) (m : ℕ) :
    ∀ x ∈ Fk 3 m, Ecol i j x ∈ Fk 3 m := by
  refine deriv_mem_Fk _ (fun k l => ?_) (Ecol_det i j hij) m
  rw [Ecol_adj i j k l hij]
  split_ifs
  · exact neg_mem (adj_mem_minorIdeal _ _)
  · exact zero_mem _

/-- If `det(B) h ∈ F_m` then `det(B) · D h ∈ F_m`, for a derivation `D` that preserves `F_m` and
vanishes on `det B` (`Derivation.leibniz`). -/
theorem deriv_colon (D : Derivation ℂ R3 R3) (hd : D (Bgen 3).det = 0) (m : ℕ)
    (hF : ∀ x ∈ Fk 3 m, D x ∈ Fk 3 m) (h : R3) (hh : (Bgen 3).det * h ∈ Fk 3 m) :
    (Bgen 3).det * D h ∈ Fk 3 m := by
  have := hF _ hh
  rwa [Derivation.leibniz, hd, smul_zero, add_zero, smul_eq_mul] at this

/-! ## Invariance under row and column operations -/

section Flow

variable {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]

/-- `(f ∘ g)(t) = f(g(t))` for a polynomial map `g : K → K^{3×3}` (induction on `f`). -/
theorem eval_aeval (g : Fin 3 × Fin 3 → Polynomial K) (t : K) (f : R3) :
    Polynomial.eval t (aeval g f) = aeval (fun r => Polynomial.eval t (g r)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, Polynomial.algebraMap_apply, Polynomial.eval_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp, aeval_X, aeval_X]

/-- The chain rule `d/dt f(g(t)) = ∑_s (∂f/∂B_s)(g(t)) g_s'(t)` (induction on `f`,
`Polynomial.derivative_mul`, `Derivation.leibniz`). -/
theorem derivative_aeval (g : Fin 3 × Fin 3 → Polynomial K) (f : R3) :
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

/-- If `vf c` vanishes on `f` and the coefficients `c` are constant along the substitution
`B ↦ B + t c(B)`, then `f(M + t c(M)) = f(M)`. Proof: `t ↦ f(M + t c(M))` has derivative
`(vf c f)(M + t c(M)) = 0` (`derivative_aeval`), hence is constant
(`Polynomial.eq_C_of_derivative_eq_zero`), and `eval_aeval` evaluates it at `t` and at `0`. -/
theorem aeval_flow (c : Fin 3 × Fin 3 → R3) (f : R3) (hf : vf c f = 0) (M : Fin 3 × Fin 3 → K)
    (hc : ∀ s, aeval (fun r => Polynomial.C (M r) + Polynomial.X * Polynomial.C (aeval M (c r)))
      (c s) = Polynomial.C (aeval M (c s))) (t : K) :
    aeval (fun r => M r + t * aeval M (c r)) f = aeval M f := by
  set g : Fin 3 × Fin 3 → Polynomial K :=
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

/-- If `E^{row}_{ij} f = 0` with `i ≠ j`, then `f` is invariant under adding `t` times row `i` to
row `j` (`aeval_flow`; row `i` does not change along the substitution). -/
theorem aeval_rowop (i j : Fin 3) (hij : i ≠ j) (f : R3) (hf : Erow i j f = 0)
    (M : Fin 3 × Fin 3 → K) (t : K) :
    aeval (fun r => M r + if r.1 = j then t * M (i, r.2) else 0) f = aeval M f := by
  have e : (fun r => M r + if r.1 = j then t * M (i, r.2) else 0) =
      fun r => M r + t * aeval M (if r.1 = j then X (i, r.2) else 0 : R3) := by
    funext r
    split_ifs <;> simp
  rw [e]
  refine aeval_flow (fun s => if s.1 = j then X (i, s.2) else 0) f hf M ?_ t
  intro s
  split_ifs with hs
  · simp [hij]
  · simp

/-- If `E^{col}_{ij} f = 0` with `i ≠ j`, then `f` is invariant under adding `t` times column `i`
to column `j` (`aeval_flow`; column `i` does not change along the substitution). -/
theorem aeval_colop (i j : Fin 3) (hij : i ≠ j) (f : R3) (hf : Ecol i j f = 0)
    (M : Fin 3 × Fin 3 → K) (t : K) :
    aeval (fun r => M r + if r.2 = j then t * M (r.1, i) else 0) f = aeval M f := by
  have e : (fun r => M r + if r.2 = j then t * M (r.1, i) else 0) =
      fun r => M r + t * aeval M (if r.2 = j then X (r.1, i) else 0 : R3) := by
    funext r
    split_ifs <;> simp
  rw [e]
  refine aeval_flow (fun s => if s.2 = j then X (s.1, i) else 0) f hf M ?_ t
  intro s
  split_ifs with hs
  · simp [hij]
  · simp

end Flow

/-! ## Torus weights -/

/-- The weights of the diagonal torus of `GL_3 × GL_3` acting on `ℂ[B]`: pairs (row weight,
column weight). -/
abbrev WtM := (Fin 3 → ℕ) × (Fin 3 → ℕ)

/-- The weight `(e_i, e_j)` of the variable `B_ij`. -/
def wt (s : Fin 3 × Fin 3) : WtM := (Pi.single s.1 1, Pi.single s.2 1)

/-- The row weight of a monomial is the vector of its row degrees (`Finsupp.weight_apply`). -/
theorem weight_fst (d : Fin 3 × Fin 3 →₀ ℕ) (k : Fin 3) :
    (Finsupp.weight wt d).1 k = ∑ l, d (k, l) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype d (fun i c => c • wt i) (by simp)]
  rw [Prod.fst_sum, Finset.sum_apply, Fintype.sum_prod_type, Fintype.sum_eq_single k]
  · simp [wt]
  · intro x hx
    simp [wt, Ne.symm hx]

/-- There are finitely many monomials of a given weight: their total degree is fixed
(`weight_fst`, `Finsupp.finite_of_nat_weight_eq`). -/
theorem finite_weight (w : WtM) : {d : Fin 3 × Fin 3 →₀ ℕ | Finsupp.weight wt d = w}.Finite := by
  refine (Finsupp.finite_of_nat_weight_eq (fun _ => 1) (fun _ => one_ne_zero) (∑ k, w.1 k)).subset ?_
  intro d hd
  change Finsupp.weight wt d = w at hd
  change Finsupp.weight (fun _ => 1) d = ∑ k, w.1 k
  rw [← hd]
  simp only [weight_fst]
  rw [Finsupp.weight_apply, Finsupp.sum_fintype d (fun i c => c • (1 : ℕ)) (by simp),
    Fintype.sum_prod_type]
  simp

/-- Each weight space of `ℂ[B]` is finite-dimensional (`finite_weight`, `basisRestrictSupport`). -/
instance finiteDimensional_weight (w : WtM) :
    FiniteDimensional ℂ (weightedHomogeneousSubmodule ℂ wt w) := by
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  have := (finite_weight w).to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport ℂ {d | Finsupp.weight wt d = w})

/-- `B_s` has weight `wt s`. -/
theorem isWH_X (s : Fin 3 × Fin 3) : IsWeightedHomogeneous wt (X s : R3) (wt s) :=
  isWeightedHomogeneous_X ℂ wt s

/-- `B_a B_b` has weight `wt a + wt b`. -/
theorem isWH_XX (a b : Fin 3 × Fin 3) (w : WtM) (h : wt a + wt b = w) :
    IsWeightedHomogeneous wt (X a * X b : R3) w := by
  rw [← h]; exact (isWH_X a).mul (isWH_X b)

/-- `B_a B_b B_c` has weight `wt a + wt b + wt c`. -/
theorem isWH_XXX (a b c : Fin 3 × Fin 3) (w : WtM) (h : wt a + wt b + wt c = w) :
    IsWeightedHomogeneous wt (X a * X b * X c : R3) w := by
  rw [← h]; exact ((isWH_X a).mul (isWH_X b)).mul (isWH_X c)

/-- Each entry of `adj(B)` is a weight vector (`Matrix.adjugate_fin_three`, `isWH_XX`). -/
theorem adj_isWH (k l : Fin 3) : ∃ w, IsWeightedHomogeneous wt ((Bgen 3).adjugate k l) w := by
  have key1 : ∀ a b c d : Fin 3 × Fin 3, wt c + wt d = wt a + wt b →
      ∃ w, IsWeightedHomogeneous wt (X a * X b - X c * X d : R3) w :=
    fun a b c d h => ⟨_, (isWH_XX a b _ rfl).sub (isWH_XX c d _ h)⟩
  rw [Matrix.adjugate_fin_three]
  fin_cases k <;> fin_cases l <;> simp [Bgen_apply, -Prod.exists, neg_add_eq_sub] <;>
  (refine key1 _ _ _ _ ?_; ext k <;> fin_cases k <;> rfl)

/-- `det B` has weight `((1, 1, 1), (1, 1, 1))` (`Matrix.det_fin_three`, `isWH_XXX`). -/
theorem det_isWH : IsWeightedHomogeneous wt (Bgen 3).det ((fun _ => 1), (fun _ => 1)) := by
  rw [Matrix.det_fin_three]
  simp only [Bgen_apply]
  refine (((((isWH_XXX _ _ _ _ (by decide)).sub (isWH_XXX _ _ _ _ (by decide))).sub
    (isWH_XXX _ _ _ _ (by decide))).add (isWH_XXX _ _ _ _ (by decide))).add
    (isWH_XXX _ _ _ _ (by decide))).sub (isWH_XXX _ _ _ _ (by decide))

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Powers of a homogeneous ideal are homogeneous (`Ideal.IsHomogeneous.mul`). -/
theorem isHomogeneous_pow {I : Ideal R3} (hI : I.IsHomogeneous (weightedHomogeneousSubmodule ℂ wt))
    (c : ℕ) : (I ^ c).IsHomogeneous (weightedHomogeneousSubmodule ℂ wt) := by
  induction c with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Ideal.IsHomogeneous.top _
  | succ c ih =>
    rw [pow_succ]
    exact ih.mul hI

/-- `𝔭` is homogeneous (`Ideal.homogeneous_span`, `adj_isWH`). -/
theorem minorIdeal_homogeneous :
    (minorIdeal 3).IsHomogeneous (weightedHomogeneousSubmodule ℂ wt) := by
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨kl, rfl⟩
  obtain ⟨w, hw⟩ := adj_isWH kl.1 kl.2
  exact ⟨w, hw⟩

/-- `F_k` is homogeneous for the torus weights (`Ideal.IsHomogeneous.iSup`,
`minorIdeal_homogeneous`, `isHomogeneous_pow`, `det_isWH`). -/
theorem Fk_homogeneous (m : ℕ) :
    (Fk 3 m).IsHomogeneous (weightedHomogeneousSubmodule ℂ wt) := by
  refine Ideal.IsHomogeneous.iSup fun e => ?_
  refine (isHomogeneous_pow minorIdeal_homogeneous _).mul (Ideal.homogeneous_span _ _ ?_)
  rintro _ rfl
  exact ⟨_, det_isWH.pow e⟩

/-- The weighted homogeneous components of an element of `F_k` lie in `F_k`
(`weightedHomogeneousComponent_mem_of_mem`, `Fk_homogeneous`). -/
theorem comp_mem_Fk {m : ℕ} {f : R3} (hf : f ∈ Fk 3 m) (w : WtM) :
    weightedHomogeneousComponent wt w f ∈ Fk 3 m :=
  weightedHomogeneousComponent_mem_of_mem ℂ wt (Fk_homogeneous m) hf w

/-- If all weighted homogeneous components of `f` lie in `F_k`, then `f ∈ F_k`
(`mem_iff_weightedHomogeneousComponent_mem`, `Fk_homogeneous`). -/
theorem mem_Fk_of_comp {m : ℕ} {f : R3}
    (hf : ∀ w : WtM, weightedHomogeneousComponent wt w f ∈ Fk 3 m) : f ∈ Fk 3 m :=
  (mem_iff_weightedHomogeneousComponent_mem ℂ wt (Fk_homogeneous m) f).mpr hf

/-- For `p` of weight `u`, the component of weight `u + w` of `p q` is `p` times the component of
weight `w` of `q` (`coeff_mul`, `coeff_weightedHomogeneousComponent`, cancellation in `ℕ³ × ℕ³`). -/
theorem comp_mul_of_isWH {p : R3} {u : WtM} (hp : IsWeightedHomogeneous wt p u) (q : R3) (w : WtM) :
    weightedHomogeneousComponent wt (u + w) (p * q) = p * weightedHomogeneousComponent wt w q := by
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
theorem det_comp_mem {m : ℕ} {f : R3} (hf : (Bgen 3).det * f ∈ Fk 3 m) (w : WtM) :
    (Bgen 3).det * weightedHomogeneousComponent wt w f ∈ Fk 3 m := by
  rw [← comp_mul_of_isWH det_isWH]
  exact comp_mem_Fk hf _

/-- If `f` has weight `w` and `w'' + wt s = w + wt s'`, then `B_{s'} ∂f/∂B_s` has weight `w''`
(`coeff_X_mul'`, `coeff_pderiv`, `Finsupp.weight_single`). -/
theorem isWH_X_mul_pderiv {f : R3} {w w'' : WtM} (hf : IsWeightedHomogeneous wt f w)
    (s s' : Fin 3 × Fin 3) (h : w'' + wt s = w + wt s') :
    IsWeightedHomogeneous wt (X s' * pderiv s f) w'' := by
  classical
  intro m hm
  rw [coeff_X_mul'] at hm
  split_ifs at hm with hs
  · rw [coeff_pderiv] at hm
    have h1 := hf (left_ne_zero_of_mul hm)
    have hle : Finsupp.single s' 1 ≤ m := Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs))
    obtain ⟨n, rfl⟩ : ∃ n, m = n + Finsupp.single s' 1 :=
      ⟨m - Finsupp.single s' 1, (tsub_add_cancel_of_le hle).symm⟩
    rw [add_tsub_cancel_right] at h1
    apply add_right_cancel (b := wt s)
    rw [h, ← h1, map_add, map_add, Finsupp.weight_single, Finsupp.weight_single, one_smul,
      one_smul]
    abel
  · exact absurd rfl hm

/-- If `f` has weight `w` and no monomial of `f` contains row `s.1` (`w.1 s.1 = 0`), then
`∂f/∂B_s = 0` (`coeff_pderiv`). -/
theorem pderiv_eq_zero_of_isWH {f : R3} {w : WtM} (hf : IsWeightedHomogeneous wt f w)
    (s : Fin 3 × Fin 3) (h0 : w.1 s.1 = 0) : pderiv s f = 0 := by
  ext m
  rw [coeff_pderiv, coeff_zero]
  by_contra hm
  have h1 := hf (left_ne_zero_of_mul hm)
  have h2 := congrArg (fun v : WtM => v.1 s.1) h1
  simp only [map_add, Finsupp.weight_single, one_smul, Prod.fst_add, Pi.add_apply, wt,
    Pi.single_eq_same] at h2
  omega

/-- If `f` has weight `w` and no monomial of `f` contains column `s.2` (`w.2 s.2 = 0`), then
`∂f/∂B_s = 0` (`coeff_pderiv`). -/
theorem pderiv_eq_zero_of_isWH' {f : R3} {w : WtM} (hf : IsWeightedHomogeneous wt f w)
    (s : Fin 3 × Fin 3) (h0 : w.2 s.2 = 0) : pderiv s f = 0 := by
  ext m
  rw [coeff_pderiv, coeff_zero]
  by_contra hm
  have h1 := hf (left_ne_zero_of_mul hm)
  have h2 := congrArg (fun v : WtM => v.2 s.2) h1
  simp only [map_add, Finsupp.weight_single, one_smul, Prod.snd_add, Pi.add_apply, wt,
    Pi.single_eq_same] at h2
  omega

/-- The measure `μ(a, b) = a_1 + 2 a_2 + b_1 + 2 b_2`; the raising operators decrease it. -/
def μ (w : WtM) : ℕ := w.1 1 + 2 * w.1 2 + w.2 1 + 2 * w.2 2

/-- The weight `(a + e_i - e_j, b)`. -/
def shiftRow (i j : Fin 3) (w : WtM) : WtM := (w.1 + Pi.single i 1 - Pi.single j 1, w.2)

/-- The weight `(a, b + e_i - e_j)`. -/
def shiftCol (i j : Fin 3) (w : WtM) : WtM := (w.1, w.2 + Pi.single i 1 - Pi.single j 1)

/-- `(a + e_i - e_j) + e_j = a + e_i` when `a_j ≥ 1` and `i ≠ j`. -/
theorem shift_add (a : Fin 3 → ℕ) (i j : Fin 3) (hij : i ≠ j) (h : 1 ≤ a j) :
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
theorem shiftRow_add (i j l : Fin 3) (hij : i ≠ j) (w : WtM) (h : 1 ≤ w.1 j) :
    shiftRow i j w + wt (j, l) = w + wt (i, l) := by
  refine Prod.ext ?_ rfl
  show w.1 + Pi.single i 1 - Pi.single j 1 + Pi.single j 1 = w.1 + Pi.single i 1
  exact shift_add w.1 i j hij h

/-- `shiftCol i j w + wt (l, j) = w + wt (l, i)` when `w.2 j ≥ 1` (`shift_add`). -/
theorem shiftCol_add (i j l : Fin 3) (hij : i ≠ j) (w : WtM) (h : 1 ≤ w.2 j) :
    shiftCol i j w + wt (l, j) = w + wt (l, i) := by
  refine Prod.ext rfl ?_
  show w.2 + Pi.single i 1 - Pi.single j 1 + Pi.single j 1 = w.2 + Pi.single i 1
  exact shift_add w.2 i j hij h

/-- For `i ≠ j`, `E^{row}_{ij}` maps a vector of weight `(a, b)` to `0` or to a vector of weight
`(a + e_i - e_j, b)` with `a_j ≥ 1` (`pderiv_eq_zero_of_isWH`, `isWH_X_mul_pderiv`,
`shiftRow_add`). -/
theorem Erow_isWH {f : R3} {w : WtM} (hf : IsWeightedHomogeneous wt f w) (i j : Fin 3)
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
theorem Ecol_isWH {f : R3} {w : WtM} (hf : IsWeightedHomogeneous wt f w) (i j : Fin 3)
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

/-- `μ(a + e_i - e_j, b) < μ(a, b)` for `i < j` and `a_j ≥ 1`. -/
theorem μ_shiftRow (i j : Fin 3) (hij : i < j) (w : WtM) (h : 1 ≤ w.1 j) :
    μ (shiftRow i j w) < μ w := by
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [μ, shiftRow] at h ⊢ <;> omega

/-- `μ(a, b + e_i - e_j) < μ(a, b)` for `i < j` and `b_j ≥ 1`. -/
theorem μ_shiftCol (i j : Fin 3) (hij : i < j) (w : WtM) (h : 1 ≤ w.2 j) :
    μ (shiftCol i j w) < μ w := by
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [μ, shiftCol] at h ⊢ <;> omega

/-- The lowering operator `E^{row}_{ji}` maps weight `(a + e_i - e_j, b)` to `(a, b)`
(`isWH_X_mul_pderiv`, `shiftRow_add`). -/
theorem Erow_isWH_back {f : R3} {w : WtM} (i j : Fin 3) (hij : i ≠ j) (h1 : 1 ≤ w.1 j)
    (hf : IsWeightedHomogeneous wt f (shiftRow i j w)) :
    IsWeightedHomogeneous wt (Erow j i f) w := by
  rw [Erow_apply]
  exact IsWeightedHomogeneous.sum _ _ _ fun l _ => isWH_X_mul_pderiv hf (i, l) (j, l)
    (shiftRow_add i j l hij w h1).symm

/-- The lowering operator `E^{col}_{ji}` maps weight `(a, b + e_i - e_j)` to `(a, b)`
(`isWH_X_mul_pderiv`, `shiftCol_add`). -/
theorem Ecol_isWH_back {f : R3} {w : WtM} (i j : Fin 3) (hij : i ≠ j) (h1 : 1 ≤ w.2 j)
    (hf : IsWeightedHomogeneous wt f (shiftCol i j w)) :
    IsWeightedHomogeneous wt (Ecol j i f) w := by
  rw [Ecol_apply]
  exact IsWeightedHomogeneous.sum _ _ _ fun l _ => isWH_X_mul_pderiv hf (l, i) (l, j)
    (shiftCol_add i j l hij w h1).symm

/-! ## Highest weight vectors -/

/-- The field of fractions of `ℂ[B]`. -/
abbrev KF := FractionRing R3

/-- The entry `B_s` of the generic matrix, in the field of fractions. -/
def xK (s : Fin 3 × Fin 3) : KF := algebraMap R3 KF (X s)

/-- Add `t` times row `i` to row `j` of the matrix `M`. -/
def rowop (i j : Fin 3) (t : KF) (M : Fin 3 × Fin 3 → KF) : Fin 3 × Fin 3 → KF :=
  fun r => M r + if r.1 = j then t * M (i, r.2) else 0

/-- Add `t` times column `i` to column `j` of the matrix `M`. -/
def colop (i j : Fin 3) (t : KF) (M : Fin 3 × Fin 3 → KF) : Fin 3 × Fin 3 → KF :=
  fun r => M r + if r.2 = j then t * M (r.1, i) else 0

/-- The diagonal matrix with diagonal `δ`. -/
def diagM (δ : Fin 3 → KF) : Fin 3 × Fin 3 → KF := fun r => if r.1 = r.2 then δ r.1 else 0

/-- **Gaussian elimination.** For a `3 × 3` matrix `x` with `x_00 ≠ 0` and
`x_00 x_11 - x_01 x_10 ≠ 0`, the row operations `(0 → 1)`, `(0 → 2)`, `(1 → 2)` and the column
operations `(0 → 1)`, `(0 → 2)`, `(1 → 2)` with the coefficients shown give
`diag(x_00, (x_00 x_11 - x_01 x_10)/x_00, det x/(x_00 x_11 - x_01 x_10))`. By computation of the
nine entries (`field_simp`, `ring`). -/
theorem elim_eq (x : Fin 3 × Fin 3 → KF) (h0 : x (0,0) ≠ 0)
    (hΔ : x (0,0) * x (1,1) - x (0,1) * x (1,0) ≠ 0) :
    colop 1 2 (-(x (0,0) * x (1,2) - x (1,0) * x (0,2)) / (x (0,0) * x (1,1) - x (0,1) * x (1,0)))
      (rowop 1 2 (-(x (0,0) * x (2,1) - x (2,0) * x (0,1)) / (x (0,0) * x (1,1) - x (0,1) * x (1,0)))
        (colop 0 2 (-x (0,2) / x (0,0)) (colop 0 1 (-x (0,1) / x (0,0))
          (rowop 0 2 (-x (2,0) / x (0,0)) (rowop 0 1 (-x (1,0) / x (0,0)) x))))) =
    diagM ![x (0,0), (x (0,0) * x (1,1) - x (0,1) * x (1,0)) / x (0,0),
      (x (0,0) * x (1,1) * x (2,2) - x (0,0) * x (1,2) * x (2,1) - x (0,1) * x (1,0) * x (2,2) +
        x (0,1) * x (1,2) * x (2,0) + x (0,2) * x (1,0) * x (2,1) - x (0,2) * x (1,1) * x (2,0)) /
        (x (0,0) * x (1,1) - x (0,1) * x (1,0))] := by
  have hΔ' : x (0,0) * x (1,1) - x (1,0) * x (0,1) ≠ 0 := by rwa [mul_comm (x (1,0))]
  funext r
  rcases r with ⟨k, l⟩
  fin_cases k <;> fin_cases l <;> simp [rowop, colop, diagM] <;> field_simp <;> ring

/-- `z` is a highest weight vector: the six raising operators
`E^{row}_{01}, E^{row}_{02}, E^{row}_{12}, E^{col}_{01}, E^{col}_{02}, E^{col}_{12}` vanish on `z`. -/
def IsHWV (z : R3) : Prop :=
  Erow 0 1 z = 0 ∧ Erow 0 2 z = 0 ∧ Erow 1 2 z = 0 ∧ Ecol 0 1 z = 0 ∧ Ecol 0 2 z = 0 ∧
    Ecol 1 2 z = 0

/-- `aeval_rowop` for `rowop`. -/
theorem aeval_rowop' (i j : Fin 3) (hij : i ≠ j) {z : R3} (hz : Erow i j z = 0)
    (M : Fin 3 × Fin 3 → KF) (t : KF) : aeval (rowop i j t M) z = aeval M z :=
  aeval_rowop i j hij z hz M t

/-- `aeval_colop` for `colop`. -/
theorem aeval_colop' (i j : Fin 3) (hij : i ≠ j) {z : R3} (hz : Ecol i j z = 0)
    (M : Fin 3 × Fin 3 → KF) (t : KF) : aeval (colop i j t M) z = aeval M z :=
  aeval_colop i j hij z hz M t

/-- A highest weight vector is invariant under the six elimination steps of `elim_eq`
(`aeval_rowop'`, `aeval_colop'`). -/
theorem aeval_elim {z : R3} (hz : IsHWV z) (M : Fin 3 × Fin 3 → KF) (t1 t2 t3 t4 t5 t6 : KF) :
    aeval (colop 1 2 t6 (rowop 1 2 t5 (colop 0 2 t4 (colop 0 1 t3 (rowop 0 2 t2
      (rowop 0 1 t1 M)))))) z = aeval M z := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hz
  rw [aeval_colop' 1 2 (by decide) h6, aeval_rowop' 1 2 (by decide) h3,
    aeval_colop' 0 2 (by decide) h5, aeval_colop' 0 1 (by decide) h4,
    aeval_rowop' 0 2 (by decide) h2, aeval_rowop' 0 1 (by decide) h1]

/-- The exponent vector of the diagonal monomial `B_00^{a_0} B_11^{a_1} B_22^{a_2}`. -/
def diagExp (a : Fin 3 → ℕ) : Fin 3 × Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun r => if r.1 = r.2 then a r.1 else 0

/-- The entries of `diagExp a`. -/
theorem diagExp_apply (a : Fin 3 → ℕ) (r : Fin 3 × Fin 3) :
    diagExp a r = if r.1 = r.2 then a r.1 else 0 := by
  simp [diagExp]

/-- A monomial of row weight `a` with no off-diagonal variable is
`B_00^{a_0} B_11^{a_1} B_22^{a_2}` (`weight_fst`). -/
theorem eq_diagExp {d : Fin 3 × Fin 3 →₀ ℕ} {w : WtM} (hd : Finsupp.weight wt d = w)
    (h : ∀ r : Fin 3 × Fin 3, r.1 ≠ r.2 → d r = 0) : d = diagExp w.1 := by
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

/-- The value of a weight vector `z` of row weight `a` at `diag(δ_0, δ_1, δ_2)` is
`c δ_0^{a_0} δ_1^{a_1} δ_2^{a_2}`, with `c` the coefficient of `B_00^{a_0} B_11^{a_1} B_22^{a_2}` in
`z`: the other monomials of `z` contain an off-diagonal variable (`eval₂_eq'`, `eq_diagExp`). -/
theorem aeval_diagM {z : R3} {w : WtM} (hz : IsWeightedHomogeneous wt z w) (δ : Fin 3 → KF) :
    aeval (diagM δ) z =
      algebraMap ℂ KF (coeff (diagExp w.1) z) * (δ 0 ^ w.1 0 * δ 1 ^ w.1 1 * δ 2 ^ w.1 2) := by
  classical
  rw [aeval_def, eval₂_eq']
  rw [Finset.sum_eq_single (diagExp w.1)]
  · congr 1
    rw [Fintype.prod_prod_type, Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three,
      Fin.prod_univ_three]
    simp [diagM, diagExp_apply]
  · intro d hd hne
    have hw := hz (mem_support_iff.mp hd)
    have hex : ∃ r : Fin 3 × Fin 3, r.1 ≠ r.2 ∧ d r ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (eq_diagExp hw hc)
    obtain ⟨r, hr, hdr⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ r), mul_zero]
    rw [diagM, if_neg hr, zero_pow hdr]
  · intro hn
    rw [notMem_support_iff.mp hn, map_zero, zero_mul]

/-- The value of `z` at the generic matrix, in the field of fractions, is the image of `z`
(`MvPolynomial.comp_aeval`, `aeval_X_left`). -/
theorem aeval_xK (z : R3) : aeval xK z = algebraMap R3 KF z := by
  have h := MvPolynomial.comp_aeval (R := ℂ) (X : Fin 3 × Fin 3 → R3)
    (IsScalarTower.toAlgHom ℂ R3 KF)
  have h2 := congrArg (fun φ : R3 →ₐ[ℂ] KF => φ z) h
  simp only [AlgHom.comp_apply, aeval_X_left, AlgHom.id_apply,
    IsScalarTower.coe_toAlgHom'] at h2
  exact h2.symm

/-- The leading principal minor `Δ = B_00 B_11 - B_01 B_10` of size `2`. -/
def Δ2 : R3 := X (0,0) * X (1,1) - X (0,1) * X (1,0)

/-- `Δ = adj(B)_{22}` (`Matrix.adjugate_fin_three`). -/
theorem Δ2_eq_adj : Δ2 = (Bgen 3).adjugate 2 2 := by
  rw [Matrix.adjugate_fin_three]
  simp [Δ2, Bgen_apply]

/-- `det B` written out (`Matrix.det_fin_three`). -/
theorem det_eq : (Bgen 3).det = X (0,0) * X (1,1) * X (2,2) - X (0,0) * X (1,2) * X (2,1) -
    X (0,1) * X (1,0) * X (2,2) + X (0,1) * X (1,2) * X (2,0) + X (0,2) * X (1,0) * X (2,1) -
      X (0,2) * X (1,1) * X (2,0) := by
  rw [Matrix.det_fin_three]
  simp [Bgen_apply]

/-- `Δ ≠ 0`: its value at the identity matrix is `1`. -/
theorem Δ2_ne_zero : Δ2 ≠ 0 := by
  intro h
  have := congrArg (eval fun r : Fin 3 × Fin 3 => if r.1 = r.2 then (1 : ℂ) else 0) h
  simp [Δ2] at this

/-- `B_00 ≠ 0`. -/
theorem X00_ne_zero : (X (0,0) : R3) ≠ 0 := X_ne_zero _

/-- **A highest weight vector `z` of weight `(a, b)` satisfies
`z · B_00^{a_1} Δ^{a_2} = c · B_00^{a_0} Δ^{a_1} det(B)^{a_2}`**, with `c` the coefficient of
`B_00^{a_0} B_11^{a_1} B_22^{a_2}` in `z`. Proof: in the field of fractions, `z(B)` is unchanged by
the elimination steps of `elim_eq` (`aeval_elim`), which bring `B` to
`diag(B_00, Δ/B_00, det(B)/Δ)`, and `aeval_diagM` evaluates `z` there; `aeval_xK`,
`IsFractionRing.injective`. -/
theorem hwv_identity {z : R3} {w : WtM} (hz : IsWeightedHomogeneous wt z w) (hE : IsHWV z) :
    z * X (0,0) ^ w.1 1 * Δ2 ^ w.1 2 =
      C (coeff (diagExp w.1) z) * X (0,0) ^ w.1 0 * Δ2 ^ w.1 1 * (Bgen 3).det ^ w.1 2 := by
  have hinj := IsFractionRing.injective R3 KF
  have hx0 : xK (0,0) ≠ 0 := (map_ne_zero_iff _ hinj).mpr (X_ne_zero _)
  have hΔK : algebraMap R3 KF Δ2 = xK (0,0) * xK (1,1) - xK (0,1) * xK (1,0) := by
    simp [Δ2, xK]
  have hΔ : xK (0,0) * xK (1,1) - xK (0,1) * xK (1,0) ≠ 0 := by
    rw [← hΔK]; exact (map_ne_zero_iff _ hinj).mpr Δ2_ne_zero
  have hdK : algebraMap R3 KF (Bgen 3).det =
      xK (0,0) * xK (1,1) * xK (2,2) - xK (0,0) * xK (1,2) * xK (2,1) -
        xK (0,1) * xK (1,0) * xK (2,2) + xK (0,1) * xK (1,2) * xK (2,0) +
        xK (0,2) * xK (1,0) * xK (2,1) - xK (0,2) * xK (1,1) * xK (2,0) := by
    rw [det_eq]; simp [xK]
  have key := aeval_elim hE xK
    (-xK (1,0) / xK (0,0)) (-xK (2,0) / xK (0,0)) (-xK (0,1) / xK (0,0)) (-xK (0,2) / xK (0,0))
    (-(xK (0,0) * xK (2,1) - xK (2,0) * xK (0,1)) / (xK (0,0) * xK (1,1) - xK (0,1) * xK (1,0)))
    (-(xK (0,0) * xK (1,2) - xK (1,0) * xK (0,2)) / (xK (0,0) * xK (1,1) - xK (0,1) * xK (1,0)))
  rw [elim_eq xK hx0 hΔ, aeval_diagM hz, aeval_xK] at key
  have hC : algebraMap R3 KF (C (coeff (diagExp w.1) z)) =
      algebraMap ℂ KF (coeff (diagExp w.1) z) := by
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  apply hinj
  simp only [map_mul, map_pow]
  rw [← key, hΔK, hdK, hC]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [div_pow, div_pow]
  field_simp
  simp only [xK]
  ring

/-- **The form of a highest weight vector**: `z = c · B_00^p Δ^q det(B)^r`. Proof: by
`hwv_identity`. If `c = 0` then `z = 0`. If `c ≠ 0`, then `a_1 ≤ a_0`: otherwise cancel
`B_00^{a_0}` and evaluate at a matrix with `B_00 = 0`, `Δ = -1`, `det B = -1`; and `a_2 ≤ a_1`:
otherwise cancel `Δ^{a_1}` and evaluate at a matrix with `B_00 = 1`, `Δ = 0`, `det B = -1`. Then
the identity is divided by `B_00^{a_1} Δ^{a_2}` (`pow_sub_mul_pow`). -/
theorem hwv_form {z : R3} {w : WtM} (hz : IsWeightedHomogeneous wt z w) (hE : IsHWV z) :
    ∃ (c : ℂ) (p q r : ℕ), z = C c * X (0,0) ^ p * Δ2 ^ q * (Bgen 3).det ^ r := by
  have hid := hwv_identity hz hE
  set c := coeff (diagExp w.1) z
  set a0 := w.1 0
  set a1 := w.1 1
  set a2 := w.1 2
  by_cases hc : c = 0
  · refine ⟨0, 0, 0, 0, ?_⟩
    rw [hc, C_0, zero_mul, zero_mul, zero_mul] at hid
    have hne : (X (0,0) : R3) ^ a1 * Δ2 ^ a2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ X00_ne_zero) (pow_ne_zero _ Δ2_ne_zero)
    rw [mul_assoc] at hid
    rw [C_0, zero_mul, zero_mul, zero_mul]
    exact (mul_eq_zero.mp hid).resolve_right hne
  · have h10 : a1 ≤ a0 := by
      by_contra hlt
      push Not at hlt
      obtain ⟨e, he⟩ : ∃ e, a1 = a0 + (e + 1) := ⟨a1 - a0 - 1, by omega⟩
      have h2 : X (0,0) ^ a0 * (z * X (0,0) ^ (e + 1) * Δ2 ^ a2) =
          X (0,0) ^ a0 * (C c * Δ2 ^ a1 * (Bgen 3).det ^ a2) := by
        calc X (0,0) ^ a0 * (z * X (0,0) ^ (e + 1) * Δ2 ^ a2) = z * X (0,0) ^ a1 * Δ2 ^ a2 := by
              rw [he, pow_add]; ring
          _ = C c * X (0,0) ^ a0 * Δ2 ^ a1 * (Bgen 3).det ^ a2 := hid
          _ = _ := by ring
      have h3 := mul_left_cancel₀ (pow_ne_zero _ X00_ne_zero) h2
      have h4 := congrArg (eval fun r : Fin 3 × Fin 3 =>
        ![![(0 : ℂ), 1, 0], ![1, 0, 0], ![0, 0, 1]] r.1 r.2) h3
      rw [det_eq] at h4
      simp [Δ2] at h4
      exact hc h4
    have h21 : a2 ≤ a1 := by
      by_contra hlt
      push Not at hlt
      obtain ⟨e, he⟩ : ∃ e, a2 = a1 + (e + 1) := ⟨a2 - a1 - 1, by omega⟩
      have h2 : Δ2 ^ a1 * (z * X (0,0) ^ a1 * Δ2 ^ (e + 1)) =
          Δ2 ^ a1 * (C c * X (0,0) ^ a0 * (Bgen 3).det ^ a2) := by
        calc Δ2 ^ a1 * (z * X (0,0) ^ a1 * Δ2 ^ (e + 1)) = z * X (0,0) ^ a1 * Δ2 ^ a2 := by
              rw [he, pow_add]; ring
          _ = C c * X (0,0) ^ a0 * Δ2 ^ a1 * (Bgen 3).det ^ a2 := hid
          _ = _ := by ring
      have h3 := mul_left_cancel₀ (pow_ne_zero _ Δ2_ne_zero) h2
      have h4 := congrArg (eval fun r : Fin 3 × Fin 3 =>
        ![![(1 : ℂ), 1, 0], ![1, 1, 1], ![0, 1, 0]] r.1 r.2) h3
      rw [det_eq] at h4
      simp [Δ2] at h4
      exact hc h4
    refine ⟨c, a0 - a1, a1 - a2, a2, ?_⟩
    have hne : (X (0,0) : R3) ^ a1 * Δ2 ^ a2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ X00_ne_zero) (pow_ne_zero _ Δ2_ne_zero)
    refine mul_right_cancel₀ hne ?_
    rw [← mul_assoc, hid, ← pow_sub_mul_pow (X (0,0) : R3) h10, ← pow_sub_mul_pow Δ2 h21]
    ring

/-! ## An upper bound for the order: the substitution `B ↦ diag(1, t, t)` -/

/-- The substitution `B ↦ diag(1, t, t)`. -/
def psi : R3 →ₐ[ℂ] Polynomial ℂ :=
  aeval fun r => if r = (0, 0) then 1 else if r.1 = r.2 then Polynomial.X else 0

/-- The value of `psi` on `B_ab`. -/
theorem psi_X (a b : Fin 3) : psi (X (a, b)) =
    if (a, b) = (0, 0) then 1 else if a = b then Polynomial.X else 0 := by
  rw [psi, aeval_X]

/-- `psi (det B) = t^2` (`det_eq`). -/
theorem psi_det : psi (Bgen 3).det = Polynomial.X ^ 2 := by
  rw [det_eq]
  simp only [map_sub, map_add, map_mul, psi_X]
  simp
  ring

/-- `psi` maps the entries of `adj(B)` into `(t)` (`Matrix.adjugate_fin_three`). -/
theorem psi_adj (k l : Fin 3) : psi ((Bgen 3).adjugate k l) ∈ Ideal.span {Polynomial.X} := by
  rw [Matrix.adjugate_fin_three, Ideal.mem_span_singleton]
  fin_cases k <;> fin_cases l <;> simp [Bgen_apply, psi_X]

/-- `psi B_00 = 1`. -/
theorem psi_X00 : psi (X (0, 0)) = 1 := by simp [psi, aeval_X]

/-- `psi Δ = t`. -/
theorem psi_Δ2 : psi Δ2 = Polynomial.X := by simp [psi, Δ2, aeval_X]

/-- `psi` maps `F_m` into `(t^m)`: it maps `𝔭^{m - 2e} det(B)^e` into `(t)^{m-2e} (t^{2e})`
(`psi_adj`, `psi_det`). -/
theorem psi_Fk (m : ℕ) : Fk 3 m ≤ Ideal.comap psi (Ideal.span {Polynomial.X ^ m}) := by
  refine iSup_le fun e => Ideal.map_le_iff_le_comap.mp ?_
  rw [FkTerm, Ideal.map_mul, Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_pow, psi_det]
  have hmap : Ideal.map psi (minorIdeal 3) ≤ Ideal.span {(Polynomial.X : Polynomial ℂ)} := by
    rw [minorIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨kl, rfl⟩, rfl⟩
    exact psi_adj kl.1 kl.2
  calc _ ≤ Ideal.span {(Polynomial.X : Polynomial ℂ)} ^ (m - 2 * e) *
          Ideal.span {(Polynomial.X ^ 2) ^ e} :=
        Ideal.mul_mono_left (Ideal.pow_right_mono hmap _)
    _ = Ideal.span {(Polynomial.X : Polynomial ℂ) ^ (m - 2 * e + 2 * e)} := by
        rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton, ← pow_mul,
          ← pow_add]
    _ ≤ _ := by
        rw [Ideal.span_singleton_le_span_singleton]
        exact pow_dvd_pow _ (by omega)

/-- **A highest weight vector `z` with `det(B) z ∈ F_{k+2}` lies in `F_k`.** By `hwv_form`,
`z = c · B_00^p Δ^q det(B)^r`. Under `psi` (`psi_Fk`), `det(B) z` becomes `c t^{q+2r+2}`, which
lies in `(t^{k+2})`; so `c = 0` or `q + 2r ≥ k` (`Polynomial.natDegree_le_of_dvd`). In the second
case `z ∈ 𝔭^q det(B)^r ⊆ 𝔭^{k - 2r} det(B)^r ⊆ F_k`, since `Δ = adj(B)_{22} ∈ 𝔭`. -/
theorem hwv_mem {z : R3} {w : WtM} (hz : IsWeightedHomogeneous wt z w) (hE : IsHWV z) (k : ℕ)
    (hdz : (Bgen 3).det * z ∈ Fk 3 (k + 2)) : z ∈ Fk 3 k := by
  obtain ⟨c, p, q, r, rfl⟩ := hwv_form hz hE
  by_cases hc : c = 0
  · rw [hc, C_0, zero_mul, zero_mul, zero_mul]
    exact zero_mem _
  have h1 := psi_Fk (k + 2) hdz
  rw [Ideal.mem_comap, Ideal.mem_span_singleton] at h1
  have hval : psi ((Bgen 3).det * (C c * X (0, 0) ^ p * Δ2 ^ q * (Bgen 3).det ^ r)) =
      Polynomial.C c * Polynomial.X ^ (q + 2 * r + 2) := by
    simp only [map_mul, map_pow, psi_det, psi_X00, psi_Δ2, one_pow, mul_one, algHom_C,
      Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  rw [hval] at h1
  have h2 := Polynomial.natDegree_le_of_dvd h1
    (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero _ Polynomial.X_ne_zero))
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C_mul_X_pow _ _ hc] at h2
  refine (le_iSup (FkTerm 3 k) r) ?_
  show C c * X (0, 0) ^ p * Δ2 ^ q * (Bgen 3).det ^ r ∈
    minorIdeal 3 ^ (k - 2 * r) * Ideal.span {(Bgen 3).det ^ r}
  have hΔ : Δ2 ∈ minorIdeal 3 := by rw [Δ2_eq_adj]; exact adj_mem_minorIdeal 2 2
  have h3 : C c * X (0, 0) ^ p * Δ2 ^ q ∈ minorIdeal 3 ^ (k - 2 * r) := by
    refine Ideal.mul_mem_left _ _ ?_
    exact Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow hΔ q)
  exact Ideal.mul_mem_mul h3 (Ideal.mem_span_singleton_self _)

/-! ## Orthogonal decomposition

`MvPolynomial` already has a uniform structure (the coefficientwise one), so the inner product
space structure of the Fischer inner product is put on the type synonym `Fis`. -/

/-- `ℂ[B]` as a type synonym, for the Fischer inner product space structure. -/
def Fis : Type := MvPolynomial (Fin 3 × Fin 3) ℂ

instance : AddCommGroup Fis := inferInstanceAs (AddCommGroup R3)

instance : Module ℂ Fis := inferInstanceAs (Module ℂ R3)

/-- The Fischer inner product on `Fis` (`fisCore`). -/
@[instance_reducible]
def fisCoreF : InnerProductSpace.Core ℂ Fis := fisCore (σ := Fin 3 × Fin 3)

instance : NormedAddCommGroup Fis :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ Fis _ _ _ fisCoreF

instance : InnerProductSpace ℂ Fis := InnerProductSpace.ofCore fisCoreF.toCore

/-- The identity `ℂ[B] → Fis`. -/
def toF : R3 ≃ₗ[ℂ] Fis := LinearEquiv.refl ℂ R3

/-- **Orthogonal decomposition.** For a finite-dimensional subspace `Y` of `ℂ[B]`, every `f` is
`y + z` with `y ∈ Y` and `⟪u, z⟫ = 0` for all `u ∈ Y`, for the Fischer inner product
(`Submodule.exists_add_mem_mem_orthogonal`, `FiniteDimensional.complete`). -/
theorem orth_decomp (Y : Submodule ℂ R3) [FiniteDimensional ℂ Y] (f : R3) :
    ∃ y ∈ Y, ∃ z : R3, f = y + z ∧ ∀ u ∈ Y, fis u z = 0 := by
  set Y' : Submodule ℂ Fis := Y.map toF.toLinearMap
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
(`fis_conj_symm`, `fis_definite`). -/
theorem raise_eq_zero {k : ℕ} {w : WtM} {z : R3}
    (hz : ∀ u ∈ (Fk 3 k).restrictScalars ℂ ⊓ weightedHomogeneousSubmodule ℂ wt w, fis u z = 0)
    (E E' : R3 → R3) (hadj : fis (E z) (E z) = fis z (E' (E z)))
    (hY : E' (E z) ∈ Fk 3 k) (hw : IsWeightedHomogeneous wt (E' (E z)) w) : E z = 0 := by
  refine fis_definite _ ?_
  rw [hadj, ← fis_conj_symm, hz (E' (E z)) ⟨hY, hw⟩, map_zero]

/-- `det B ∈ F_2`: it is the summand `𝔭^0 det(B)^1`. -/
theorem det_mem_Fk2 : (Bgen 3).det ∈ Fk 3 2 := by
  refine (le_iSup (FkTerm 3 2) 1) ?_
  show (Bgen 3).det ∈ minorIdeal 3 ^ (2 - 2 * 1) * Ideal.span {(Bgen 3).det ^ 1}
  have h1 : (1 : R3) ∈ minorIdeal 3 ^ (2 - 2 * 1) := by simp [Ideal.one_eq_top]
  have h2 := Ideal.mul_mem_mul h1 (Ideal.mem_span_singleton_self ((Bgen 3).det ^ 1))
  simpa only [one_mul, pow_one] using h2

/-- **Induction on the weight.** If `f` has weight `w` and `det(B) f ∈ F_{k+2}`, then `f ∈ F_k`.
By strong induction on `μ(w)`: write `f = y + z` with `y ∈ F_k ∩ R_w` and `z` orthogonal to
`F_k ∩ R_w` (`orth_decomp`). Then `det(B) z ∈ F_{k+2}` (`det_mem_Fk2`, `YnClass.Fk_mul`). Each
raising operator `E` maps `z` to `0` or to a vector of smaller `μ` (`Erow_isWH`, `μ_shiftRow`)
with `det(B) E z ∈ F_{k+2}` (`deriv_colon`), hence `E z ∈ F_k` by induction, and `E z = 0` by
`raise_eq_zero` (`fis_Erow`, `Erow_mem_Fk`, `Erow_isWH_back`, and the same for the columns). So
`z` is a highest weight vector, `z ∈ F_k` by `hwv_mem`, `⟪z, z⟫ = 0`, and `z = 0`. -/
theorem weight_induction (k : ℕ) : ∀ (n : ℕ) (w : WtM), μ w = n → ∀ f : R3,
    IsWeightedHomogeneous wt f w → (Bgen 3).det * f ∈ Fk 3 (k + 2) → f ∈ Fk 3 k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hwn f hf hdf
  set Y : Submodule ℂ R3 := (Fk 3 k).restrictScalars ℂ ⊓ weightedHomogeneousSubmodule ℂ wt w
    with hY
  have : FiniteDimensional ℂ Y := Submodule.finiteDimensional_of_le inf_le_right
  obtain ⟨y, hy, z, rfl, hz⟩ := orth_decomp Y f
  have hyF : y ∈ Fk 3 k := hy.1
  have hyw : IsWeightedHomogeneous wt y w := hy.2
  have hzw : IsWeightedHomogeneous wt z w := by
    have : z = (y + z) - y := by ring
    rw [this]
    exact hf.sub hyw
  have hdz : (Bgen 3).det * z ∈ Fk 3 (k + 2) := by
    have h1 : (Bgen 3).det * y ∈ Fk 3 (k + 2) := by
      have := YnClass.Fk_mul (n := 3) 2 k (Ideal.mul_mem_mul det_mem_Fk2 hyF)
      rwa [add_comm] at this
    have : (Bgen 3).det * z = (Bgen 3).det * (y + z) - (Bgen 3).det * y := by ring
    rw [this]
    exact sub_mem hdf h1
  have hrow : ∀ i j : Fin 3, i < j → Erow i j z = 0 := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    rcases Erow_isWH hzw i j hne with h0 | ⟨h1, hw'⟩
    · exact h0
    · have hEz : Erow i j z ∈ Fk 3 k :=
        ih _ (hwn ▸ μ_shiftRow i j hij w h1) _ rfl _ hw'
          (deriv_colon _ (Erow_det i j hne) _ (Erow_mem_Fk i j hne _) z hdz)
      exact raise_eq_zero hz (Erow i j) (Erow j i) (fis_Erow i j z (Erow i j z))
        (Erow_mem_Fk j i hne.symm _ _ hEz) (Erow_isWH_back i j hne h1 hw')
  have hcol : ∀ i j : Fin 3, i < j → Ecol i j z = 0 := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    rcases Ecol_isWH hzw i j hne with h0 | ⟨h1, hw'⟩
    · exact h0
    · have hEz : Ecol i j z ∈ Fk 3 k :=
        ih _ (hwn ▸ μ_shiftCol i j hij w h1) _ rfl _ hw'
          (deriv_colon _ (Ecol_det i j hne) _ (Ecol_mem_Fk i j hne _) z hdz)
      exact raise_eq_zero hz (Ecol i j) (Ecol j i) (fis_Ecol i j z (Ecol i j z))
        (Ecol_mem_Fk j i hne.symm _ _ hEz) (Ecol_isWH_back i j hne h1 hw')
  have hE : IsHWV z := ⟨hrow 0 1 (by decide), hrow 0 2 (by decide), hrow 1 2 (by decide),
    hcol 0 1 (by decide), hcol 0 2 (by decide), hcol 1 2 (by decide)⟩
  have hzF : z ∈ Fk 3 k := hwv_mem hzw hE k hdz
  have hz0 : z = 0 := fis_definite z (hz z ⟨hzF, hzw⟩)
  rw [hz0, add_zero]
  exact hyF

end

end DetColon3Proof

open DetColon3Proof in
/-- **`DetColon 3`**: if `det(B) h ∈ F_{k+2}`, then `h ∈ F_k`, for the generic `3 × 3` matrix `B`.
Each weighted homogeneous component `h_w` of `h` satisfies `det(B) h_w ∈ F_{k+2}`
(`det_comp_mem`), hence `h_w ∈ F_k` (`weight_induction`), and `h ∈ F_k` because `F_k` is
homogeneous (`mem_Fk_of_comp`). -/
theorem detColon3 : DetColon 3 := by
  intro k h hh
  refine mem_Fk_of_comp fun w => ?_
  exact weight_induction k (μ w) w rfl _ (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
    (det_comp_mem hh w)

end UnionCorr
