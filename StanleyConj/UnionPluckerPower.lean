import StanleyConj.UnionPluckerDescent
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots

/-!
# The span B contains the power sums of the first block

This is the second part of step 3 of the proof in `notes/grojnowski_union/grassmannian_section.md`.
The subalgebra `firstBlockSpan` of the ordered output, called `B` in the note, is the span of the
products `f(1) ⋯ f(a)` with the same polynomial `f` at every label of the first block. For a
monomial `h`, the power sum `h(1) + ⋯ + h(a)` is the coefficient of `s` in the product of the
factors `1 + s h(i)`. The values of this polynomial at complex numbers `s` lie in `B`, so its
coefficients do too (`firstBlockSpan_powerSum`). The argument uses only linear algebra over the
complex numbers, so the base may have nilpotent elements.
-/

namespace UnionCorr.Plucker
open Isospectral
noncomputable section

section Interpolation

open Polynomial

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Let `W` be a complex subspace of a complex algebra. If a polynomial over the algebra takes
values in `W` at all complex numbers, then all its coefficients lie in `W`. -/
theorem coeff_mem_of_eval_mem (W : Submodule ℂ R) (p : R[X])
    (h : ∀ z : ℂ, p.eval (algebraMap ℂ R z) ∈ W) (n : ℕ) :
    p.coeff n ∈ W := by
  classical
  rw [← Submodule.Quotient.mk_eq_zero W, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  let L := l.comp W.mkQ
  let N := p.natDegree + n + 1
  let q : ℂ[X] := ∑ i ∈ Finset.range N, C (L (p.coeff i)) * X ^ i
  have he : q = 0 := by
    apply Polynomial.funext
    intro z
    have hz : L (p.eval (algebraMap ℂ R z)) = 0 := by
      change l (Submodule.Quotient.mk _) = 0
      rw [(Submodule.Quotient.mk_eq_zero W).mpr (h z), map_zero]
    rw [eval_zero, ← hz, eval_eq_sum_range' (show p.natDegree < N by unfold N; omega)]
    simp only [q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_pow, mul_comm (p.coeff i), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hn : n < N := by unfold N; omega
  have hc := congrArg (fun f : ℂ[X] => f.coeff n) he
  change L (p.coeff n) = 0
  simpa [q, finsetSum_coeff, coeff_C_mul_X_pow, hn] using hc

omit [Algebra ℂ R] in
/-- The coefficient of `X` in the product of the factors `1 + X * a i` is the sum of the `a i`. -/
theorem coeff_one_prod_linear {ι : Type} (a : ι → R) (s : Finset ι) :
    (∏ i ∈ s, (1 + X * C (a i) : R[X])).coeff 1 = ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert i s hi ih =>
    let p : R[X] := ∏ j ∈ s, (1 + X * C (a j))
    have hp : p.coeff 0 = 1 := by simp [p, coeff_zero_eq_eval_zero, eval_prod]
    rw [Finset.prod_insert hi, Finset.sum_insert hi, add_mul, one_mul, mul_assoc,
      coeff_add, ih, coeff_X_mul, coeff_C_mul, hp, mul_one, add_comm]

end Interpolation

open MvPolynomial

variable {S ι κ : Type} [CommRing S] [Algebra ℂ S] [Fintype ι] [Fintype κ]
  {lam : YoungDiagram} (p : ChartRing lam →ₐ[ℂ] S)


/-- The class in the ordered output of the product of one polynomial `f` over all labels of the
first block. -/
def firstBlockProduct (ι κ : Type) [Fintype ι] [Fintype κ] (p : ChartRing lam →ₐ[ℂ] S)
    (f : MvPolynomial (Fin 2) S) :
    MvPolynomial ((ι ⊕ κ) × Fin 2) S ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p :=
  Ideal.Quotient.mk _ (∏ i : ι, rename (Prod.mk (Sum.inl i)) f)

/-- The product over the first block is the labelled product with `f` at the labels of the first
block and `1` at the labels of the second. -/
theorem firstBlockProduct_eq_labelledProduct (f : MvPolynomial (Fin 2) S) :
    firstBlockProduct ι κ p f =
      Ideal.Quotient.mk (orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)
        (labelledProduct (Sum.elim (fun _ => f) (fun _ => 1))) := by
  simp [firstBlockProduct, labelledProduct, Fintype.prod_sum_type]

/-- The span over `S` of the products `firstBlockProduct ι κ p f`, for all polynomials `f` in `x`
and `y`. It is a subalgebra, because the products for `f` and `g` multiply to the product for
`f * g`. In the note it is called `B`. -/
def firstBlockSpan (ι κ : Type) [Fintype ι] [Fintype κ] (p : ChartRing lam →ₐ[ℂ] S) :
    Subalgebra S (MvPolynomial ((ι ⊕ κ) × Fin 2) S ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p) :=
  let W := Submodule.span S (Set.range (firstBlockProduct ι κ p))
  { W with
    one_mem' := Submodule.subset_span ⟨1, by simp [firstBlockProduct]⟩
    algebraMap_mem' := fun c => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact W.smul_mem c (Submodule.subset_span ⟨1, by simp [firstBlockProduct]⟩)
    mul_mem' := by
      intro x y hx hy
      change x ∈ W at hx
      change y ∈ W at hy
      change x * y ∈ W
      induction hx using Submodule.span_induction with
      | zero => rw [zero_mul]; exact W.zero_mem
      | add _ _ _ _ hx hz => rw [add_mul]; exact W.add_mem hx hz
      | smul c _ _ hx => rw [smul_mul_assoc]; exact W.smul_mem c hx
      | mem x hx =>
        obtain ⟨f, rfl⟩ := hx
        induction hy using Submodule.span_induction with
        | zero => rw [mul_zero]; exact W.zero_mem
        | add _ _ _ _ hy hz => rw [mul_add]; exact W.add_mem hy hz
        | smul c _ _ hy => rw [mul_smul_comm]; exact W.smul_mem c hy
        | mem y hy =>
          obtain ⟨g, rfl⟩ := hy
          exact Submodule.subset_span ⟨f * g, by
            simp only [firstBlockProduct, map_mul, Finset.prod_mul_distrib]⟩ }

/-- For each monomial in `x` and `y`, the sum of its values at the labels of the first block lies in
`firstBlockSpan`. -/
theorem firstBlockSpan_powerSum (ι κ : Type) [Fintype ι] [Fintype κ] (d : Fin 2 →₀ ℕ) :
    Ideal.Quotient.mk (orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)
      (rename (Prod.map (Sum.inl : ι → ι ⊕ κ) id) (multisymmetricPowerSum (ι := ι) S d).val) ∈
        firstBlockSpan ι κ p := by
  let T := MvPolynomial ((ι ⊕ κ) × Fin 2) S ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p
  let q : MvPolynomial ((ι ⊕ κ) × Fin 2) S →ₐ[S] T := Ideal.Quotient.mkₐ S _
  let f : MvPolynomial (Fin 2) S := monomial d 1
  let a : ι → T := fun i => q (rename (Prod.mk (Sum.inl i)) f)
  let W := (firstBlockSpan ι κ p).toSubmodule.restrictScalars ℂ
  have hs : ∑ i, a i ∈ W := by
    rw [← coeff_one_prod_linear a Finset.univ]
    apply coeff_mem_of_eval_mem
    intro z
    simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
    apply Submodule.subset_span (R := S) (s := Set.range (firstBlockProduct ι κ p))
    refine ⟨1 + (algebraMap ℂ S z) • f, ?_⟩
    change q (∏ i : ι, rename (Prod.mk (Sum.inl i)) (1 + (algebraMap ℂ S z) • f)) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_add, map_one, map_smul, map_add, map_one, map_smul]
    change 1 + (algebraMap ℂ S z) • a i = 1 + algebraMap ℂ T z * a i
    exact congrArg (fun x : T => 1 + x) ((Algebra.smul_def (algebraMap ℂ S z) (a i)).trans
      (congrArg (fun x : T => x * a i) (IsScalarTower.algebraMap_apply ℂ S T z).symm))
  change q (rename _ (∑ i : ι, labelledMonomial S i d)) ∈ _
  simp only [map_sum, labelledMonomial, rename_rename]
  exact hs

end
end UnionCorr.Plucker
