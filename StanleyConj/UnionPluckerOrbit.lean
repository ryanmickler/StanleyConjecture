import StanleyConj.UnionIsospectralInvariants

/-!
# Sums over the permutations within the two blocks

This is the third part of step 3 of the proof in `notes/grojnowski_union/grassmannian_section.md`.
Take an element of the ordered output and sum its images under all permutations of the labels that
preserve the two blocks. The sum lies in every subalgebra that contains the power sums of the first
block (`blockOrbitSum_mem`). For a labelled monomial the sum is a product of two orbit sums, one for
each block, and each orbit sum is a polynomial in the power sums of its block. The power sum over
all labels is the trace of a multiplication matrix, which is a scalar. So the power sums of the
second block lie in the subalgebra as well.
-/

open MvPolynomial

namespace UnionCorr.Plucker
open Isospectral

variable {S ι κ : Type} [CommRing S] [Fintype ι] [Fintype κ]

/-- A monomial in the variables of the two blocks is the product of a polynomial in the variables of
the first block and one in the variables of the second. -/
private theorem monomial_eq_block_mul (d : ((ι ⊕ κ) × Fin 2) →₀ ℕ) (c : S) :
    ∃ (u : MvPolynomial (ι × Fin 2) S) (v : MvPolynomial (κ × Fin 2) S),
      monomial d c = rename (Prod.map (Sum.inl : ι → ι ⊕ κ) id) u *
        rename (Prod.map (Sum.inr : κ → ι ⊕ κ) id) v := by
  refine ⟨C c * ∏ i : ι, ∏ j : Fin 2, X (i, j) ^ d (Sum.inl i, j),
    ∏ i : κ, ∏ j : Fin 2, X (i, j) ^ d (Sum.inr i, j), ?_⟩
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_prod_type, Fintype.prod_sum_type]
  simp only [map_mul, rename_C, map_prod, map_pow, rename_X, mul_assoc]
  rfl

/-- Let `φ` be an algebra homomorphism from the labelled polynomials of one block. If a subalgebra
contains the images of the power sums, it contains the image of the sum of any polynomial over all
permutations of the labels. -/
private theorem sum_rename_mem [dec : DecidableEq ι] {T : Type} [CommRing T] [Algebra S T]
    (B : Subalgebra S T) (φ : MvPolynomial (ι × Fin 2) S →ₐ[S] T)
    (hφ : ∀ d : Fin 2 →₀ ℕ, φ (multisymmetricPowerSum (ι := ι) S d).val ∈ B)
    (u : MvPolynomial (ι × Fin 2) S) :
    (∑ g : Equiv.Perm ι, φ (rename (Prod.map g id) u)) ∈ B := by
  have h : Algebra.adjoin S
      (Set.range fun d : Fin 2 →₀ ℕ => (multisymmetricPowerSum (ι := ι) S d).val) ≤
      B.comap φ := by
    apply Algebra.adjoin_le
    rintro _ ⟨d, rfl⟩
    exact hφ d
  rw [← map_sum, ← Subalgebra.mem_comap]
  apply h
  rw [show dec = fun i j : ι => Classical.propDecidable (i = j) from Subsingleton.elim _ _]
  exact sum_rename_mem_adjoin u

variable [Algebra ℂ S] {lam : YoungDiagram} [DecidableEq ι] [DecidableEq κ]

/-- Let `B` be a subalgebra of the ordered output that contains the power sums of the first block.
For every element of the ordered output, the sum of its images under the permutations of the labels
within the two blocks lies in `B`. The base can be any complex algebra. -/
theorem blockOrbitSum_mem (p : ChartRing lam →ₐ[ℂ] S)
    (B : Subalgebra S (MvPolynomial ((ι ⊕ κ) × Fin 2) S ⧸
      orderedSpectrumFibreIdeal lam (ι ⊕ κ) p))
    (hB : ∀ d : Fin 2 →₀ ℕ, Ideal.Quotient.mk _
      (rename (Prod.map (Sum.inl : ι → ι ⊕ κ) id) (multisymmetricPowerSum (ι := ι) S d).val) ∈ B)
    (x : MvPolynomial ((ι ⊕ κ) × Fin 2) S ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p) :
    (∑ g : Equiv.Perm ι, ∑ h : Equiv.Perm κ, orderedSpectrumFibreRelabel (g.sumCongr h) p x) ∈ B := by
  let π := Ideal.Quotient.mkₐ S (orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)
  let L := rename (R := S) (Prod.map (Sum.inl : ι → ι ⊕ κ) (id : Fin 2 → Fin 2))
  let R := rename (R := S) (Prod.map (Sum.inr : κ → ι ⊕ κ) (id : Fin 2 → Fin 2))
  have hR (d : Fin 2 →₀ ℕ) : π (R (multisymmetricPowerSum (ι := κ) S d).val) ∈ B := by
    have hadd : (multisymmetricPowerSum (ι := ι ⊕ κ) S d).val =
        L (multisymmetricPowerSum (ι := ι) S d).val +
        R (multisymmetricPowerSum (ι := κ) S d).val := by
      simp only [L, R, multisymmetricPowerSum, Fintype.sum_sum_type, labelledMonomial,
        map_sum, rename_rename]
      rfl
    have ht : π (multisymmetricPowerSum (ι := ι ⊕ κ) S d).val ∈ B := by
      rw [show π _ = _ from orderedSpectrumFibre_powerSum_eq_trace (ι := ι ⊕ κ) p d]
      exact B.algebraMap_mem _
    rw [hadd, map_add] at ht
    have hL : π (L (multisymmetricPowerSum (ι := ι) S d).val) ∈ B := hB d
    simpa only [add_sub_cancel_left] using B.sub_mem ht hL
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, Finset.sum_add_distrib]
    exact B.add_mem hf hg
  | monomial d c =>
    obtain ⟨u, v, huv⟩ := monomial_eq_block_mul d c
    rw [show monomial d c = L u * R v from huv]
    have he (g : Equiv.Perm ι) (h : Equiv.Perm κ) :
        orderedSpectrumFibreRelabel (g.sumCongr h) p (Ideal.Quotient.mk _ (L u * R v)) =
          (π.comp L) (rename (Prod.map g id) u) * (π.comp R) (rename (Prod.map h id) v) := by
      simp only [orderedSpectrumFibreRelabel_mk, L, R, map_mul, rename_rename, AlgHom.comp_apply]
      rfl
    simp_rw [he, ← Finset.mul_sum, ← Finset.sum_mul]
    exact B.mul_mem (sum_rename_mem B (π.comp L) hB u) (sum_rename_mem B (π.comp R) hR v)

end UnionCorr.Plucker
