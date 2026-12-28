import StanleyConj.UnionIsospectralInvariants
import Mathlib.LinearAlgebra.Trace

/-!
# The trace of a permutation at distinct points

This is the second part of step 4 of the proof in `notes/grojnowski_union/grassmannian_section.md`.
Over the complex numbers, let the output consist of distinct points. A permutation of the labels
other than the identity fixes no ordering of these points, so it fixes no complex point of the
ordered algebra. It follows that its trace on the ordered algebra is zero
(`trace_relabel_eq_zero_of_distinct`). The proof uses only that the trace of a product does not
depend on the cyclic order of the factors, and it does not assume that the ordered algebra is
reduced.
-/

open MvPolynomial

namespace UnionCorr.Plucker
open Isospectral

/-- An automorphism `σ` of a finite commutative complex algebra that fixes no complex point has
trace zero. The elements `x` for which multiplication by every multiple of `x`, composed with `σ`,
has trace zero form an ideal that contains all differences `σ x - x`. A maximal ideal containing it
would be a fixed point, so the ideal contains `1`. -/
private theorem trace_eq_zero_of_no_fixed_point {A : Type} [CommRing A] [Algebra ℂ A]
    [Module.Finite ℂ A] (σ : A ≃ₐ[ℂ] A)
    (h : ∀ z : A →ₐ[ℂ] ℂ, (∀ x, z (σ x) = z x) → False) :
    LinearMap.trace ℂ A σ.toLinearMap = 0 := by
  let m := Algebra.lmul ℂ A
  let t := σ.toLinearMap
  let J : Ideal A :=
    { carrier := {x | ∀ y : A, LinearMap.trace ℂ A (m (x * y) * t) = 0}
      zero_mem' := by
        intro y
        rw [zero_mul, map_zero, zero_mul, map_zero]
      add_mem' := by
        intro x z hx hz y
        rw [add_mul, map_add, add_mul, map_add, hx y, hz y, add_zero]
      smul_mem' := by
        intro r x hx y
        rw [smul_eq_mul, mul_comm r, mul_assoc]
        exact hx (r * y) }
  have hdiff (x : A) : σ x - x ∈ J := by
    have ht : t * m x = m (σ x) * t := by
      ext y
      exact map_mul σ x y
    intro y
    rw [sub_mul, map_sub, sub_mul, map_sub, sub_eq_zero]
    symm
    rw [map_mul m x y, mul_assoc, LinearMap.trace_mul_comm ℂ (m x), mul_assoc, ht,
      ← mul_assoc, ← map_mul m, mul_comm y]
  have htop : J = ⊤ := by
    by_contra hn
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal J hn
    let e := closedPointResidueEquiv ℂ M
    apply h (e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ M))
    intro x
    exact congrArg e (Ideal.Quotient.eq.mpr (hle (hdiff x)))
  have h1 : (1 : A) ∈ J := htop.symm ▸ Submodule.mem_top
  have he : LinearMap.trace ℂ A (m (1 * 1) * t) = 0 := h1 1
  rwa [one_mul, map_one, one_mul] at he

/-- Let two lists of points of the plane have the same sum of values for every polynomial. Then they
agree up to order, with multiplicities. So if the points of the first list are distinct, those of
the second are distinct. -/
private theorem injective_of_sum_eval_eq {ι : Type} [Fintype ι] (P Q : ι → Fin 2 → ℂ)
    (hi : Function.Injective P)
    (h : ∀ f : MvPolynomial (Fin 2) ℂ, (∑ i, eval (P i) f) = ∑ i, eval (Q i) f) :
    Function.Injective Q := by
  have he : Finset.univ.val.map P = Finset.univ.val.map Q := by
    apply cycle_eq_of_sum_eval_eq
    intro f
    simpa only [Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def] using h f
  have hn : (Finset.univ.val.map Q).Nodup := he ▸ Finset.univ.nodup.map hi
  intro i j
  exact Multiset.inj_on_of_nodup_map hn i (Finset.mem_univ i) j (Finset.mem_univ j)

/-- At a complex chart point whose support consists of distinct points, every permutation of the
labels other than the identity has trace zero on the ordered algebra. The number of labels is the
length of the output. -/
theorem trace_relabel_eq_zero_of_distinct {lam : YoungDiagram} {ι : Type} [Fintype ι]
    (hc : Fintype.card ι = Fintype.card (Cell lam)) (p : ChartRing lam →ₐ[ℂ] ℂ)
    (P : Cell lam → Fin 2 → ℂ) (hi : Function.Injective P)
    (hs : HasOrderedSpectrum (chartFamilyEquiv lam p).1 P) (g : Equiv.Perm ι) (hg : g ≠ 1) :
    LinearMap.trace ℂ _ (orderedSpectrumFibreRelabel g p).toLinearMap = 0 := by
  let := orderedSpectrumFibre_finite (ι := ι) p
  apply trace_eq_zero_of_no_fixed_point
  intro z hz
  let π := Ideal.Quotient.mkₐ ℂ (orderedSpectrumFibreIdeal lam ι p)
  let Q (i : ι) (d : Fin 2) := z (π (X (i, d)))
  have hQ : HasOrderedSpectrum (chartFamilyEquiv lam p).1 Q := by
    apply (orderedSpectrumFibreIdeal_le_ker_iff p Q).mp
    rw [show (aeval (R := ℂ) fun j : ι × Fin 2 => Q j.1 j.2) = z.comp π from
      (aeval_unique (z.comp π)).symm]
    intro f hf
    change z (Ideal.Quotient.mk _ f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  let e := Fintype.equivOfCardEq hc
  have hinj : Function.Injective Q := by
    apply injective_of_sum_eval_eq (P ∘ e) Q (hi.comp e.injective)
    intro f
    have hw := (chartHomEquiv lam p).2
    have hP' := (charpoly_eq_iff_trace_eq hw P).mp ((hasOrderedSpectrum_pointIdeal_iff hw P).mp hs)
    have hQ' := (charpoly_eq_iff_trace_eq hw Q).mp ((hasOrderedSpectrum_pointIdeal_iff hw Q).mp hQ)
    exact (e.sum_comp (fun i => eval (P i) f)).trans ((hP' f).symm.trans (hQ' f))
  apply hg
  ext i
  apply hinj
  funext d
  have h := hz (Ideal.Quotient.mk _ (X (i, d)))
  rw [orderedSpectrumFibreRelabel_mk, rename_X] at h
  exact h

end UnionCorr.Plucker
