import StanleyConj.DolegaExactLocal
import Mathlib.RingTheory.Finiteness.Nilpotent
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Finiteness of the last cohomology

The last cohomology of the complex (5) of `notes/macdonald_cumulants/schur_positivity.md` is a
quotient of its last term, since the next term is zero. This file proves that it is finite over the
coefficient ring (§5 of the note). The shift variables act nilpotently on it, so they are integral
over the coefficients modulo its annihilator. The same step occurs in Theorem 7.1 of *Schur
positivity of LLT and Macdonald cumulants*, Hexagon 2612.09825v1, contributed by A. Hu, p. 11,
https://hexagonmath.org/pdf/2612.09825v1#page=11.
-/

namespace Dolega.Exact

open MvPolynomial

noncomputable section

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- On a finite module, powers killing individual elements give a single
annihilating power of the scalar. -/
theorem mem_radical_annihilator [Module.Finite R V] (x : R)
    (hx : ∀ v : V, ∃ n : ℕ, x ^ n • v = 0) : x ∈ (Module.annihilator R V).radical := by
  have h : IsNilpotent (algebraMap R (Module.End R V) x) := by
    rw [Module.End.isNilpotent_iff_of_finite]
    simpa only [← map_pow, Module.algebraMap_end_apply] using hx
  obtain ⟨n, hn⟩ := h
  rw [← map_pow] at hn
  exact ⟨n, Module.mem_annihilator.mpr fun v => DFunLike.congr_fun hn v⟩

variable {K σ : Type*} [CommRing K] [Finite σ]

/-- If the radical of an ideal contains the variables, the quotient is
finite over the coefficient ring. This includes the empty variable set. -/
theorem finite_quotient_of_variables (I : Ideal (MvPolynomial σ K))
    (hI : ∀ j, X j ∈ I.radical) :
    Module.Finite K (MvPolynomial σ K ⧸ I) := by
  let f : σ → MvPolynomial σ K ⧸ I := fun j => Ideal.Quotient.mk I (X j)
  have h : ∀ x ∈ Set.range f, IsIntegral K x := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp (hI j)
    refine ⟨Polynomial.X ^ n, Polynomial.monic_X_pow n, ?_⟩
    rw [← Polynomial.aeval_def, map_pow, Polynomial.aeval_X]
    exact (map_pow (Ideal.Quotient.mk I) (X j) n).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr hn)
  have hf := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range f) h
  rw [Algebra.adjoin_range_eq_range_aeval, show aeval f = Ideal.Quotient.mkₐ K I from
    (mkₐ_eq_aeval I).symm, (AlgHom.range_eq_top _).mpr (Ideal.Quotient.mkₐ_surjective K I)] at hf
  exact Module.Finite.equiv Subalgebra.topEquiv.toLinearEquiv

/-- Finiteness over the polynomial ring descends to the coefficient ring
if each variable acts locally nilpotently. -/
theorem finite_of_variable_powers (W : Type*) [AddCommGroup W]
    [Module (MvPolynomial σ K) W] [Module K W] [IsScalarTower K (MvPolynomial σ K) W]
    [Module.Finite (MvPolynomial σ K) W]
    (ht : ∀ j : σ, ∀ w : W, ∃ n : ℕ, (X j : MvPolynomial σ K) ^ n • w = 0) :
    Module.Finite K W := by
  let I := Module.annihilator (MvPolynomial σ K) W
  let := finite_quotient_of_variables I fun j => mem_radical_annihilator _ (ht j)
  let h := Module.isTorsionBySet_annihilator (MvPolynomial σ K) W
  let : Module (MvPolynomial σ K ⧸ I) W := h.module
  let : IsScalarTower (MvPolynomial σ K) (MvPolynomial σ K ⧸ I) W := h.isScalarTower
  let : IsScalarTower K (MvPolynomial σ K ⧸ I) W := h.isScalarTower
  let := Module.Finite.of_restrictScalars_finite (MvPolynomial σ K) (MvPolynomial σ K ⧸ I) W
  exact Module.Finite.trans (MvPolynomial σ K ⧸ I) W

variable {C : ℕ → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module (MvPolynomial σ K) (C i)]
  (d : ∀ i, C i →ₗ[MvPolynomial σ K] C (i + 1))

/-- When the outgoing map vanishes, power annihilation and finite generation
of the last term suffice for finite generation of top cohomology over `K`. -/
theorem finite_top_of_variable_powers (n : ℕ) [Module K (C n)]
    [IsScalarTower K (MvPolynomial σ K) (C n)] [Module.Finite (MvPolynomial σ K) (C n)]
    (hn : d n = 0) (ht : ∀ j, PowerTorsion d n (X j)) :
    Module.Finite K (C n ⧸ boundaries d n) := by
  apply finite_of_variable_powers (σ := σ)
  intro j z
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨m, hm⟩ := ht j z (by rw [hn]; rfl)
  exact ⟨m, (Submodule.Quotient.mk_eq_zero _).mpr hm⟩

/-- Sections 4 and 5 of the note. Suppose that the terms are flat through the last degree, that the
last term is finite with zero outgoing differential, and that the complex contracts away from the
origin. Then the complex is exact below the last degree and its last cohomology is finite over the
coefficient ring. With no variables only the finiteness has content. -/
theorem exact_and_finite_top_of_contractsOffOrigin [Fintype σ]
    [Module K (C (Fintype.card σ))]
    [IsScalarTower K (MvPolynomial σ K) (C (Fintype.card σ))]
    [Module.Finite (MvPolynomial σ K) (C (Fintype.card σ))]
    (hd : IsComplex d)
    (hf : ∀ i ≤ Fintype.card σ, Module.Flat (MvPolynomial σ K) (C i))
    (hn : d (Fintype.card σ) = 0) (hc : ContractsOffOrigin d) :
    (∀ i < Fintype.card σ, LinearMap.ker (d i) = boundaries d i) ∧
      Module.Finite K (C (Fintype.card σ) ⧸ boundaries d (Fintype.card σ)) :=
  ⟨exact_of_contractsOffOrigin d hd hf hc,
    finite_top_of_variable_powers d _ hn (powerTorsion_of_contractsOffOrigin d hc _ le_rfl)⟩

end
end Dolega.Exact
