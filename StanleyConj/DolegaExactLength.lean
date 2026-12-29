import StanleyConj.DolegaExact
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.FiniteLength

/-!
# Exactness from cohomology of finite length

This file gives a second form of the exactness statement of §5 of
`notes/macdonald_cumulants/schur_positivity.md`. It assumes that the cohomology below the last
degree has finite length over the polynomial ring, without locating its support. It holds over a
Jacobson coefficient ring, in particular over a field. On a module of finite length each variable
satisfies a monic equation. The equations for the different variables form a weakly regular
sequence, and `exact_of_flat` applies to it. The proof of the main theorem uses
`StanleyConj.DolegaExactLocal` instead.
-/

namespace Dolega.Exact

open MvPolynomial RingTheory.Sequence

noncomputable section

variable {K σ : Type*} [CommRing K]

/-- Evaluate a separate monic equation in each polynomial variable. -/
def equation (q : σ → Polynomial K) (i : σ) : MvPolynomial σ K :=
  Polynomial.aeval (X i) (q i)

/-- A monic equation in one variable acts injectively modulo equations
in the other variables. Replace the new variable by an indeterminate
over the quotient and use cancellation by a monic polynomial there.
Evaluation back at the residue class recovers the original quotient. -/
theorem regular_equation_mod_others (q : σ → Polynomial K) (s : Set σ) (j : σ)
    (hj : j ∉ s) (hm : (q j).Monic) :
    IsSMulRegular (MvPolynomial σ K ⧸ Ideal.span (equation q '' s)) (equation q j) := by
  classical
  let I := Ideal.span (equation q '' s)
  let B := MvPolynomial σ K ⧸ I
  let π := Ideal.Quotient.mkₐ K I
  let f : MvPolynomial σ K →ₐ[K] Polynomial B :=
    aeval fun i => if i = j then Polynomial.X else Polynomial.C (π (X i))
  let g : Polynomial B →ₐ[K] B := (Polynomial.aeval (R := B) (π (X j))).restrictScalars K
  have gf : g.comp f = π := by
    ext i
    rw [AlgHom.comp_apply]
    by_cases hi : i = j
    · subst i
      simp only [f, aeval_X, ite_true]
      exact Polynomial.aeval_X _
    · simp only [f, aeval_X, ite_eq_right hi]
      exact Polynomial.aeval_C _ _
  have hz : I ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    have he : π (equation q i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, hi, rfl⟩)
    rw [SetLike.mem_coe, RingHom.mem_ker, equation, ← Polynomial.aeval_algHom_apply]
    rw [show f (X i) = Polynomial.C (π (X i)) by simp [f, hij]]
    have h := Polynomial.aeval_algHom_apply ((Polynomial.CAlgHom (R := K) (A := B)).comp π)
      (X i) (q i)
    exact h.trans (by rw [AlgHom.comp_apply, ← equation, he, map_zero])
  have hmon : (f (equation q j)).Monic := by
    rw [equation, ← Polynomial.aeval_algHom_apply,
      show f (X j) = Polynomial.X by simp [f], Polynomial.aeval_X_left_eq_map]
    exact hm.map _
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro p hp
  have hf : f (equation q j * p) = 0 := hz hp
  rw [map_mul, hmon.mul_right_eq_zero_iff] at hf
  change p ∈ I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π p = 0
  rw [← gf, AlgHom.comp_apply, hf, map_zero]

/-- Monic equations in distinct variables form a weakly regular sequence
over an arbitrary commutative ring. -/
theorem isWeaklyRegular_equations (q : σ → Polynomial K) (hm : ∀ j, (q j).Monic)
    (l : List σ) (hl : l.Nodup) :
    IsWeaklyRegular (MvPolynomial σ K) (l.map (equation q)) := by
  constructor
  intro i hi
  have hi' : i < l.length := by simpa using hi
  have h : l[i] ∉ l.take i := by
    intro h
    obtain ⟨j, hj, he⟩ := List.mem_take_iff_getElem.mp h
    have := hl.getElem_inj.mp he
    omega
  have e : Ideal.ofList ((l.take i).map (equation q)) =
      Ideal.span (equation q '' {j | j ∈ l.take i}) :=
    congrArg Ideal.span (Set.ext fun _ => List.mem_map)
  rw [List.getElem_map, ← List.map_take, Ideal.smul_eq_mul, Ideal.mul_top, e]
  exact regular_equation_mod_others q _ _ h (hm _)

section Length

variable [IsJacobsonRing K] [Finite σ]

/-- Each variable satisfies a monic equation on a finite-length module.
On a simple quotient this follows from Zariski's lemma over a Jacobson
ring. Taking the product of equations works for an extension. -/
theorem exists_monic_annihilator (V : Type*) [AddCommGroup V]
    [Module (MvPolynomial σ K) V] (hV : IsFiniteLength (MvPolynomial σ K) V) (j : σ) :
    ∃ q : Polynomial K, q.Monic ∧ ∀ v : V, Polynomial.aeval (X j : MvPolynomial σ K) q • v = 0 := by
  induction hV with
  | of_subsingleton => exact ⟨1, Polynomial.monic_one, fun _ => Subsingleton.elim _ _⟩
  | @of_simple_quotient V _ _ N hs _ ih =>
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hs
    let := Ideal.Quotient.field I
    have hi : IsIntegral K (Ideal.Quotient.mkₐ K I (X j)) :=
      comp_C_integral_of_surjective_of_isJacobsonRing (Ideal.Quotient.mk I)
        Ideal.Quotient.mk_surjective _
    obtain ⟨p, hp, he⟩ := hi
    rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply] at he
    obtain ⟨q, hq, hv⟩ := ih
    refine ⟨q * p, hq.mul hp, fun v => ?_⟩
    rw [map_mul, mul_smul]
    have hm : Polynomial.aeval (X j : MvPolynomial σ K) p • v ∈ N := by
      apply (Submodule.Quotient.mk_eq_zero N).mp
      apply e.injective
      rw [Submodule.Quotient.mk_smul, map_smul, map_zero]
      change Ideal.Quotient.mkₐ K I _ * _ = 0
      rw [he, zero_mul]
    exact congrArg Subtype.val (hv ⟨_, hm⟩)

end Length

section Complex

variable {R : Type*} [CommRing R] {M : ℕ → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  (δ : ∀ i, M i →ₗ[R] M (i + 1))

/-- The quotient of the cocycles by the coboundaries in degree `i`.
The comap views coboundaries inside the kernel of the outgoing map. -/
abbrev Cohomology (i : ℕ) :=
  LinearMap.ker (δ i) ⧸ (boundaries δ i).comap (LinearMap.ker (δ i)).subtype

/-- A scalar annihilating cohomology takes each cocycle to a coboundary. -/
theorem smul_mem_boundaries_of_annihilation (i : ℕ) (a : R)
    (ha : ∀ v : Cohomology δ i, a • v = 0) (z : M i) (hz : δ i z = 0) :
    a • z ∈ boundaries δ i :=
  (Submodule.Quotient.mk_eq_zero ((boundaries δ i).comap (LinearMap.ker (δ i)).subtype)).mp
    (ha (Submodule.Quotient.mk (⟨z, hz⟩ : LinearMap.ker (δ i))))

end Complex

variable [IsJacobsonRing K] [Fintype σ]
  {C : ℕ → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module (MvPolynomial σ K) (C i)]
  (d : ∀ i, C i →ₗ[MvPolynomial σ K] C (i + 1))

/-- Section 5 in the finite-length form, over a Jacobson coefficient ring
(in particular a field). Flatness through degree `card σ` and finite length
over the polynomial ring in all lower degrees imply exactness there.
The cohomology need not be supported at the origin. -/
theorem exact_of_finiteLength (hd : IsComplex d)
    (hf : ∀ i ≤ Fintype.card σ, Module.Flat (MvPolynomial σ K) (C i))
    (ht : ∀ i < Fintype.card σ, IsFiniteLength (MvPolynomial σ K) (Cohomology d i)) :
    ∀ i < Fintype.card σ, LinearMap.ker (d i) = boundaries d i := by
  choose p hp hk using fun j : σ => fun i : Fin (Fintype.card σ) =>
    exists_monic_annihilator _ (ht i i.isLt) j
  let q : σ → Polynomial K := fun j => ∏ i, p j i
  have hm (j : σ) : (q j).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => hp j i)
  let l := (Finset.univ : Finset σ).toList
  have hl : (l.map (equation q)).length = Fintype.card σ := by simp [l]
  rw [← hl] at hf ⊢
  refine exact_of_flat d hd _ (isWeaklyRegular_equations q hm l (Finset.nodup_toList _)) hf ?_
  intro i hi x hx z hz
  rw [hl] at hi
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  refine ⟨1, ?_⟩
  rw [pow_one]
  apply smul_mem_boundaries_of_annihilation d i _ _ z hz
  intro v
  have hdiv : p j ⟨i, hi⟩ ∣ q j := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  obtain ⟨a, ha⟩ := hdiv
  rw [equation, ha, mul_comm, map_mul, mul_smul, hk j ⟨i, hi⟩ v, smul_zero]

end
end Dolega.Exact
