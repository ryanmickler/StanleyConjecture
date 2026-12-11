import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Cyclic endomorphisms in centralizers

These are the centralizer facts used in the commuting-variety density argument.
See Basili, *On the irreducibility of commuting varieties of nilpotent matrices*, §2,
and Haiman, *Conjectures on the quotient ring by diagonal invariants*, Proposition 6.1.1.
-/

open Polynomial
open scoped DirectSum

namespace UnionCorr

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- A vector is cyclic for an endomorphism when its polynomial orbit is the entire space. -/
def IsCyclicVector (A : Module.End K M) (v : M) : Prop :=
  Function.Surjective fun p : K[X] => Polynomial.aeval A p v

/-- An endomorphism commuting with a second endomorphism also commutes with every polynomial in it. -/
private theorem commute_aeval {A B : Module.End K M} (h : Commute B A) (p : K[X]) :
    Commute B (Polynomial.aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add_right hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact (Algebra.commute_algebraMap_right c B).mul_right (h.pow_right n)

/-- An endomorphism commuting with an endomorphism having a cyclic vector is a polynomial in it. -/
theorem IsCyclicVector.exists_aeval_eq_of_commute {A B : Module.End K M} {v : M}
    (hv : IsCyclicVector A v) (h : Commute B A) : ∃ p : K[X], Polynomial.aeval A p = B := by
  obtain ⟨p, hp⟩ := hv (B v)
  refine ⟨p, LinearMap.ext fun x => ?_⟩
  obtain ⟨q, rfl⟩ := hv x
  have hpq := (Commute.all p q).map (Polynomial.aeval A)
  calc
    Polynomial.aeval A p (Polynomial.aeval A q v) =
        Polynomial.aeval A q (Polynomial.aeval A p v) := DFunLike.congr_fun hpq.eq v
    _ = Polynomial.aeval A q (B v) := congrArg (Polynomial.aeval A q) hp
    _ = B (Polynomial.aeval A q v) := DFunLike.congr_fun (commute_aeval h q).eq.symm v

/-- Translating cyclic blocks to distinct eigenvalues makes their product a cyclic algebra. -/
private theorem aeval_shiftedBlocks_surjective {ι : Type*} [Fintype ι]
    (p : ι → K[X]) (e : ι → ℕ) (α β : ι → K) (hβ : Function.Injective β)
    (hp : ∀ i, p i ∣ X - C (α i)) :
    let I := fun i => Ideal.span ({p i ^ e i} : Set K[X])
    let u : ∀ i, K[X] ⧸ I i :=
      fun i => Ideal.Quotient.mk (I i) (X + C (β i - α i))
    Function.Surjective (Polynomial.aeval (R := K) u) := by
  classical
  dsimp only
  let I := fun i => Ideal.span ({p i ^ e i} : Set K[X])
  let u : ∀ i, K[X] ⧸ I i :=
    fun i => Ideal.Quotient.mk (I i) (X + C (β i - α i))
  change Function.Surjective (Polynomial.aeval (R := K) u)
  let F : ∀ i, K[X] →ₐ[K] K[X] ⧸ I i := fun i => Polynomial.aeval (u i)
  have hshift (i : ι) (c : K) :
      F i (X - C c) = Ideal.Quotient.mk (I i) (X + C (β i - α i - c)) := by
    change Polynomial.aeval (u i) _ = _
    rw [map_sub, aeval_X, aeval_C, ← Ideal.Quotient.mk_algebraMap, ← map_sub]
    change Ideal.Quotient.mk (I i) (X + C (β i - α i) - C c) = _
    rw [add_sub_assoc, ← map_sub]
  have hsurj (i : ι) : Function.Surjective (F i) := by
    intro z
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨q.comp (X - C (β i - α i)), ?_⟩
    change Polynomial.aeval (u i) _ = _
    rw [Polynomial.aeval_comp]
    change Polynomial.aeval (F i (X - C (β i - α i))) q = _
    rw [hshift, sub_self, map_zero, add_zero]
    have hg : Polynomial.aeval (Ideal.Quotient.mk (I i) X) =
        Ideal.Quotient.mkₐ K (I i) := Polynomial.algHom_ext (by simp)
    rw [hg]
    rfl
  let q := fun i => (X - C (β i)) ^ e i
  let J := fun i => Ideal.span ({q i} : Set K[X])
  have hJ (i : ι) : J i ≤ RingHom.ker (F i).toRingHom := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change F i (q i) = 0
    rw [show q i = (X - C (β i)) ^ e i from rfl, map_pow, hshift,
      show β i - α i - β i = -α i by ring, map_neg, ← sub_eq_add_neg, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (pow_dvd_pow_of_dvd (hp i) (e i)))
  have hcoprime : Pairwise (Function.onFun IsCoprime J) := by
    intro i j hij
    obtain ⟨a, b, hab⟩ := (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr (hβ.ne hij)).isUnit).pow (m := e i) (n := e j)
    exact Ideal.isCoprime_iff_exists.mpr ⟨a * q i, Ideal.mul_mem_left _ _
      (Ideal.subset_span (Set.mem_singleton _)), b * q j, Ideal.mul_mem_left _ _
      (Ideal.subset_span (Set.mem_singleton _)), hab⟩
  intro z
  choose f hf using fun i => hsurj i (z i)
  obtain ⟨g, hg⟩ := Ideal.pi_quotient_surjective hcoprime (fun i => Ideal.Quotient.mk (J i) (f i))
  refine ⟨g, funext fun i => ?_⟩
  rw [Polynomial.aeval_pi_apply₂, ← hf i]
  have hmem := hJ i (Ideal.Quotient.eq.mp (hg i))
  change F i (g - f i) = 0 at hmem
  exact sub_eq_zero.mp (by simpa only [map_sub] using hmem)

/-- Every endomorphism over an algebraically closed field commutes with a cyclic endomorphism.

Decompose its polynomial module by the torsion structure theorem over a PID and translate
the action on each block so the block eigenvalues are pairwise distinct. -/
theorem exists_commute_isCyclicVector [IsAlgClosed K] [Module.Finite K M] (B : Module.End K M) :
    ∃ (A : Module.End K M) (v : M), Commute B A ∧ IsCyclicVector A v := by
  classical
  have ht : Module.IsTorsion K[X] (Module.AEval K M B) := by
    obtain ⟨f, hmonic, hf⟩ := LinearMap.exists_monic_and_aeval_eq_zero K B
    intro m
    refine ⟨⟨f, mem_nonZeroDivisors_iff_ne_zero.mpr hmonic.ne_zero⟩, ?_⟩
    apply (Module.AEval.of K M B).symm.injective
    change (Module.AEval.of K M B).symm (f • m) = (Module.AEval.of K M B).symm 0
    rw [Module.AEval.of_symm_smul, hf, zero_smul, map_zero]
  obtain ⟨ι, _, p, hp, e, ⟨ψ⟩⟩ := Module.equiv_directSum_of_isTorsion ht
  let I := fun i => Ideal.span ({p i ^ e i} : Set K[X])
  let Q := fun i => K[X] ⧸ I i
  let w₀ : Module.AEval K M B ≃ₗ[K[X]] ∀ i, Q i :=
    ψ.trans (DirectSum.linearEquivFunOnFintype K[X] ι Q)
  let w : M ≃ₗ[K] ∀ i, Q i := (Module.AEval.of K M B).trans (w₀.restrictScalars K)
  have hroot (i : ι) : ∃ α : K, p i ∣ X - C α := by
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (p i) (degree_pos_of_irreducible (hp i)).ne'
    exact ⟨α, ((irreducible_X_sub_C α).associated_of_dvd (hp i)
      (dvd_iff_isRoot.mpr hα)).symm.dvd⟩
  choose α hα using hroot
  let β : ι → K := fun i => Infinite.natEmbedding K ((Fintype.equivFin ι i).val)
  have hβ : Function.Injective β :=
    (Infinite.natEmbedding K).injective.comp (Fin.val_injective.comp (Fintype.equivFin ι).injective)
  let x : ∀ i, Q i := fun i => Ideal.Quotient.mk (I i) X
  let u : ∀ i, Q i := fun i => Ideal.Quotient.mk (I i) (X + C (β i - α i))
  let l := Algebra.lmul K (∀ i, Q i)
  let g := LinearEquiv.conjAlgEquiv K w.symm
  have hw (m : M) : w (B m) = x * w m := by
    change w₀ ((Module.AEval.of K M B) (B • m)) = _
    rw [← Module.AEval.X_smul_of (R := K) B m, map_smul]
    rfl
  have hB : g (l x) = B := by
    ext m
    change w.symm (x * w m) = B m
    rw [← hw, w.symm_apply_apply]
  refine ⟨g (l u), w.symm 1, ?_, ?_⟩
  · rw [← hB]
    exact ((Commute.all x u).map l).map g
  · intro m
    obtain ⟨f, hf⟩ := aeval_shiftedBlocks_surjective p e α β hβ hα (w m)
    refine ⟨f, ?_⟩
    change Polynomial.aeval (g (l u)) f (w.symm 1) = m
    rw [Polynomial.aeval_algHom_apply g, Polynomial.aeval_algHom_apply l]
    change w.symm (Polynomial.aeval u f * w (w.symm 1)) = m
    rw [w.apply_symm_apply, mul_one, show Polynomial.aeval u f = w m from hf,
      w.symm_apply_apply]


end UnionCorr
