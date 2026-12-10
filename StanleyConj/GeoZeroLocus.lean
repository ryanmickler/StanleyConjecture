import StanleyConj.GeoExternal
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The dimension of a set covered by zero sets

`Geo.krullDim_le_of_zeroLocus_subset`: if the zero set of `I ⊆ ℂ[σ]` is covered by the zero sets of
finitely many ideals `J k`, each of dimension `≤ d`, then `dim ℂ[σ]/I ≤ d`. A consequence of the
Nullstellensatz, proved here.

**Sources.** Stacks Project (version of 14 July 2026), Chapter 10 (Commutative Algebra): Theorem
10.34.1 (tag 00FV, Hilbert Nullstellensatz) and Lemma 10.17.7 (tag 00E5, primes of `R/I`). No
source prints the statement in this form.

It is in its own file because it needs the instance `IsAlgClosed ℂ` (`Complex.isAlgClosed`,
`Mathlib.Analysis.Complex.Polynomial.Basic`), and importing that file into `GeoExternal.lean` makes
several later files time out. Its users are `GeoDimsMinus.lean` and `GeoDimsPlus.lean`.
-/

open MvPolynomial

namespace Geo

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
/-- A prime of `ℂ[σ]` containing `I` contains one of the `J k`, `k ∈ s`, when the zero set of `I`
is covered by the zero sets of the `J k` (Nullstellensatz). -/
private lemma exists_le_of_zeroLocus_subset {ι : Type*} (I : Ideal (MvPolynomial σ ℂ))
    (s : Finset ι) (J : ι → Ideal (MvPolynomial σ ℂ))
    (h : zeroLocus ℂ I ⊆ ⋃ k ∈ s, zeroLocus ℂ (J k)) (P : Ideal (MvPolynomial σ ℂ))
    (hP : P.IsPrime) (hIP : I ≤ P) : ∃ k ∈ s, J k ≤ P := by
  refine hP.inf_le'.1 ?_
  calc s.inf J ≤ vanishingIdeal ℂ (zeroLocus ℂ I) := by
        intro f hf
        refine (mem_vanishingIdeal_iff).2 fun x hx => ?_
        obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 (h hx)
        exact hxk f (Finset.inf_le (f := J) hk hf)
    _ = I.radical := vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I
    _ ≤ P := hP.radical_le_iff.2 hIP

/-- A chain of primes of `R ⧸ I` whose first member pulls back to an ideal of `R` containing `J`
gives a chain of primes of `R ⧸ J` of the same length. -/
private lemma length_le_ringKrullDim_quotient {R : Type*} [CommRing R] (I J : Ideal R)
    (p : LTSeries (PrimeSpectrum (R ⧸ I)))
    (hJ : J ≤ p.head.asIdeal.comap (Ideal.Quotient.mk I)) :
    (p.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ J) := by
  have hJle : ∀ i, J ≤ (p i).asIdeal.comap (Ideal.Quotient.mk I) := fun i =>
    hJ.trans (Ideal.comap_mono (p.monotone (Fin.zero_le i)))
  let q : LTSeries (PrimeSpectrum (R ⧸ J)) :=
    { length := p.length
      toFun := fun i => ⟨((p i).asIdeal.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk J), by
        haveI : ((p i).asIdeal.comap (Ideal.Quotient.mk I)).IsPrime := Ideal.comap_isPrime _ _
        exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (by rw [Ideal.mk_ker]; exact hJle i)⟩
      step := fun i => by
        show (_ : PrimeSpectrum (R ⧸ J)) < _
        rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
        have hlt : (p (Fin.castSucc i)).asIdeal < (p i.succ).asIdeal :=
          (PrimeSpectrum.asIdeal_lt_asIdeal _ _).2 (p.step i)
        have hlt' : (p (Fin.castSucc i)).asIdeal.comap (Ideal.Quotient.mk I) <
            (p i.succ).asIdeal.comap (Ideal.Quotient.mk I) :=
          lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq =>
            hlt.ne (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective heq)
        refine lt_of_le_of_ne (Ideal.map_mono hlt'.le) fun heq => hlt'.ne ?_
        have := congrArg (Ideal.comap (Ideal.Quotient.mk J)) heq
        rwa [Ideal.comap_map_mk (hJle _), Ideal.comap_map_mk (hJle _)] at this }
  exact Order.LTSeries.length_le_krullDim q

/-- **The dimension of a set covered by zero sets**: if the zero set of `I` is covered by the zero
sets of the `J k`, `k ∈ s`, each of dimension `≤ d`, then `dim ℂ[σ]/I ≤ d`. Here `zeroLocus` is
Mathlib's `MvPolynomial.zeroLocus`, a subset of `σ → ℂ`. It is a textbook consequence of the
Nullstellensatz that no source prints in this form.

**Proof.** Every `f ∈ ⨅_{k∈s} J_k` vanishes on `⋃_k zeroLocus (J k) ⊇ zeroLocus I`, so
`f ∈ vanishingIdeal (zeroLocus I) = √I` (Nullstellensatz, Mathlib
`MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`, for `ℂ` algebraically closed and `σ` finite;
Stacks Project, version ed88ff78, Theorem 10.34.1, tag 00FV). A prime `P ⊇ I` contains `√I`, hence
`⨅_k J_k`, hence some `J_k` (`exists_le_of_zeroLocus_subset`). A chain of primes of `ℂ[σ]/I` lifts to
a chain of primes of `ℂ[σ]` containing `I`, hence containing some `J_k`, and so gives a chain of the
same length in `ℂ[σ]/J_k` (`length_le_ringKrullDim_quotient`; Stacks Lemma 10.17.7, tag 00E5). So
`krullDim I ≤ krullDim (J k) ≤ d`. -/
theorem krullDim_le_of_zeroLocus_subset {ι : Type*} (I : Ideal (MvPolynomial σ ℂ))
    (s : Finset ι) (J : ι → Ideal (MvPolynomial σ ℂ))
    (h : zeroLocus ℂ I ⊆ ⋃ k ∈ s, zeroLocus ℂ (J k)) (d : WithBot ℕ∞)
    (hJ : ∀ k ∈ s, krullDim (J k) ≤ d) : krullDim I ≤ d := by
  refine iSup_le fun p => ?_
  obtain ⟨k, hk, hJk⟩ := exists_le_of_zeroLocus_subset I s J h _
    (Ideal.comap_isPrime (Ideal.Quotient.mk I) p.head.asIdeal)
    (Ideal.mk_ker.symm.le.trans (Ideal.ker_le_comap _))
  exact (length_le_ringKrullDim_quotient I (J k) p hJk).trans (hJ k hk)

end Geo
