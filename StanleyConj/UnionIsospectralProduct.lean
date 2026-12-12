import StanleyConj.UnionIsospectralSplit
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The ordered-spectrum product over a local base

The ordered spectrum of a finite free plane quotient is prescribed by the characteristic
polynomial of multiplication by each polynomial. On the locus where a coordinate separates two
blocks by units, splitting and disjoint union give inverse maps on the families with prescribed
ordered spectra. This is the family calculation for Haiman's Lemma 3.3.1
(arXiv:math/0010246v2, pp. 9-10). The comparison with the reduced Hilbert--Chow fibre product
is not used or asserted here.
-/

open MvPolynomial

namespace UnionCorr.Isospectral

noncomputable section

variable {R : Type*} [CommRing R]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The polynomial whose roots are the values of `f` at the ordered points, with repetitions. -/
def orderedPolynomial (P : ι → Fin 2 → R) (f : MvPolynomial (Fin 2) R) : Polynomial R :=
  ∏ i, (Polynomial.X - Polynomial.C (eval (P i) f))

/-- Concatenating two tuples multiplies their ordered characteristic polynomials, even for tuples
with coincident points. -/
theorem orderedPolynomial_sumElim (P : ι → Fin 2 → R) (Q : κ → Fin 2 → R)
    (f : MvPolynomial (Fin 2) R) :
    orderedPolynomial (Sum.elim P Q) f = orderedPolynomial P f * orderedPolynomial Q f := by
  simp only [orderedPolynomial, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- The quotient is finite free, and multiplication by each polynomial has the characteristic
polynomial prescribed by the ordered points. -/
structure HasOrderedSpectrum (I : Ideal (MvPolynomial (Fin 2) R)) (P : ι → Fin 2 → R) : Prop where
  finite : Module.Finite R (MvPolynomial (Fin 2) R ⧸ I)
  free : Module.Free R (MvPolynomial (Fin 2) R ⧸ I)
  charpoly_eq (f : MvPolynomial (Fin 2) R) :
    letI := finite
    letI := free
    (Algebra.lmul R (MvPolynomial (Fin 2) R ⧸ I) (Ideal.Quotient.mk I f)).charpoly =
      orderedPolynomial P f

/-- Substituting the plane polynomial into its ordered spectrum polynomial gives the product
defining the block equation. -/
private theorem aeval_orderedPolynomial (P : ι → Fin 2 → R) (f : MvPolynomial (Fin 2) R) :
    Polynomial.aeval f (orderedPolynomial P f) = blockEquation f P := by
  simp only [orderedPolynomial, blockEquation, map_prod, map_sub, Polynomial.aeval_X,
    Polynomial.aeval_C, MvPolynomial.algebraMap_eq]

/-- Cayley--Hamilton gives the equation used to split the finite family. -/
theorem HasOrderedSpectrum.blockEquation_mem {I : Ideal (MvPolynomial (Fin 2) R)}
    {P : ι → Fin 2 → R} (hI : HasOrderedSpectrum I P) (f : MvPolynomial (Fin 2) R) :
    blockEquation f P ∈ I := by
  let := hI.finite
  let := hI.free
  have hch := Algebra.aeval_self_charpoly_lmul (R := R) (Ideal.Quotient.mk I f)
  rw [hI.charpoly_eq f] at hch
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  calc
    Ideal.Quotient.mk I (blockEquation f P) =
        Polynomial.aeval (Ideal.Quotient.mk I f) (orderedPolynomial P f) := by
      rw [← aeval_orderedPolynomial P f]
      exact (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ R I) f _).symm
    _ = 0 := hch

/-- The rank of the free quotient with prescribed ordered spectrum is the number of labels. -/
theorem HasOrderedSpectrum.finrank_eq [Nontrivial R] {I : Ideal (MvPolynomial (Fin 2) R)}
    {P : ι → Fin 2 → R} (hI : HasOrderedSpectrum I P) :
    Module.finrank R (MvPolynomial (Fin 2) R ⧸ I) = Fintype.card ι := by
  let := hI.finite
  let := hI.free
  have h := hI.charpoly_eq 0
  rw [map_zero, map_zero, LinearMap.charpoly_zero] at h
  simp only [orderedPolynomial, map_zero, sub_zero, Finset.prod_const,
    Finset.card_univ] at h
  simpa only [Polynomial.natDegree_X_pow] using congrArg Polynomial.natDegree h

/-- A polynomial in the family ideal has nilpotent value at each ordered point. An ordered
point over a nonreduced base need not itself factor through the family quotient. -/
theorem HasOrderedSpectrum.isNilpotent_eval_of_mem [Nontrivial R]
    {I : Ideal (MvPolynomial (Fin 2) R)} {P : ι → Fin 2 → R}
    (hI : HasOrderedSpectrum I P) {f : MvPolynomial (Fin 2) R} (hf : f ∈ I) (i : ι) :
    IsNilpotent (eval (P i) f) := by
  let := hI.finite
  let := hI.free
  have hpoly := hI.charpoly_eq f
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero, LinearMap.charpoly_zero] at hpoly
  have hroot : (Polynomial.evalRingHom (eval (P i) f)) (orderedPolynomial P f) = 0 := by
    rw [orderedPolynomial, map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Polynomial.evalRingHom]
  refine ⟨Module.finrank R (MvPolynomial (Fin 2) R ⧸ I), ?_⟩
  rw [← hpoly, map_pow] at hroot
  simpa only [show (Polynomial.evalRingHom (eval (P i) f)) Polynomial.X =
    eval (P i) f from Polynomial.eval_X] using hroot

/-- A product decomposition into finite free algebras factors the characteristic polynomial of
multiplication into its two block polynomials. -/
private theorem lmul_charpoly_of_equiv {A A₁ A₂ : Type*}
    [CommRing A] [CommRing A₁] [CommRing A₂] [Algebra R A] [Algebra R A₁] [Algebra R A₂]
    [Module.Finite R A] [Module.Finite R A₁] [Module.Finite R A₂]
    [Module.Free R A] [Module.Free R A₁] [Module.Free R A₂]
    (e : A ≃ₐ[R] A₁ × A₂) (x : A) :
    (Algebra.lmul R A x).charpoly =
      (Algebra.lmul R A₁ (e x).1).charpoly * (Algebra.lmul R A₂ (e x).2).charpoly := by
  have he :
      e.toLinearEquiv.conj (Algebra.lmul R A x) =
        (Algebra.lmul R A₁ (e x).1).prodMap (Algebra.lmul R A₂ (e x).2) := by
    apply LinearMap.ext
    intro y
    change e (x * e.symm y) = ((e x).1 * y.1, (e x).2 * y.2)
    rw [map_mul, AlgEquiv.apply_symm_apply]
    rfl
  rw [← LinearMap.charpoly_prodMap, ← he, LinearEquiv.charpoly_conj]

/-- If all labels evaluate the test polynomial to zero, its ordered spectrum polynomial is a pure
power of the variable. -/
private theorem orderedPolynomial_of_zero {P : ι → Fin 2 → R} {f : MvPolynomial (Fin 2) R}
    (hf : ∀ i, eval (P i) f = 0) :
    orderedPolynomial P f = Polynomial.X ^ Fintype.card ι := by
  simp [orderedPolynomial, hf]

/-- If all labels evaluate the test polynomial to one, its ordered spectrum polynomial is the
corresponding power of the variable minus one. -/
private theorem orderedPolynomial_of_one {P : ι → Fin 2 → R} {f : MvPolynomial (Fin 2) R}
    (hf : ∀ i, eval (P i) f = 1) :
    orderedPolynomial P f = (Polynomial.X - 1) ^ Fintype.card ι := by
  simp [orderedPolynomial, hf]

/-- The order at zero of the product of powers of X − 1 and X is the exponent of X over a
nontrivial ring. -/
private theorem trailingDegree_X_sub_one_pow_mul_X_pow [Nontrivial R] (m n : ℕ) :
    (((Polynomial.X : Polynomial R) - 1) ^ m * Polynomial.X ^ n).natTrailingDegree = n := by
  have hnz : Polynomial.constantCoeff (((Polynomial.X : Polynomial R) - 1) ^ m) ≠ 0 := by
    rw [map_pow, map_sub, map_one]
    have hu : IsUnit ((-1 : R) ^ m) := (isUnit_one.neg).pow m
    simpa only [show Polynomial.constantCoeff (Polynomial.X : Polynomial R) = 0 from
      Polynomial.coeff_X_zero, zero_sub] using hu.ne_zero
  have hp : (((Polynomial.X : Polynomial R) - 1) ^ m) ≠ 0 := fun hp => hnz (by simp [hp])
  rw [Polynomial.natTrailingDegree_mul_X_pow hp,
    Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hnz, zero_add]

/-- Swapping the two entire blocks of labels preserves the ordered spectrum condition. -/
private theorem HasOrderedSpectrum.swap {I : Ideal (MvPolynomial (Fin 2) R)}
    {P : ι → Fin 2 → R} {Q : κ → Fin 2 → R} (hI : HasOrderedSpectrum I (Sum.elim P Q)) :
    HasOrderedSpectrum I (Sum.elim Q P) := by
  refine ⟨hI.finite, hI.free, fun f => ?_⟩
  simpa only [orderedPolynomial_sumElim, mul_comm (orderedPolynomial P f)] using hI.charpoly_eq f

/-- When the two separating equations are coprime and both summand quotients are finite free, the
first summand has the first block as its ordered spectrum. -/
private theorem hasOrderedSpectrum_split_left_of_free [Nontrivial R]
    {I : Ideal (MvPolynomial (Fin 2) R)}
    {P : ι → Fin 2 → R} {Q : κ → Fin 2 → R} (hI : HasOrderedSpectrum I (Sum.elim P Q))
    (h : MvPolynomial (Fin 2) R) (hc : IsCoprime (blockEquation h P) (blockEquation h Q))
    [Module.Finite R (MvPolynomial (Fin 2) R ⧸ addEquation I (blockEquation h P))]
    [Module.Free R (MvPolynomial (Fin 2) R ⧸ addEquation I (blockEquation h P))]
    [Module.Finite R (MvPolynomial (Fin 2) R ⧸ addEquation I (blockEquation h Q))]
    [Module.Free R (MvPolynomial (Fin 2) R ⧸ addEquation I (blockEquation h Q))] :
    HasOrderedSpectrum (addEquation I (blockEquation h P)) P := by
  let p := blockEquation h P
  let q := blockEquation h Q
  let L := addEquation I p
  let K := addEquation I q
  let A := MvPolynomial (Fin 2) R ⧸ I
  let A₁ := MvPolynomial (Fin 2) R ⧸ L
  let A₂ := MvPolynomial (Fin 2) R ⧸ K
  have hpq : p * q ∈ I := by
    rw [← blockEquation_sumElim h P Q]
    exact hI.blockEquation_mem h
  let e : A ≃ₐ[R] A₁ × A₂ := splitQuotientAlgEquiv R I hc hpq
  let : Module.Finite R A := hI.finite
  let : Module.Free R A := hI.free
  let : Module.Finite R A₁ := ‹_›
  let : Module.Free R A₁ := ‹_›
  let : Module.Finite R A₂ := ‹_›
  let : Module.Free R A₂ := ‹_›
  have hc' := hc
  obtain ⟨a, b, hab⟩ := hc'
  change a * p + b * q = 1 at hab
  have hpL : Ideal.Quotient.mk L p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (mem_addEquation I p)
  have hqK : Ideal.Quotient.mk K q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (mem_addEquation I q)
  have heL : Ideal.Quotient.mk L (b * q) = 1 := by
    have he := congrArg (Ideal.Quotient.mk L) hab
    simpa only [map_add, map_mul, hpL, mul_zero, zero_add, map_one] using he
  have heP (i : ι) : eval (P i) (b * q) = 1 := by
    have he := congrArg (eval (P i)) hab
    simpa only [map_add, map_mul, show eval (P i) p = 0 from eval_blockEquation h P i,
      mul_zero, zero_add, map_one] using he
  have heQ (j : κ) : eval (Q j) (b * q) = 0 := by
    rw [map_mul, show eval (Q j) q = 0 from eval_blockEquation h Q j, mul_zero]
  have hproject (f : MvPolynomial (Fin 2) R) :
      (Algebra.lmul R A₁ (Ideal.Quotient.mk L f)).charpoly *
        Polynomial.X ^ Module.finrank R A₂ =
      orderedPolynomial P f * Polynomial.X ^ Fintype.card κ := by
    have hsplit := lmul_charpoly_of_equiv e (Ideal.Quotient.mk I ((b * q) * f))
    change (Algebra.lmul R (MvPolynomial (Fin 2) R ⧸ I)
      (Ideal.Quotient.mk I ((b * q) * f))).charpoly = _ at hsplit
    have hemk : e (Ideal.Quotient.mk I ((b * q) * f)) =
        (Ideal.Quotient.mk L f, (0 : A₂)) := by
      change splitQuotientAlgEquiv R I hc hpq _ = _
      rw [splitQuotientAlgEquiv_mk]
      apply Prod.ext
      · change Ideal.Quotient.mk L ((b * q) * f) = Ideal.Quotient.mk L f
        rw [map_mul, heL, one_mul]
      · change Ideal.Quotient.mk K ((b * q) * f) = 0
        rw [map_mul, map_mul, hqK, mul_zero, zero_mul]
    rw [hemk, Prod.fst, Prod.snd, map_zero, LinearMap.charpoly_zero,
      hI.charpoly_eq, orderedPolynomial_sumElim] at hsplit
    have hval (i : ι) : eval (P i) ((b * q) * f) = eval (P i) f := by
      rw [map_mul, heP, one_mul]
    have hval' (j : κ) : eval (Q j) ((b * q) * f) = 0 := by rw [map_mul, heQ, zero_mul]
    rw [orderedPolynomial_of_zero hval'] at hsplit
    simpa only [orderedPolynomial, hval] using hsplit.symm
  have hrank : Module.finrank R A₂ = Fintype.card κ := by
    have hproj := hproject 1
    rw [map_one, map_one, LinearMap.charpoly_one, orderedPolynomial_of_one (fun _ => map_one _)]
      at hproj
    simpa only [trailingDegree_X_sub_one_pow_mul_X_pow] using
      congrArg Polynomial.natTrailingDegree hproj
  refine ⟨inferInstanceAs (Module.Finite R A₁), inferInstanceAs (Module.Free R A₁), fun f => ?_⟩
  have hf := hproject f
  rw [hrank] at hf
  exact (Polynomial.monic_X_pow (Fintype.card κ)).isRegular.right hf

/-- Over a local base, a comaximal splitting of a finite free plane quotient again gives a finite
free quotient for each selected factor. -/
private theorem cluster_finite_free [IsLocalRing R] {I : Ideal (MvPolynomial (Fin 2) R)}
    {p q : MvPolynomial (Fin 2) R} (hc : IsCoprime p q) (hpq : p * q ∈ I)
    [Module.Finite R (MvPolynomial (Fin 2) R ⧸ I)] [Module.Free R (MvPolynomial (Fin 2) R ⧸ I)] :
    Module.Finite R (MvPolynomial (Fin 2) R ⧸ addEquation I p) ∧
      Module.Free R (MvPolynomial (Fin 2) R ⧸ addEquation I p) := by
  let A₁ := MvPolynomial (Fin 2) R ⧸ addEquation I p
  let A₂ := MvPolynomial (Fin 2) R ⧸ addEquation I q
  let e := (splitQuotientAlgEquiv R I hc hpq).toLinearEquiv
  let : Module.Finite R (A₁ × A₂) := Module.Finite.equiv e
  let : Module.Flat R (A₁ × A₂) := Module.Flat.of_linearEquiv e.symm
  let : Module.Finite R A₁ :=
    Module.Finite.of_surjective (LinearMap.fst R A₁ A₂) fun x => ⟨(x, 0), rfl⟩
  let : Module.Flat R A₁ := Module.Flat.of_retract (LinearMap.inl R A₁ A₂)
    (LinearMap.fst R A₁ A₂) (LinearMap.ext fun _ => rfl)
  exact ⟨‹_›, Module.free_of_flat_of_isLocalRing⟩

/-- The disjoint union has ordered spectrum given by concatenation of the blocks. -/
theorem HasOrderedSpectrum.inf {I J : Ideal (MvPolynomial (Fin 2) R)}
    {P : ι → Fin 2 → R} {Q : κ → Fin 2 → R}
    (hI : HasOrderedSpectrum I P) (hJ : HasOrderedSpectrum J Q) (hIJ : IsCoprime I J) :
    HasOrderedSpectrum (I ⊓ J) (Sum.elim P Q) := by
  let := hI.finite
  let := hJ.finite
  let := hI.free
  let := hJ.free
  let e := quotientInfAlgEquiv R I J hIJ
  let := Module.Finite.equiv e.symm.toLinearEquiv
  let := Module.Free.of_equiv e.symm.toLinearEquiv
  refine ⟨‹_›, ‹_›, fun f => ?_⟩
  have he := lmul_charpoly_of_equiv e (Ideal.Quotient.mk (I ⊓ J) f)
  simpa only [e, quotientInfAlgEquiv_mk, hI.charpoly_eq, hJ.charpoly_eq,
    orderedPolynomial_sumElim] using he

/-- The ordered-spectrum fibre of a fixed disjoint union is the product of the two
ordered-spectrum fibres on the principal open specified by `a`. The polynomial `a`
vanishes on the left family and is `1` on the right family. The open requires the
left labels to avoid the locus `a = 1` and the right labels to avoid `a = 0`.
The equivalence of conditions also applies over nonreduced bases when both factors are
finite free. -/
theorem hasOrderedSpectrum_inf_iff_on_open_of_free [Nontrivial R]
    {L M : Ideal (MvPolynomial (Fin 2) R)}
    [Module.Finite R (MvPolynomial (Fin 2) R ⧸ L)] [Module.Free R (MvPolynomial (Fin 2) R ⧸ L)]
    [Module.Finite R (MvPolynomial (Fin 2) R ⧸ M)] [Module.Free R (MvPolynomial (Fin 2) R ⧸ M)]
    {P : ι → Fin 2 → R} {Q : κ → Fin 2 → R} (a : MvPolynomial (Fin 2) R)
    (ha : a ∈ L) (hb : 1 - a ∈ M)
    (hP : ∀ i, IsUnit (1 - eval (P i) a)) (hQ : ∀ j, IsUnit (eval (Q j) a)) :
    HasOrderedSpectrum (L ⊓ M) (Sum.elim P Q) ↔ HasOrderedSpectrum L P ∧ HasOrderedSpectrum M Q := by
  have haM : Ideal.Quotient.mk M a = 1 := by
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hb
    rw [map_sub, map_one, sub_eq_zero] at hz
    exact hz.symm
  have hab : IsCoprime a (1 - a) := ⟨1, 1, by simp⟩
  refine ⟨?_, fun ⟨hL, hM⟩ => hL.inf hM (isCoprime_of_mem hab ha hb)⟩
  intro hI
  have hzero : a * (1 - a) ∈ L ⊓ M :=
    Ideal.mem_inf.mpr ⟨L.mul_mem_right _ ha, M.mul_mem_left _ hb⟩
  have hnil (i : ι) : IsNilpotent (eval (P i) a) := by
    obtain ⟨n, hn⟩ := hI.isNilpotent_eval_of_mem hzero (Sum.inl i)
    change (eval (P i) (a * (1 - a))) ^ n = 0 at hn
    rw [map_mul, map_sub, map_one, mul_pow, ((hP i).pow n).mul_left_eq_zero] at hn
    exact ⟨n, hn⟩
  have hsep (i : ι) (j : κ) : IsUnit (eval (P i) a - eval (Q j) a) := by
    simpa only [sub_eq_add_neg, add_comm] using
      (hnil i).isUnit_add_left_of_commute (hQ j).neg (Commute.all _ _)
  let p := blockEquation a P
  let q := blockEquation a Q
  have hprod : p * q ∈ L ⊓ M := by
    rw [← blockEquation_sumElim a P Q]
    exact hI.blockEquation_mem a
  have hpM : IsUnit (Ideal.Quotient.mk M p) := by
    simp only [p, blockEquation, map_prod]
    apply IsUnit.prod_iff.mpr
    intro i _
    rw [map_sub, haM, ← map_one (Ideal.Quotient.mk M), ← map_one (C : R →+* MvPolynomial (Fin 2) R),
      ← map_sub, ← map_sub]
    exact (hP i).map ((Ideal.Quotient.mk M).comp C)
  have hqL : IsUnit (Ideal.Quotient.mk L q) := by
    simp only [q, blockEquation, map_prod]
    apply IsUnit.prod_iff.mpr
    intro j _
    rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_sub]
    exact ((hQ j).map ((Ideal.Quotient.mk L).comp C)).neg
  have hpL : p ∈ L := by
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_inf.mp hprod).1
    rw [map_mul, hqL.mul_left_eq_zero] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz
  have hqM : q ∈ M := by
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_inf.mp hprod).2
    rw [map_mul, hpM.mul_right_eq_zero] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz
  have hc := isCoprime_blockEquation a P Q hsep
  have hl := addEquation_inf_eq_left hc hpL hqM
  have hr : addEquation (L ⊓ M) q = M := by
    rw [inf_comm]
    exact addEquation_inf_eq_left hc.symm hqM hpL
  change addEquation (L ⊓ M) p = L at hl
  let : Module.Finite R (MvPolynomial (Fin 2) R ⧸ addEquation (L ⊓ M) p) := by
    rw [hl]
    infer_instance
  let : Module.Free R (MvPolynomial (Fin 2) R ⧸ addEquation (L ⊓ M) p) := by
    rw [hl]
    infer_instance
  let : Module.Finite R (MvPolynomial (Fin 2) R ⧸ addEquation (L ⊓ M) q) := by
    rw [hr]
    infer_instance
  let : Module.Free R (MvPolynomial (Fin 2) R ⧸ addEquation (L ⊓ M) q) := by
    rw [hr]
    infer_instance
  have hleft : HasOrderedSpectrum (addEquation (L ⊓ M) p) P :=
    hasOrderedSpectrum_split_left_of_free hI a hc
  have hright : HasOrderedSpectrum (addEquation (L ⊓ M) q) Q :=
    hasOrderedSpectrum_split_left_of_free hI.swap a hc.symm
  exact ⟨hl ▸ hleft, hr ▸ hright⟩

variable [IsLocalRing R]

/-- Each cluster restriction has the ordered spectrum of its own labelled block. -/
theorem HasOrderedSpectrum.split {I : Ideal (MvPolynomial (Fin 2) R)}
    {P : ι → Fin 2 → R} {Q : κ → Fin 2 → R} (hI : HasOrderedSpectrum I (Sum.elim P Q))
    (h : MvPolynomial (Fin 2) R) (hsep : ∀ i j, IsUnit (eval (P i) h - eval (Q j) h)) :
    HasOrderedSpectrum (addEquation I (blockEquation h P)) P ∧
      HasOrderedSpectrum (addEquation I (blockEquation h Q)) Q := by
  let := hI.finite
  let := hI.free
  let p := blockEquation h P
  let q := blockEquation h Q
  have hc := isCoprime_blockEquation h P Q hsep
  have hpq : p * q ∈ I := by
    rw [← blockEquation_sumElim h P Q]
    exact hI.blockEquation_mem h
  obtain ⟨hfp, hbp⟩ := cluster_finite_free hc hpq
  obtain ⟨hfq, hbq⟩ := cluster_finite_free hc.symm (mul_comm p q ▸ hpq)
  exact ⟨hasOrderedSpectrum_split_left_of_free hI h hc,
    hasOrderedSpectrum_split_left_of_free hI.swap h hc.symm⟩

/-- Over a field, the radical of the quotient ideal consists of the polynomials
vanishing at the ordered points. The multiplicities enter the power obtained
from Cayley–Hamilton. -/
theorem HasOrderedSpectrum.mem_radical_iff_eval_eq_zero {k : Type*} [Field k]
    {I : Ideal (MvPolynomial (Fin 2) k)} {P : ι → Fin 2 → k}
    (hI : HasOrderedSpectrum I P) (f : MvPolynomial (Fin 2) k) :
    f ∈ I.radical ↔ ∀ i, eval (P i) f = 0 := by
  constructor
  · rintro ⟨n, hn⟩ i
    have h := (hI.isNilpotent_eval_of_mem hn i).eq_zero
    rw [map_pow] at h
    by_contra hf
    exact (pow_ne_zero _ hf) h
  · intro h
    refine ⟨Fintype.card ι, ?_⟩
    simpa [blockEquation, h] using hI.blockEquation_mem f

/-- Split an ordered spectrum in two blocks whose input families have disjoint
supports. The factors of the output have the radicals of the respective input
ideals and the colengths of their label sets. This is the field-valued splitting
used in Haiman, Lemma 3.3.1. -/
theorem HasOrderedSpectrum.exists_split_with_radicals {k : Type*} [Field k]
    {I L M : Ideal (MvPolynomial (Fin 2) k)} {P : ι → Fin 2 → k} {Q : κ → Fin 2 → k}
    (hI : HasOrderedSpectrum I (Sum.elim P Q)) (hL : HasOrderedSpectrum L P)
    (hM : HasOrderedSpectrum M Q) (hc : IsCoprime L M) :
    ∃ L' M', I = L' ⊓ M' ∧ IsCoprime L' M' ∧ HasOrderedSpectrum L' P ∧ HasOrderedSpectrum M' Q ∧
      L'.radical = L.radical ∧ M'.radical = M.radical := by
  obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp hc
  have hP (i : ι) : eval (P i) a = 0 := (hL.isNilpotent_eval_of_mem ha i).eq_zero
  have hQ (j : κ) : eval (Q j) a = 1 := by
    have hz := congrArg (eval (Q j)) hab
    rwa [map_add, (hM.isNilpotent_eval_of_mem hb j).eq_zero, add_zero, map_one] at hz
  have hsep (i : ι) (j : κ) : IsUnit (eval (P i) a - eval (Q j) a) := by
    rw [hP i, hQ j, zero_sub]
    exact isUnit_one.neg
  let l := blockEquation a P
  let m := blockEquation a Q
  have he : IsCoprime l m := isCoprime_blockEquation a P Q hsep
  have hm : l * m ∈ I := by
    rw [← blockEquation_sumElim]
    exact hI.blockEquation_mem a
  obtain ⟨hL', hM'⟩ := hI.split a hsep
  refine ⟨addEquation I l, addEquation I m, (addEquation_inf_addEquation he hm).symm,
    isCoprime_of_mem he (mem_addEquation _ _) (mem_addEquation _ _), hL', hM', ?_, ?_⟩
  · ext f
    exact (hL'.mem_radical_iff_eval_eq_zero f).trans (hL.mem_radical_iff_eval_eq_zero f).symm
  · ext f
    exact (hM'.mem_radical_iff_eval_eq_zero f).trans (hM.mem_radical_iff_eval_eq_zero f).symm

/-- The version of the disjoint-spectrum criterion over a local base, where freeness of the
factors follows from the spectrum condition for the union. -/
theorem hasOrderedSpectrum_inf_iff_on_open {L M : Ideal (MvPolynomial (Fin 2) R)}
    {P : ι → Fin 2 → R} {Q : κ → Fin 2 → R} (a : MvPolynomial (Fin 2) R)
    (ha : a ∈ L) (hb : 1 - a ∈ M)
    (hP : ∀ i, IsUnit (1 - eval (P i) a)) (hQ : ∀ j, IsUnit (eval (Q j) a)) :
    HasOrderedSpectrum (L ⊓ M) (Sum.elim P Q) ↔ HasOrderedSpectrum L P ∧ HasOrderedSpectrum M Q := by
  have hc := isCoprime_of_mem (show IsCoprime a (1 - a) from ⟨1, 1, by simp⟩) ha hb
  refine ⟨fun hI => ?_, fun ⟨hL, hM⟩ => hL.inf hM hc⟩
  let := hI.finite
  let := hI.free
  have hl : addEquation (L ⊓ M) a = L := addEquation_inf_eq_left
    (show IsCoprime a (1 - a) from ⟨1, 1, by simp⟩) ha hb
  have hr : addEquation (L ⊓ M) (1 - a) = M := by
    rw [inf_comm]
    exact addEquation_inf_eq_left (show IsCoprime (1 - a) a from ⟨1, 1, by simp⟩) hb ha
  have hz : a * (1 - a) ∈ L ⊓ M :=
    Ideal.mem_inf.mpr ⟨L.mul_mem_right _ ha, M.mul_mem_left _ hb⟩
  obtain ⟨hfL, hbL⟩ := cluster_finite_free (show IsCoprime a (1 - a) from ⟨1, 1, by simp⟩) hz
  obtain ⟨hfM, hbM⟩ := cluster_finite_free (show IsCoprime (1 - a) a from ⟨1, 1, by simp⟩)
    (mul_comm a (1 - a) ▸ hz)
  rw [hl] at hfL hbL
  rw [hr] at hfM hbM
  exact (hasOrderedSpectrum_inf_iff_on_open_of_free a ha hb hP hQ).mp hI

/-- The two factor fibres already lie in the principal open. Thus their product is the
restriction of the ordered-spectrum fibre of the union, as a condition on local bases. -/
theorem hasOrderedSpectrum_inf_on_open_iff {L M : Ideal (MvPolynomial (Fin 2) R)}
    {P : ι → Fin 2 → R} {Q : κ → Fin 2 → R} (a : MvPolynomial (Fin 2) R)
    (ha : a ∈ L) (hb : 1 - a ∈ M) :
    (HasOrderedSpectrum (L ⊓ M) (Sum.elim P Q) ∧ (∀ i, IsUnit (1 - eval (P i) a)) ∧
      (∀ j, IsUnit (eval (Q j) a))) ↔ HasOrderedSpectrum L P ∧ HasOrderedSpectrum M Q := by
  refine ⟨fun ⟨hI, hP, hQ⟩ => (hasOrderedSpectrum_inf_iff_on_open a ha hb hP hQ).mp hI, ?_⟩
  rintro ⟨hL, hM⟩
  have hP (i : ι) : IsUnit (1 - eval (P i) a) := (hL.isNilpotent_eval_of_mem ha i).isUnit_one_sub
  have hQ (j : κ) : IsUnit (eval (Q j) a) := by
    have hnil := hM.isNilpotent_eval_of_mem hb j
    rw [map_sub, map_one] at hnil
    simpa only [sub_sub_cancel] using hnil.isUnit_one_sub
  exact ⟨(hasOrderedSpectrum_inf_iff_on_open a ha hb hP hQ).mpr ⟨hL, hM⟩, hP, hQ⟩

/-- The analogue of Haiman's product for finite free families with prescribed ordered spectra,
over a local base and on the open where the chosen coordinate separates the blocks. -/
def orderedSpectrumProductEquiv (P : ι → Fin 2 → R) (Q : κ → Fin 2 → R)
    (h : MvPolynomial (Fin 2) R) (hsep : ∀ i j, IsUnit (eval (P i) h - eval (Q j) h)) :
    {I : Ideal (MvPolynomial (Fin 2) R) // HasOrderedSpectrum I (Sum.elim P Q)} ≃
      {I : Ideal (MvPolynomial (Fin 2) R) // HasOrderedSpectrum I P} ×
      {J : Ideal (MvPolynomial (Fin 2) R) // HasOrderedSpectrum J Q} where
  toFun I := (⟨addEquation I.1 (blockEquation h P), (I.2.split h hsep).1⟩,
    ⟨addEquation I.1 (blockEquation h Q), (I.2.split h hsep).2⟩)
  invFun IJ := ⟨IJ.1.1 ⊓ IJ.2.1, IJ.1.2.inf IJ.2.2
    (isCoprime_of_mem (isCoprime_blockEquation h P Q hsep)
      (IJ.1.2.blockEquation_mem h) (IJ.2.2.blockEquation_mem h))⟩
  left_inv I := Subtype.ext (addEquation_inf_addEquation (isCoprime_blockEquation h P Q hsep) <| by
    rw [← blockEquation_sumElim h P Q]
    exact I.2.blockEquation_mem h)
  right_inv IJ := by
    have hc := isCoprime_blockEquation h P Q hsep
    have hp := IJ.1.2.blockEquation_mem h
    have hq := IJ.2.2.blockEquation_mem h
    refine Prod.ext (Subtype.ext (addEquation_inf_eq_left hc hp hq)) (Subtype.ext ?_)
    change addEquation (IJ.1.1 ⊓ IJ.2.1) (blockEquation h Q) = IJ.2.1
    rw [inf_comm]
    exact addEquation_inf_eq_left hc.symm hq hp

/-- The two product identifications agree wherever both separating coordinates apply. -/
theorem orderedSpectrumProductEquiv_eq (P : ι → Fin 2 → R) (Q : κ → Fin 2 → R)
    (h h' : MvPolynomial (Fin 2) R)
    (hs : ∀ i j, IsUnit (eval (P i) h - eval (Q j) h))
    (hs' : ∀ i j, IsUnit (eval (P i) h' - eval (Q j) h')) :
    orderedSpectrumProductEquiv P Q h hs = orderedSpectrumProductEquiv P Q h' hs' := by
  have he : (orderedSpectrumProductEquiv P Q h hs).symm =
      (orderedSpectrumProductEquiv P Q h' hs').symm := by
    apply Equiv.ext
    intro IJ
    exact Subtype.ext rfl
  simpa only [Equiv.symm_symm] using congrArg Equiv.symm he

/-- Two finite blocks of plane points disjoint across blocks can be separated by a linear
projection whose slope belongs to a prescribed infinite subfield. -/
private theorem exists_separating_slope {k F : Type*} [Field k] [Field F] (slope : k →+* F)
    [Infinite k]
    (P : ι → Fin 2 → F) (Q : κ → Fin 2 → F) (hne : ∀ i j, P i ≠ Q j) :
    ∃ a : k, ∀ i j, P i 0 + slope a * P i 1 ≠ Q j 0 + slope a * Q j 1 := by
  let bad : ι × κ → F := fun (i, j) => (Q j 0 - P i 0) / (P i 1 - Q j 1)
  obtain ⟨a, ha⟩ := ((Set.finite_range bad).preimage slope.injective.injOn).exists_notMem
  refine ⟨a, fun i j hij => ?_⟩
  by_cases h : P i 1 = Q j 1
  · apply hne i j
    funext k
    fin_cases k
    · rw [h] at hij
      exact add_right_cancel hij
    · exact h
  · apply ha
    refine ⟨(i, j), ?_⟩
    change (Q j 0 - P i 0) / (P i 1 - Q j 1) = slope a
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    rw [mul_sub]
    linear_combination -hij

/-- A scalar slope separates any two finite blocks whose points are distinct across the blocks
in the residue field. In a local algebra the resulting differences are units. -/
theorem exists_separating_linear (k : Type*) [Field k] [Infinite k] [Algebra k R]
    (P : ι → Fin 2 → R) (Q : κ → Fin 2 → R)
    (hne : ∀ i j, IsLocalRing.residue R ∘ P i ≠ IsLocalRing.residue R ∘ Q j) :
    ∃ a : k, ∀ i j,
      IsUnit (eval (P i) (X 0 + C (algebraMap k R a) * X 1) -
        eval (Q j) (X 0 + C (algebraMap k R a) * X 1)) := by
  let slope := (IsLocalRing.residue R).comp (algebraMap k R)
  obtain ⟨a, ha⟩ := exists_separating_slope slope
    (fun i => IsLocalRing.residue R ∘ P i) (fun j => IsLocalRing.residue R ∘ Q j) hne
  refine ⟨a, fun i j => (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_⟩
  simpa only [map_sub, map_add, map_mul, eval_X, eval_C, Function.comp_apply, slope,
    RingHom.comp_apply] using sub_ne_zero.mpr (ha i j)

/-- On the cross-block disjoint locus of a local algebra over an infinite field, the ordered
spectrum of the union determines and is determined by the two ordered-spectrum families. -/
def orderedSpectrumProductOfDisjoint (k : Type*) [Field k] [Infinite k] [Algebra k R]
    (P : ι → Fin 2 → R) (Q : κ → Fin 2 → R)
    (hne : ∀ i j, IsLocalRing.residue R ∘ P i ≠ IsLocalRing.residue R ∘ Q j) :
    {I : Ideal (MvPolynomial (Fin 2) R) // HasOrderedSpectrum I (Sum.elim P Q)} ≃
      {I : Ideal (MvPolynomial (Fin 2) R) // HasOrderedSpectrum I P} ×
      {J : Ideal (MvPolynomial (Fin 2) R) // HasOrderedSpectrum J Q} :=
  let hsep := exists_separating_linear k P Q hne
  orderedSpectrumProductEquiv P Q (X 0 + C (algebraMap k R hsep.choose) * X 1) hsep.choose_spec

end

end UnionCorr.Isospectral
