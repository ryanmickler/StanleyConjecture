import StanleyConj.GeoKrullProofs
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Codimension on affine components

For an affine domain of finite type over a field, the dimension of the
closure of a prime plus its height is at least the dimension of the domain.
This direction of the dimension formula turns an upper bound on the size of
the cycle-addition locus into a lower bound on the height of its primes.
-/

namespace UnionCorr.Isospectral
noncomputable section

/-- An embedding of affine domains over a field gives an inequality on their
dimensions. Noether normalization identifies each dimension with the
transcendence degree over the ground field (Stacks Project, Tag 00P0). -/
theorem affineDim_le_of_injective {k A B : Type} [Field k] [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra k A] [Algebra k B] [Algebra.FiniteType k A]
    [Algebra.FiniteType k B] (f : A →ₐ[k] B) (hf : Function.Injective f) :
    ringKrullDim A ≤ ringKrullDim B := by
  obtain ⟨a, g, hg, ig, ha⟩ := Geo.KrullAux.exists_noether k A
  obtain ⟨b, h, hh, ih, hb⟩ := Geo.KrullAux.exists_noether k B
  have ht := trdeg_le_of_injective f hf
  rw [Geo.KrullAux.trdeg_eq_of_integral a g hg ig, Geo.KrullAux.trdeg_eq_of_integral b h hh ih] at ht
  rw [ha, hb]
  exact_mod_cast ht

/-- Adjoining one variable preserves the lower dimension inequality at all
primes. For an extended prime the quotient gains one dimension. For any
larger prime over the same contraction the height gains at least one. -/
private theorem polynomial_height_dimension_step (k A : Type) [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] [IsNoetherianRing A] (d : ℕ)
    (h : ∀ (q : Ideal A) [q.IsPrime], (d : WithBot ℕ∞) ≤ q.height + ringKrullDim (A ⧸ q))
    (P : Ideal (Polynomial A)) [P.IsPrime] :
    ((d+1 : ℕ) : WithBot ℕ∞) ≤ P.height + ringKrullDim (Polynomial A ⧸ P) := by
  let q := P.comap Polynomial.C
  let Q := q.map Polynomial.C
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have : Q.IsPrime := Ideal.isPrime_map_C_of_isPrime
  have : Q.LiesOver q := by
    constructor
    apply le_antisymm Ideal.le_comap_map
    intro r hr
    simpa only [Polynomial.algebraMap_eq, Polynomial.coeff_C_zero] using ((Ideal.mem_map_C_iff.mp hr) 0)
  have hht : q.height ≤ Q.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q Q]
    exact le_self_add
  have hQ : Q ≤ P := Ideal.map_comap_le
  have hstep := add_le_add_left (h q) (1 : WithBot ℕ∞)
  rw [Nat.cast_add, Nat.cast_one]
  refine hstep.trans ?_
  rcases hQ.eq_or_lt with he | hlt
  · rw [← he, ← (Ideal.polynomialQuotientEquivQuotientPolynomial q).ringKrullDim,
      Polynomial.ringKrullDim_of_isNoetherianRing, add_assoc]
    exact add_le_add_left (WithBot.coe_le_coe.mpr hht) _
  · have hht' := (add_le_add_left hht 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
    have hdim := affineDim_le_of_injective (P.quotientMapₐ (Polynomial.CAlgHom (R := k)) (I := q) le_rfl)
      Ideal.quotientMap_injective
    rw [add_right_comm]
    exact add_le_add (by exact_mod_cast hht') hdim

/-- On affine space the dimension of the closure of a prime and its height
sum to at least the number of coordinates. The proof adds one coordinate at
a time and considers the contraction of the prime. -/
private theorem mvPolynomial_height_dimension (k : Type) [Field k] (d : ℕ)
    (P : Ideal (MvPolynomial (Fin d) k)) [P.IsPrime] :
    (d : WithBot ℕ∞) ≤ P.height + ringKrullDim (MvPolynomial (Fin d) k ⧸ P) := by
  induction d with
  | zero =>
    have hz := ringKrullDim_nonneg_of_nontrivial (R := MvPolynomial (Fin 0) k ⧸ P)
    simpa using add_le_add (show (0 : WithBot ℕ∞) ≤ (P.height : WithBot ℕ∞) from WithBot.coe_le_coe.mpr zero_le) hz
  | succ d ih =>
    let e := MvPolynomial.finSuccEquiv k d
    let Q := P.map e.toRingHom
    have : Q.IsPrime := Ideal.map_isPrime_of_equiv e.toRingEquiv
    have h := polynomial_height_dimension_step k _ d ih Q
    have he := ringKrullDim_eq_of_ringEquiv (R := MvPolynomial (Fin (d+1)) k ⧸ P)
      (S := Polynomial (MvPolynomial (Fin d) k) ⧸ Q) (Ideal.quotientEquivAlg P Q e rfl).toRingEquiv
    rw [← e.toRingEquiv.height_map P, he]
    exact h

/-- For an affine domain of finite type over a field, the dimension minus
the dimension of a prime closure is a lower bound on that prime's height.
Noether normalization and going down reduce this direction of the dimension
formula to affine space. See Stacks Project, Lemma 10.116.3, Tag 00P1. -/
theorem affineDim_le_height_add_quotient (k A : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (P : Ideal A) [P.IsPrime] :
    ringKrullDim A ≤ P.height + ringKrullDim (A ⧸ P) := by
  obtain ⟨d, f, hinj, hint, hd⟩ := Geo.KrullAux.exists_noether k A
  let B := MvPolynomial (Fin d) k
  let : Algebra B A := f.toRingHom.toAlgebra
  let : Algebra.IsIntegral B A := ⟨hint⟩
  let : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  let q := P.under B
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let : IsIntegrallyClosed B := inferInstanceAs (IsIntegrallyClosed (MvPolynomial (Fin d) k))
  have hh : q.height ≤ P.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q P]
    exact le_self_add
  have hq : q.IsPrime := Ideal.comap_isPrime _ _
  have hdim := affineDim_le_of_injective (P.quotientMapₐ f (I := q) le_rfl) Ideal.quotientMap_injective
  rw [hd]
  exact (mvPolynomial_height_dimension k d q).trans (add_le_add (WithBot.coe_le_coe.mpr hh) hdim)

/-- Passing to the reduction preserves Krull dimension because every prime
contains the nilradical. -/
theorem ringKrullDim_reduction_eq (A : Type) [CommRing A] :
    ringKrullDim (A ⧸ (⊥ : Ideal A).radical) = ringKrullDim A := by
  rw [ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical, PrimeSpectrum.zeroLocus_bot]
  exact Order.krullDim_eq_of_orderIso OrderIso.Set.univ

/-- A prime in an affine chart has height at least `m` if its closure has
dimension at most `n` and it lies on an irreducible closed subset of dimension
at least `m+n`. The ambient coordinate ring may have nilpotents or several
components. Prime chains computed on the chosen subset lift to the chart. -/
theorem height_ge_of_component_dimension (k A : Type) [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] {I P : Ideal A} [I.IsPrime] [P.IsPrime]
    (hIP : I ≤ P) (m n : ℕ) (hI : ((m+n : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ I))
    (hP : ringKrullDim (A ⧸ P) ≤ (n : WithBot ℕ∞)) : (m : ℕ∞) ≤ P.height := by
  let Q := P.map (Ideal.Quotient.mk I)
  have : Q.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hIP
  have hd := affineDim_le_height_add_quotient k (A ⧸ I) Q
  have he := ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hIP)
  rw [show ringKrullDim ((A ⧸ I) ⧸ Q) = ringKrullDim (A ⧸ P) from he] at hd
  let q : PrimeSpectrum (A ⧸ I) := ⟨Q,inferInstance⟩
  let f := PrimeSpectrum.comap (Ideal.Quotient.mk I)
  have hmono : StrictMono f := RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective
  have hq := Order.height_le_height_apply_of_strictMono f hmono q
  rw [← q.height_eq_orderHeight, ← (f q).height_eq_orderHeight] at hq
  change Q.height ≤ (Q.comap (Ideal.Quotient.mk I)).height at hq
  dsimp only [Q] at hq
  rw [Ideal.comap_map_mk hIP] at hq
  have hb := (hI.trans hd).trans (add_le_add (WithBot.coe_le_coe.mpr hq) hP)
  have hb' : (m : ℕ∞) + n ≤ P.height + n := by exact_mod_cast hb
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top n)).mp hb'

end
end UnionCorr.Isospectral
