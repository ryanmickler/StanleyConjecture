import StanleyConj.GeoKrullProofs
import StacksFrontier.RingTheory.Spectrum.Prime.LocalDimension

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
  rw [Geo.KrullAux.ringKrullDim_eq_trdeg k A, Geo.KrullAux.ringKrullDim_eq_trdeg k B]
  apply WithBot.coe_le_coe.mpr
  apply Cardinal.toENat.monotone'
  simpa using trdeg_le_of_injective f hf

/-- For a finite type domain over a field, the codimension of a prime
plus the dimension of its closure bounds the dimension of the domain.
We use the equality in the Axiom Math proof of Stacks Project,
Lemma 10.116.3 ([00P1](https://stacks.math.columbia.edu/tag/00P1)). -/
theorem affineDim_le_height_add_quotient (k A : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (P : Ideal A) [P.IsPrime] :
    ringKrullDim A ≤ P.height + ringKrullDim (A ⧸ P) :=
  (Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_eq_height_add_ringKrullDim_quotient
    k A P).le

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
