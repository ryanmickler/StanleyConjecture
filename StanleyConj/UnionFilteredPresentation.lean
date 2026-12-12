import StanleyConj.UnionFilteredJets
import StanleyConj.UnionFKDerivedRestriction
import StanleyConj.WGACor44Initial

/-!
# Polynomial presentations of localized jets

A polynomial chart maps onto an affine ring, then into the local ring at
the origin. An additional quotient can be taken after localization. At
finite jet order every denominator has a polynomial inverse modulo the
cutoff. Consequently the polynomial relations of the jet are exactly the
original relations together with the degree cutoff.
-/

open MvPolynomial
namespace UnionCorr.FilteredTrace
open StairTC
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {σ : Type*}

/-- The monomial cutoff ideal is the indicated power of the origin ideal.
This is an equality in the polynomial ring, before imposing equations. -/
theorem degGe_eq_origin_power (n : ℕ) :
    (degGe n : Ideal (MvPolynomial σ ℂ)) = WGA.ptIdeal 0 ^ n := by
  classical
  refine le_antisymm (WGA.Cor44Init.degGe_le_ptIdeal_pow n) ?_
  induction n with
  | zero => exact fun f _ => mem_degGe_zero f
  | succ n ih =>
    rw [pow_succ, Ideal.mul_le]
    intro a ha b hb
    rw [WGA.mem_ptIdeal, eval_zero] at hb
    exact mul_mem_degGe (ih ha) (mem_degGe_one hb)

variable {S R : Type*} [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
variable [Algebra S R] [IsScalarTower ℂ S R]
variable {π : MvPolynomial σ ℂ →ₐ[ℂ] S} {J : Ideal (MvPolynomial σ ℂ)}

omit [Algebra ℂ R] [IsScalarTower ℂ S R] in
/-- In the quotient by any ideal containing the degree cutoff, a
denominator whose constant term is nonzero can be cancelled. This proves
that passing to the local ring adds no new relations in any finite jet. -/
theorem mem_localized_cutoff (D : Submonoid S) [IsLocalization D R]
    (hπ : Function.Surjective π) (hker : RingHom.ker π.toRingHom ≤ J)
    (hD : ∀ f, π f ∈ D → constantCoeff f ≠ 0) (n : ℕ) (f : MvPolynomial σ ℂ) :
    algebraMap S R (π f) ∈ (J ⊔ degGe n).map ((algebraMap S R).comp π.toRingHom) ↔
      f ∈ J ⊔ degGe n := by
  let L := J ⊔ degGe n
  refine ⟨?_, fun hf => Ideal.mem_map_of_mem ((algebraMap S R).comp π.toRingHom) hf⟩
  rw [← Ideal.map_map, IsLocalization.algebraMap_mem_map_algebraMap_iff D R]
  rintro ⟨a,ha,haf⟩
  obtain ⟨d,rfl⟩ := hπ a
  have hc : (L.map π.toRingHom).comap π.toRingHom = L :=
    (Ideal.comap_map_of_surjective' π.toRingHom hπ L).trans
      (sup_eq_left.mpr (hker.trans le_sup_left))
  have hdf : d * f ∈ L := by
    rw [← hc]
    change π (d * f) ∈ L.map π.toRingHom
    rw [map_mul]
    exact haf
  have hu := isUnit_mk_of_degGe_le (J := L) (k := n) le_sup_right (hD d ha)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hu.mul_right_inj.mp
  rw [mul_zero, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hdf

variable {M : Type*} [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]

/-- The map from the ambient polynomial ring onto jets of a cyclic module
over the localization, computed on its chosen generator. -/
def polynomialJetMap (π : MvPolynomial σ ℂ →ₐ[ℂ] S) (q : R →ₗ[R] M)
    (I : Ideal R) (n : ℕ) : MvPolynomial σ ℂ →ₗ[ℂ] Jets I M n :=
  (jet I n).comp ((q.restrictScalars ℂ).comp ((IsScalarTower.toAlgHom ℂ S R).comp π).toLinearMap)

/-- The polynomial map to the localized jet is surjective and its
kernel is exactly the original defining ideal plus the monomial cutoff.
The presentation permits any ideal containing the chart relations,
including the chart itself and the scheme-theoretic union. -/
theorem polynomialJetMap_presentation (D : Submonoid S) [IsLocalization D R]
    (hπ : Function.Surjective π) (hker : RingHom.ker π.toRingHom ≤ J)
    (hD : ∀ f, π f ∈ D → constantCoeff f ≠ 0) (q : R →ₗ[R] M) (hq : Function.Surjective q)
    (he : q.ker = J.map ((algebraMap S R).comp π.toRingHom))
    {I : Ideal R} (hI : I = (WGA.ptIdeal 0).map ((algebraMap S R).comp π.toRingHom)) (n : ℕ) :
    Function.Surjective (polynomialJetMap π q I n) ∧
      ∀ f, polynomialJetMap π q I n f = 0 ↔ f ∈ J ⊔ degGe n := by
  let ψ := (algebraMap S R).comp π.toRingHom
  have hk (r : R) : jet I n (q r) = 0 ↔ r ∈ (J ⊔ degGe n).map ψ := by
    have hs : (I ^ n • (⊤ : Submodule R R)).map q = I ^ n • (⊤ : Submodule R M) := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hq]
    rw [jet_eq_zero, ← hs, ← Submodule.mem_comap, Submodule.comap_map_eq, he,
      show I ^ n • (⊤ : Submodule R R) = I ^ n from Ideal.mul_top _, sup_comm,
      Ideal.map_sup, degGe_eq_origin_power, Ideal.map_pow, hI]
  refine ⟨?_, fun f => (hk (ψ f)).trans (mem_localized_cutoff (R := R) D hπ hker hD n f)⟩
  intro v
  obtain ⟨y,rfl⟩ := jet_surjective I n v
  obtain ⟨r,rfl⟩ := hq y
  obtain ⟨⟨a,s⟩, hr⟩ := IsLocalization.surj D r
  obtain ⟨f,rfl⟩ := hπ a
  obtain ⟨d,hd⟩ := hπ s.val
  change r * algebraMap S R s.val = algebraMap S R (π f) at hr
  rw [← hd] at hr
  let L := J ⊔ degGe n
  have hu := isUnit_mk_of_degGe_le (J := L) (k := n) le_sup_right
    (hD d (hd.symm ▸ s.property))
  obtain ⟨u,hu⟩ := hu.exists_right_inv
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective u
  have hmem : d * g - 1 ∈ L := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_mul, map_one, hu, sub_self]
  refine ⟨f * g, ?_⟩
  change jet I n (q (ψ (f * g))) = jet I n (q r)
  rw [← sub_eq_zero, ← map_sub, ← map_sub, hk]
  have hf : r * ψ d = ψ f := hr
  have hmul := Ideal.mul_mem_left (L.map ψ) r (Ideal.mem_map_of_mem ψ hmem)
  rw [map_sub, map_mul, map_one, mul_sub, mul_one, ← mul_assoc, hf, ← map_mul] at hmul
  exact hmul

end
end UnionCorr.FilteredTrace
