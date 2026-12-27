import StanleyConj.HookRibbonOffBlockCoordinates
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Submodule

/-!
# Localizing the off-block argument

For *Exact prefix and circular counts*, §5 at `prefix_count.md` at
`6ea539c`, the sign and derivations are initially defined on the affine
ring. We extend them to the localization at the specified point. Clearing a
denominator allows the tangent test to be made entirely on the affine ring.
-/

noncomputable section

namespace SymFun.HookRibbon.OffBlock

open IsLocalRing KaehlerDifferential

universe u

variable {K : Type*} [Field K] {R : Type u} [CommRing R] [Algebra K R]

/-- Extend a derivation to a localization by base change of Kähler differentials. -/
theorem exists_local_derivation (M : Submonoid R) (S : Type*) [CommRing S]
    [Algebra K S] [Algebra R S] [IsScalarTower K R S] [IsLocalization M S]
    (d : Derivation K R R) :
    ∃ δ : Derivation K S S, ∀ r : R, δ (algebraMap R S r) = algebraMap R S (d r) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := S) M
  let f := (Algebra.linearMap R S).comp d.liftKaehlerDifferential
  let e := tensorKaehlerEquivOfFormallyEtale K R S
  refine ⟨((f.liftBaseChange S).comp e.symm.toLinearMap).compDer (D K S), fun r => ?_⟩
  change f.liftBaseChange S (e.symm (D K S (algebraMap R S r))) = _
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul,
    one_smul]
  change algebraMap R S (d.liftKaehlerDifferential (D K R r)) = _
  rw [Derivation.liftKaehlerDifferential_comp_D]

variable {P L : Ideal R} [P.IsPrime] {t : R}

/-- The affine sign extends to the local ring at any prime containing
the off-block ideal, and is still the identity modulo the extended ideal. -/
theorem exists_local_sign (hL : L ≤ P) (σ : R →ₐ[K] R) (hσ : ∀ r, r - σ r ∈ L) :
    let S := Localization.AtPrime P
    let f := algebraMap R S
    ∃ τ : S →ₐ[K] S, (∀ r : R, τ (f r) = f (σ r)) ∧ ∀ z, z - τ z ∈ L.map f := by
  let S := Localization.AtPrime P
  let f := algebraMap R S
  have hp : P = P.comap σ := by
    ext r
    change r ∈ P ↔ σ r ∈ P
    constructor
    · intro hr
      simpa using P.sub_mem hr (hL (hσ r))
    · intro hr
      simpa using P.add_mem (hL (hσ r)) hr
  let τ := Localization.localAlgHom P P σ hp
  have hτ (r : R) : τ (f r) = f (σ r) := Localization.localRingHom_to_map P P σ.toRingHom hp r
  refine ⟨τ, hτ, fun z => ?_⟩
  let q := Ideal.Quotient.mk (L.map f)
  have he (r : R) : q (f r) = q (τ (f r)) := by
    rw [hτ]
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    exact Ideal.mem_map_of_mem _ (hσ r)
  obtain ⟨⟨r, u⟩, hz⟩ := IsLocalization.surj P.primeCompl z
  change z * f u = f r at hz
  apply Ideal.Quotient.eq.mp
  apply ((IsLocalization.map_units S u).map q).mul_right_cancel
  have hh := he r
  rw [← hz, map_mul, map_mul τ, map_mul, ← he u] at hh
  exact hh

/-- The parameter is non-nilpotent in the local ring if its powers are
regular on the affine ring. No irreducibility of the total space is needed. -/
theorem local_pow_ne_zero (P : Ideal R) [P.IsPrime]
    (hreg : ∀ (n : ℕ) (r : R), r * t ^ n = 0 → r = 0) (n : ℕ) :
    algebraMap R (Localization.AtPrime P) t ^ n ≠ 0 := by
  rw [← map_pow, Ne, IsLocalization.map_eq_zero_iff P.primeCompl]
  rintro ⟨u, hu⟩
  exact u.property ((hreg n u hu).symm ▸ P.zero_mem)

variable {κ : Type*}

/-- Detection of affine linear terms on the off-block ideal modulo the
parameter, tested at the prime `P`. -/
def DetectsAffine (P L : Ideal R) (t : R) (d : κ → Derivation K R R) : Prop :=
  ∀ x ∈ L, (∀ i, d i x ∈ P) → x ∈ P ^ 2 ⊔ Ideal.span {t}

/-- Clear a unit denominator in the localized ideal. The derivative of
the denominator contributes zero at the point because the fraction belongs
to the maximal ideal. -/
theorem detects_local (hL : L ≤ P) (d : κ → Derivation K R R)
    (hd : DetectsAffine P L t d)
    (δ : κ → Derivation K (Localization.AtPrime P) (Localization.AtPrime P))
    (he : ∀ i r, δ i (algebraMap R (Localization.AtPrime P) r) =
      algebraMap R (Localization.AtPrime P) (d i r)) :
    let S := Localization.AtPrime P
    DetectsAffine (maximalIdeal S) (L.map (algebraMap R S)) (algebraMap R S t) δ := by
  let S := Localization.AtPrime P
  let f := algebraMap R S
  intro _ z hz hδ
  have hz' : z ∈ maximalIdeal S := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P]
    exact Ideal.map_mono hL hz
  obtain ⟨⟨x, u⟩, hzu⟩ :=
    (IsLocalization.mem_map_algebraMap_iff P.primeCompl S (I := L)).mp hz
  change z * f u = f x at hzu
  have hx := hd x x.property fun i => by
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff S P _).mp
    rw [← he, ← hzu, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact (maximalIdeal S).add_mem (Ideal.mul_mem_right _ _ hz')
      (Ideal.mul_mem_left _ _ (hδ i))
  have h := Ideal.mem_map_of_mem f hx
  rw [← hzu, Ideal.map_sup, Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal,
    Ideal.map_span, Set.image_singleton] at h
  obtain ⟨v, hv⟩ := (IsLocalization.map_units S u).exists_right_inv
  have hm := Ideal.mul_mem_right v _ h
  rwa [mul_assoc, hv, mul_one] at hm

variable [CharZero K] [IsNoetherianRing R] [Fintype κ] {ι : Type*} {y : ι → R}

/-- Affine specialization at a prime containing the off-block entries and the
parameter. The sign and derivations need only be given before localization.
All elements outside the prime remain nonzero in the target field. -/
theorem exists_field_of_affine (hgen : Ideal.span (Set.range y) = L)
    (hL : L ≤ P) (ht : t ∈ P) (hreg : ∀ (n : ℕ) (r : R), r * t ^ n = 0 → r = 0)
    (σ : R →ₐ[K] R) (hσ : ∀ r, r - σ r ∈ L) (hy : ∀ i, σ (y i) = -y i)
    (hfix : σ t = t) (d : κ → Derivation K R R) (hd : DetectsAffine P L t d)
    (hdt : ∀ i, d i t = 0) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F) (φ : R →ₐ[K] F),
      (∀ z ∈ L, φ z = 0) ∧ φ t ≠ 0 ∧ ∀ z ∉ P, φ z ≠ 0 := by
  let S := Localization.AtPrime P
  let f := algebraMap R S
  choose δ he using fun i => exists_local_derivation P.primeCompl S (d i)
  obtain ⟨τ, hτ, hmod⟩ := exists_local_sign hL σ hσ
  have hg : Ideal.span (Set.range fun i => f (y i)) = L.map f := by
    rw [← hgen, Ideal.map_span, ← Set.range_comp]
    rfl
  have hl : L.map f ≤ maximalIdeal S := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P]
    exact Ideal.map_mono hL
  have htm : f t ∈ maximalIdeal S :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S P _).mpr ht
  have h2 : IsUnit (2 : S) := by
    simpa only [map_ofNat] using
      (isUnit_iff_ne_zero.mpr (two_ne_zero (α := K))).map (algebraMap K S)
  have hsep : Separates (L.map f) δ := by
    intro z hz hδ
    rw [← inf_special_eq_mul hg hl htm h2 τ.toRingHom hmod
      (fun i => (hτ _).trans (by rw [hy, map_neg])) ((hτ _).trans (by rw [hfix]))]
    exact ⟨hz, detects_local hL d hd δ he z hz
      fun i => (residue_eq_zero_iff _).mp (hδ i)⟩
  have hδt (i) : δ i (f t) = 0 := (he i t).trans (by rw [hdt, map_zero])
  obtain ⟨F, _, _, ψ, hψ, hψt, hu⟩ :=
    exists_field_of_separates hl δ hsep hδt (local_pow_ne_zero P hreg)
  exact ⟨F, inferInstance, inferInstance, ψ.comp (IsScalarTower.toAlgHom K R S),
    fun z hz => hψ _ (Ideal.mem_map_of_mem f hz), hψt, fun z hz =>
      hu _ ((IsLocalization.AtPrime.isUnit_to_map_iff S P z).mpr hz)⟩

end SymFun.HookRibbon.OffBlock
