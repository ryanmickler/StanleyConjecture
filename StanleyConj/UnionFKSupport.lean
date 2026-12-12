import StanleyConj.UnionFKProductIdeals
import StanleyConj.UnionIsospectralSplit
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The affine support criterion for the restriction kernel

The affine arguments of Steps 4 and 5 of Theorem F.1 in `union_correspondence_note.tex`.
For quotient algebras, equivariant homomorphisms are determined by the image of `1`.
On a principal open containing the input product fibre, the containment test is unchanged
by localization. The support criterion uses the localized fibre equality as a hypothesis.
-/

open scoped TensorProduct

namespace UnionCorr

section EquivariantHom

variable {K A G : Type*} [Field K] [CommRing A] [Algebra K A] [Monoid G]
variable {I J : Ideal A}
variable [MulSemiringAction G (A ⧸ I)] [MulSemiringAction G (A ⧸ J)]

/-- An ambient-linear map from a quotient is determined by its value on the class of one. -/
theorem quotientHom_apply_mk (φ : (A ⧸ I) →ₗ[A] (A ⧸ J)) (a : A) :
    φ (Ideal.Quotient.mk I a) = Ideal.Quotient.mk J a * φ 1 := by
  rw [← Ideal.Quotient.algebraMap_eq I, Algebra.algebraMap_eq_smul_one, map_smul,
    Algebra.smul_def, Ideal.Quotient.algebraMap_eq]

/-- A map taking the class of one to a unit forces every source relation
to vanish in the target quotient. -/
theorem quotientIdeal_le_of_isUnit_apply_one (φ : (A ⧸ I) →ₗ[A] (A ⧸ J)) (hu : IsUnit (φ 1)) :
    I ≤ J := by
  intro a ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← hu.mul_left_eq_zero, ← quotientHom_apply_mk, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

/-- An equivariant quotient-module map is scalar on the class of `1` if the invariants
of its target are the constants. -/
theorem equivariant_quotientHom_apply_one (φ : (A ⧸ I) →ₗ[A] (A ⧸ J))
    (hφ : ∀ (g : G) x, φ (g • x) = g • φ x)
    (hconst : ∀ b : A ⧸ J, (∀ g : G, g • b = b) → ∃ c : K, algebraMap K (A ⧸ J) c = b) :
    ∃ c : K, algebraMap K (A ⧸ J) c = φ 1 :=
  hconst _ (fun g => by rw [← hφ, smul_one])

/-- In the containment case the quotient map generates the equivariant homomorphisms,
and the scalar coefficient is unique. -/
theorem equivariant_quotientHom_eq_smul_factor (h : I ≤ J) (hproper : J ≠ ⊤)
    (φ : (A ⧸ I) →ₗ[A] (A ⧸ J)) (hφ : ∀ (g : G) x, φ (g • x) = g • φ x)
    (hconst : ∀ b : A ⧸ J, (∀ g : G, g • b = b) → ∃ c : K, algebraMap K (A ⧸ J) c = b) :
    ∃! c : K, φ = c • (Ideal.Quotient.factorₐ A h).toLinearMap := by
  let : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hproper
  obtain ⟨c, hc⟩ := equivariant_quotientHom_apply_one φ hφ hconst
  refine ⟨c, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [quotientHom_apply_mk, ← hc, LinearMap.smul_apply, Algebra.smul_def, mul_comm]
    rfl
  · intro d hd
    apply (algebraMap K (A ⧸ J)).injective
    rw [hc, hd, LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_one, ←
      Algebra.algebraMap_eq_smul_one]

/-- The affine calculation in Theorem F.1, Step 4: a nonzero equivariant module map exists
exactly when the target subscheme is contained in the source subscheme. The source and target
actions must agree with the ambient action on functions. -/
theorem exists_equivariant_quotientHom_ne_zero_iff_le [MulSemiringAction G A]
    (hI : ∀ (g : G) (a : A), g • Ideal.Quotient.mk I a = Ideal.Quotient.mk I (g • a))
    (hJ : ∀ (g : G) (a : A), g • Ideal.Quotient.mk J a = Ideal.Quotient.mk J (g • a))
    (hproper : J ≠ ⊤)
    (hconst : ∀ b : A ⧸ J, (∀ g : G, g • b = b) → ∃ c : K, algebraMap K (A ⧸ J) c = b) :
    (∃ φ : (A ⧸ I) →ₗ[A] (A ⧸ J), φ ≠ 0 ∧ ∀ (g : G) x, φ (g • x) = g • φ x) ↔ I ≤ J := by
  let : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hproper
  constructor
  · rintro ⟨φ, hφ₀, hφ⟩
    have hone : φ 1 ≠ 0 := by
      intro h
      apply hφ₀
      apply LinearMap.ext
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [quotientHom_apply_mk, h, mul_zero, LinearMap.zero_apply]
    obtain ⟨c, hc⟩ := equivariant_quotientHom_apply_one φ hφ hconst
    have hc₀ : c ≠ 0 := by
      rintro rfl
      exact hone (by simpa using hc.symm)
    have hu : IsUnit (φ 1) := hc ▸ (isUnit_iff_ne_zero.mpr hc₀).map (algebraMap K (A ⧸ J))
    exact quotientIdeal_le_of_isUnit_apply_one φ hu
  · intro h
    let φ := Ideal.Quotient.factorₐ A h
    refine ⟨φ.toLinearMap, ?_, ?_⟩
    · intro hz
      exact (one_ne_zero : (1 : A ⧸ J) ≠ 0) (by simpa [φ] using LinearMap.congr_fun hz 1)
    · intro g x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change φ (g • Ideal.Quotient.mk I a) = g • Ideal.Quotient.mk J a
      rw [hI, hJ]
      rfl

end EquivariantHom

section Localization

variable {C T : Type*} [CommRing C] [CommRing T] [Algebra C T]

/-- If the closed subscheme defined by `J` lies in `D(s)`, its containment in another
closed subscheme can be tested inside `D(s)`. -/
theorem ideal_le_iff_map_away_of_isUnit {s : C} [IsLocalization.Away s T]
    (I J : Ideal C) (hs : IsUnit (Ideal.Quotient.mk J s)) :
    I ≤ J ↔ I.map (algebraMap C T) ≤ J.map (algebraMap C T) := by
  refine ⟨Ideal.map_mono, fun h a ha => ?_⟩
  have hm := h (Ideal.mem_map_of_mem (algebraMap C T) ha)
  obtain ⟨t, ht, hta⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers s) T J a).mp hm
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp ht
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hta
  rw [map_mul, map_pow, (hs.pow n).mul_right_eq_zero] at hz
  exact Ideal.Quotient.eq_zero_iff_mem.mp hz

end Localization

section DisjointSupport

open Isospectral

variable {K A B D T : Type*} [Field K] [CommRing A] [CommRing B] [CommRing D] [CommRing T]
variable [Algebra K A] [Algebra K B] [Algebra (A ⊗[K] B) T]

/-- The affine implication of the fibre equality in Theorem F.1, Step 5.

Here `F` is the ideal of the output fibre, and `leftFibre` and `rightFibre` assign
the ideals of the two smaller fibres. The localized equality `hlocal` is the assertion
about isospectral fibres that requires Haiman's geometric input. The quotient by the
input product ideal must already have `s` invertible. -/
theorem fibreIdeal_le_productIdeal_iff_eq_inf
    (leftFibre : Ideal D → Ideal A) (rightFibre : Ideal D → Ideal B)
    (hinjL : Function.Injective leftFibre) (hinjM : Function.Injective rightFibre)
    {I L M : Ideal D} {p q : D} (hc : IsCoprime p q)
    (hp : p ∈ L) (hq : q ∈ M) (hpq : p * q ∈ I)
    (F : Ideal (A ⊗[K] B)) (s : A ⊗[K] B) [IsLocalization.Away s T]
    (hL : leftFibre L ≠ ⊤) (hM : rightFibre M ≠ ⊤)
    [FiniteDimensional K (A ⧸ leftFibre (addEquation I p))]
    [FiniteDimensional K (B ⧸ rightFibre (addEquation I q))]
    (hrL : Module.finrank K (A ⧸ leftFibre (addEquation I p)) =
      Module.finrank K (A ⧸ leftFibre L))
    (hrM : Module.finrank K (B ⧸ rightFibre (addEquation I q)) =
      Module.finrank K (B ⧸ rightFibre M))
    (hs : IsUnit (Ideal.Quotient.mk (productIdeal (K := K) (leftFibre L) (rightFibre M)) s))
    (hlocal : F.map (algebraMap (A ⊗[K] B) T) =
      (productIdeal (K := K) (leftFibre (addEquation I p)) (rightFibre (addEquation I q))).map
        (algebraMap (A ⊗[K] B) T)) :
    F ≤ productIdeal (K := K) (leftFibre L) (rightFibre M) ↔ I = L ⊓ M := by
  have htest : F ≤ productIdeal (K := K) (leftFibre L) (rightFibre M) ↔
      productIdeal (K := K) (leftFibre (addEquation I p)) (rightFibre (addEquation I q)) ≤
        productIdeal (K := K) (leftFibre L) (rightFibre M) := by
    rw [ideal_le_iff_map_away_of_isUnit (T := T) F _ hs, hlocal,
      ← ideal_le_iff_map_away_of_isUnit (T := T) _ _ hs]
  rw [htest]
  constructor
  · intro h
    obtain ⟨hl, hm⟩ := factors_eq_of_productIdeal_le_of_finrank_eq hL hM h
      (congrArg₂ (· * ·) hrL hrM)
    rw [← hinjL hl, ← hinjM hm, addEquation_inf_addEquation hc hpq]
  · intro h
    have hl : addEquation I p = L := h.symm ▸ addEquation_inf_eq_left hc hp hq
    have hm : addEquation I q = M := by
      rw [h, inf_comm]
      exact addEquation_inf_eq_left hc.symm hq hp
    rw [hl, hm]

end DisjointSupport

end UnionCorr
