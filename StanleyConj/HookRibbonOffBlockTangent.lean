import StanleyConj.HookRibbonOffBlockGenerators
import StanleyConj.HookRibbonOffBlockSign
import Mathlib.RingTheory.Ideal.Cotangent

/-!
# Elimination from vertical tangent directions

The geometric input to the local argument of *Exact prefix and circular counts*,
`prefix_count.md` §5 at `6ea539c`, is that the lifted directions span the
tangent space of the special fibre. We use the dual of the local cotangent space
over the residue field. Together with the component sign this gives elimination
without a rank condition on the original list of off-block entries.
-/

namespace SymFun.HookRibbon.OffBlock

open IsLocalRing

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A]

/-- If every tangent functional vanishing on the parameter also vanishes
on `z`, then `z` vanishes to second order on the special fibre. -/
theorem mem_special_of_forall_vertical (t z : maximalIdeal A)
    (h : ∀ ℓ : CotangentSpace A →ₗ[ResidueField A] ResidueField A,
      ℓ ((maximalIdeal A).toCotangent t) = 0 → ℓ ((maximalIdeal A).toCotangent z) = 0) :
    (z : A) ∈ maximalIdeal A ^ 2 ⊔ Ideal.span {(t : A)} := by
  let q := (maximalIdeal A).toCotangent
  have hmem : q z ∈ Submodule.span (ResidueField A) {q t} := by
    by_contra hn
    obtain ⟨ℓ, hne, hker⟩ := Submodule.exists_le_ker_of_notMem hn
    exact hne (h ℓ (hker (Submodule.subset_span (Set.mem_singleton _))))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  obtain ⟨a, rfl⟩ := residue_surjective c
  rw [← ResidueField.algebraMap_eq, IsScalarTower.algebraMap_smul, ← map_smul] at hc
  have hz := (maximalIdeal A).toCotangent_eq.mp hc.symm
  refine Submodule.mem_sup.mpr ⟨_, hz, (a • t : maximalIdeal A).val, ?_, sub_add_cancel _ _⟩
  exact Ideal.mul_mem_left _ a (Ideal.subset_span (Set.mem_singleton _))

variable {K : Type*} [Field K] [Algebra K A] {κ : Type*} [Fintype κ]
  {ι : Type*} {y : ι → A} {L : Ideal A} {t : A}

/-- Every functional on the cotangent space killing the class of `t`
is a residue-field linear combination of the given directions. The
derivations are required separately to annihilate `t` in the local ring. -/
def VerticalSpan (t : maximalIdeal A) (D : κ → Derivation K A A) : Prop :=
  ∀ ℓ : CotangentSpace A →ₗ[ResidueField A] ResidueField A,
    ℓ ((maximalIdeal A).toCotangent t) = 0 →
      ∃ c : κ → ResidueField A, ∀ z : maximalIdeal A,
        ℓ ((maximalIdeal A).toCotangent z) = ∑ i, c i * residue A (D i z)

/-- Under the sign hypotheses, spanning the vertical tangent space
implies separation of the off-block classes, even for redundant generators. -/
theorem separates_of_verticalSpan [CharZero K]
    (hgen : Ideal.span (Set.range y) = L) (hL : L ≤ maximalIdeal A)
    (htm : t ∈ maximalIdeal A) (σ : A →+* A)
    (hmod : ∀ x, x - σ x ∈ L) (hy : ∀ i, σ (y i) = -y i) (hfix : σ t = t)
    (D : κ → Derivation K A A) (hspan : VerticalSpan ⟨t, htm⟩ D) :
    Separates L D := by
  have h2 : IsUnit (2 : A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero (α := K))).map (algebraMap K A)
  intro z hz hDz
  rw [← inf_special_eq_mul hgen hL htm h2 σ hmod hy hfix]
  refine ⟨hz, mem_special_of_forall_vertical ⟨t, htm⟩ ⟨z, hL hz⟩ ?_⟩
  intro ℓ hℓ
  obtain ⟨c, hc⟩ := hspan ℓ hℓ
  rw [hc]
  simp [hDz]

variable [CharZero K] [IsNoetherianRing A]

/-- The local elimination step of §5, assuming the component sign and
lifts spanning the vertical tangent space. The ideal of all off-block
entries contains no power of the parameter. -/
theorem pow_notMem_of_verticalSpan
    (hgen : Ideal.span (Set.range y) = L) (hL : L ≤ maximalIdeal A)
    (htm : t ∈ maximalIdeal A) (σ : A →+* A)
    (hmod : ∀ x, x - σ x ∈ L) (hy : ∀ i, σ (y i) = -y i) (hfix : σ t = t)
    (D : κ → Derivation K A A) (hspan : VerticalSpan ⟨t, htm⟩ D)
    (ht : ∀ i, D i t = 0) (hne : ∀ n : ℕ, t ^ n ≠ 0) (n : ℕ) : t ^ n ∉ L :=
  pow_notMem_of_separates hL D
    (separates_of_verticalSpan hgen hL htm σ hmod hy hfix D hspan) ht hne n

/-- The simultaneous field specialization of §5. All off-block entries
vanish, the parameter becomes nonzero and every element nonzero at the
closed point remains nonzero. -/
theorem exists_field_of_verticalSpan
    (hgen : Ideal.span (Set.range y) = L) (hL : L ≤ maximalIdeal A)
    (htm : t ∈ maximalIdeal A) (σ : A →+* A)
    (hmod : ∀ x, x - σ x ∈ L) (hy : ∀ i, σ (y i) = -y i) (hfix : σ t = t)
    (D : κ → Derivation K A A) (hspan : VerticalSpan ⟨t, htm⟩ D)
    (ht : ∀ i, D i t = 0) (hne : ∀ n : ℕ, t ^ n ≠ 0) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F) (φ : A →ₐ[K] F),
      (∀ z ∈ L, φ z = 0) ∧ φ t ≠ 0 ∧ ∀ z : A, residue A z ≠ 0 → φ z ≠ 0 := by
  obtain ⟨F, _, _, φ, hφ, hφt, hu⟩ := exists_field_of_pow_notMem (K := K)
    (pow_notMem_of_verticalSpan hgen hL htm σ hmod hy hfix D hspan ht hne)
  exact ⟨F, inferInstance, inferInstance, φ, hφ, hφt,
    fun z hz => hu z ((residue_ne_zero_iff_isUnit z).mp hz)⟩

end SymFun.HookRibbon.OffBlock
