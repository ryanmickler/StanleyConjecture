import StanleyConj.HookRibbonOffBlockTangent

/-!
# Checking the off-block argument on affine coordinates

For the localized family in *Exact prefix and circular counts*,
`prefix_count.md` §5 at `6ea539c`, the entries centred at the matching and
the parameter are coordinates before localization. We show that it suffices
to check the component sign modulo the off-block ideal and the vertical
tangent span on these coordinates.
-/

namespace SymFun.HookRibbon.OffBlock

open IsLocalRing

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A] {ι : Type*}

/-- Centred coordinates for a local algebra over `K`. Every element can
be expressed in them with a denominator invertible at the point. -/
def LocalCoordinates (K : Type*) [Field K] [Algebra K A] (x : ι → maximalIdeal A) : Prop :=
  ∀ z : A, ∃ u ∈ Algebra.adjoin K (Set.range fun i => (x i : A)),
    IsUnit u ∧ z * u ∈ Algebra.adjoin K (Set.range fun i => (x i : A))

variable {K : Type*} [Field K] [Algebra K A] {x : ι → maximalIdeal A}

/-- Algebra generators vanishing at the point give local coordinates
after any localization that makes the ring local at that point. -/
theorem localCoordinates_of_isLocalization {R : Type*} [CommRing R] [Algebra K R]
    [Algebra R A] [IsScalarTower K R A] (S : Submonoid R) [IsLocalization S A]
    (g : ι → R) (hgen : Algebra.adjoin K (Set.range g) = ⊤)
    (hx : ∀ i, algebraMap R A (g i) = (x i : A)) : LocalCoordinates K x := by
  let B := Algebra.adjoin K (Set.range fun i => (x i : A))
  have hle : Algebra.adjoin K (Set.range g) ≤ B.comap (IsScalarTower.toAlgHom K R A) := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    change algebraMap R A (g i) ∈ B
    rw [hx]
    exact Algebra.subset_adjoin (Set.mem_range_self i)
  rw [hgen] at hle
  have hB (r : R) : algebraMap R A r ∈ B := hle (show r ∈ (⊤ : Subalgebra K R) from trivial)
  intro z
  obtain ⟨⟨a, b⟩, heq⟩ := IsLocalization.surj S z
  exact ⟨_, hB b, IsLocalization.map_units A b, heq.symm ▸ hB a⟩

/-- To check that the sign is trivial modulo the off-block ideal it suffices
to check the centred coordinates. This also treats all unit denominators. -/
theorem sub_sign_mem_of_coordinates (hx : LocalCoordinates K x)
    (L : Ideal A) (σ : A →ₐ[K] A) (h : ∀ i, (x i : A) - σ (x i) ∈ L)
    (z : A) : z - σ z ∈ L := by
  let q := Ideal.Quotient.mkₐ K L
  have heq : Set.EqOn q (q.comp σ)
      (Algebra.adjoin K (Set.range fun i => (x i : A)) : Set A) := by
    apply AlgHom.eqOn_adjoin_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.Quotient.eq.mpr (h i)
  obtain ⟨u, hu, hunit, hzu⟩ := hx z
  apply Ideal.Quotient.eq.mp
  change q z = (q.comp σ) z
  apply (hunit.map q).mul_right_cancel
  have he := heq hzu
  rw [map_mul, map_mul, ← heq hu] at he
  exact he

/-- Centred affine coordinates generate the maximal ideal in the localization.
Modulo their ideal the numerator of any fraction is a scalar. If the fraction
vanishes at the point, that scalar must be zero. -/
theorem span_eq_maximalIdeal_of_coordinates (hx : LocalCoordinates K x) :
    Ideal.span (Set.range fun i => (x i : A)) = maximalIdeal A := by
  let I := Ideal.span (Set.range fun i => (x i : A))
  have hI : I ≤ maximalIdeal A := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (x i).property
  refine le_antisymm hI ?_
  intro z hz
  obtain ⟨u, _, hunit, hzu⟩ := hx z
  let q := Ideal.Quotient.mkₐ K I
  have hc : ∃ c : K, q (z * u) = q (algebraMap K A c) := by
    generalize z * u = w at hzu ⊢
    induction hzu using Algebra.adjoin_induction with
    | mem w hw =>
      refine ⟨0, ?_⟩
      rw [map_zero, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hw)
    | algebraMap c => exact ⟨c, rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨c + d, by rw [map_add, hc, hd, map_add, map_add]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨c * d, by rw [map_mul, hc, hd, map_mul, map_mul]⟩
  obtain ⟨c, hc⟩ := hc
  have hc0 : c = 0 := by
    by_contra hn
    have hm := hI (Ideal.Quotient.eq.mp hc)
    apply (notMem_maximalIdeal.mpr ((isUnit_iff_ne_zero.mpr hn).map (algebraMap K A)))
    simpa only [sub_sub_cancel] using
      (maximalIdeal A).sub_mem ((maximalIdeal A).mul_mem_right u hz) hm
  rw [hc0, map_zero, map_zero, map_mul] at hc
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    ((hunit.map q).mul_right_cancel (by rw [zero_mul]; exact hc))

variable {κ : Type*} [Fintype κ] [Fintype ι]

/-- A linear combination of residue derivatives representing a vertical
tangent functional on the centred coordinates represents it on the full
cotangent space. -/
theorem verticalSpan_of_coordinates (hx : LocalCoordinates K x)
    (t : maximalIdeal A) (D : κ → Derivation K A A)
    (h : ∀ ℓ : CotangentSpace A →ₗ[ResidueField A] ResidueField A,
      ℓ ((maximalIdeal A).toCotangent t) = 0 →
        ∃ c : κ → ResidueField A, ∀ j,
          ℓ ((maximalIdeal A).toCotangent (x j)) = ∑ i, c i * residue A (D i (x j))) :
    VerticalSpan t D := by
  intro ℓ hℓ
  obtain ⟨c, hc⟩ := h ℓ hℓ
  refine ⟨c, fun z => ?_⟩
  have hz : (z : A) ∈ Submodule.span A (Set.range fun i => (x i : A)) := by
    change (z : A) ∈ Ideal.span _
    rw [span_eq_maximalIdeal_of_coordinates hx]
    exact z.property
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hz
  have heq : z = ∑ j, b j • x j := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact hb.symm
  let q := (maximalIdeal A).toCotangent
  have hterm (j : ι) :
      ℓ (q (b j • x j)) = residue A (b j) * ∑ i, c i * residue A (D i (x j)) := by
    rw [map_smul, ← IsScalarTower.algebraMap_smul (ResidueField A), map_smul, smul_eq_mul,
      ResidueField.algebraMap_eq, ← hc]
  rw [heq, map_sum, map_sum, Submodule.coe_sum]
  change ∑ j, ℓ (q (b j • x j)) =
    ∑ i, c i * residue A (D i (∑ j, b j * (x j : A)))
  simp only [hterm, residue_derivation_sum _ _ _ (fun i => (x i).property), Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end SymFun.HookRibbon.OffBlock
