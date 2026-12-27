import StanleyConj.HookRibbonOffBlockResidue
import Mathlib.RingTheory.Nakayama

/-!
# Choosing off-block generators by tangent separation

In *Exact prefix and circular counts*, `prefix_count.md` §5 at `6ea539c`, one needs
generators lifting a basis of the off-block ideal modulo its product with the maximal
ideal. We choose independent columns among the derivative vectors of elements of the
ideal. If these derivatives detect every nonzero class, Nakayama's lemma proves that the
chosen elements generate the entire ideal.
-/

noncomputable section

namespace SymFun.HookRibbon.OffBlock

open IsLocalRing

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A] {K : Type*} [Field K]
  [Algebra K A] {κ : Type*} {L : Ideal A} {t : A}

/-- The residue derivatives separate classes in `L / (𝔪 L)` if their
simultaneous vanishing on an element of `L` puts it in `𝔪 L`. -/
def Separates (L : Ideal A) (D : κ → Derivation K A A) : Prop :=
  ∀ z ∈ L, (∀ i, residue A (D i z) = 0) → z ∈ maximalIdeal A * L

/-- At the closed point the derivative of a linear combination of elements
of the maximal ideal uses just the residues of the coefficients. -/
theorem residue_derivation_sum {ι : Type*} [Fintype ι] (D : Derivation K A A)
    (c y : ι → A) (hy : ∀ i, y i ∈ maximalIdeal A) :
    residue A (D (∑ i, c i * y i)) = ∑ i, residue A (c i) * residue A (D (y i)) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Derivation.leibniz, (residue_eq_zero_iff _).mpr (hy i)]

variable [IsNoetherianRing A] [Fintype κ]

/-- If the residue derivatives separate the off-block classes, there is a
finite generating family with a full-column-rank residue derivative matrix.
The original off-block entries may be redundant. -/
theorem exists_generators_of_separates (hL : L ≤ maximalIdeal A)
    (D : κ → Derivation K A A) (hsep : Separates L D) :
    ∃ (ι : Type u) (_ : Fintype ι) (y : ι → A),
      Ideal.span (Set.range y) = L ∧ (residueMatrix y D).rank = Fintype.card ι := by
  classical
  let v : L → κ → ResidueField A := fun z i => residue A (D i z)
  obtain ⟨ι, a, _, hspan, hli⟩ := exists_linearIndependent' (ResidueField A) v
  let _ : Finite ι := hli.finite
  let _ := Fintype.ofFinite ι
  let y : ι → A := fun i => a i
  have hy (i : ι) : y i ∈ L := (a i).property
  refine ⟨ι, inferInstance, y, ?_, ?_⟩
  · have hsub : Ideal.span (Set.range y) ≤ L := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hy i
    refine le_antisymm hsub (Submodule.le_of_le_smul_of_le_jacobson_bot
      L.fg_of_isNoetherianRing (maximalIdeal_le_jacobson ⊥) ?_)
    intro z hz
    have hv : v ⟨z, hz⟩ ∈ Submodule.span (ResidueField A) (Set.range (v ∘ a)) := by
      rw [hspan]
      exact Submodule.subset_span (Set.mem_range_self _)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hv
    choose b hb using fun i => residue_surjective (R := A) (c i)
    let w := ∑ i, b i * y i
    have hw : w ∈ Ideal.span (Set.range y) :=
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
    refine Submodule.mem_sup.mpr ⟨w, hw, z - w, hsep _ (L.sub_mem hz (hsub hw)) ?_,
      add_sub_cancel _ _⟩
    intro j
    rw [map_sub, map_sub, sub_eq_zero,
      residue_derivation_sum (D j) b y (fun i => hL (hy i))]
    have hvj := congrFun hc j
    rw [Finset.sum_apply] at hvj
    simp only [hb]
    exact hvj.symm
  · rw [Matrix.rank_eq_finrank_span_cols]
    exact (linearIndependent_iff_card_eq_finrank_span.mp hli).symm

variable [CharZero K]

/-- Separation of the residue classes by derivations annihilating the
parameter excludes all its powers from the off-block ideal. -/
theorem pow_notMem_of_separates (hL : L ≤ maximalIdeal A) (D : κ → Derivation K A A)
    (hsep : Separates L D) (ht : ∀ i, D i t = 0) (hne : ∀ n : ℕ, t ^ n ≠ 0)
    (n : ℕ) : t ^ n ∉ L := by
  obtain ⟨_, _, _, hgen, hrank⟩ := exists_generators_of_separates hL D hsep
  exact pow_notMem_of_residue_rank hgen hL D hrank ht hne n

/-- Under separation, the specialization kills the entire off-block ideal,
keeps the parameter nonzero and preserves every unit. No choice of generating
family is needed as input. -/
theorem exists_field_of_separates (hL : L ≤ maximalIdeal A) (D : κ → Derivation K A A)
    (hsep : Separates L D) (ht : ∀ i, D i t = 0) (hne : ∀ n : ℕ, t ^ n ≠ 0) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F) (φ : A →ₐ[K] F),
      (∀ z ∈ L, φ z = 0) ∧ φ t ≠ 0 ∧ ∀ z : A, IsUnit z → φ z ≠ 0 :=
  exists_field_of_pow_notMem (pow_notMem_of_separates hL D hsep ht hne)

end SymFun.HookRibbon.OffBlock
