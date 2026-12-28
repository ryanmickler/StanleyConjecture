import StanleyConj.UnionPluckerConverse

/-!
# The span B is a direct summand of the ordered output

This is the first part of step 4 of the proof in `notes/grojnowski_union/grassmannian_section.md`.
The permutations of the labels within the two blocks fix every element of `firstBlockSpan`, which
the note calls `B`. The sum of the images of any element under these permutations lies in `B`. So
the average is a projection of the ordered output onto `B` (`firstBlockSpan_split`), over every
complex algebra.
-/

open MvPolynomial
namespace UnionCorr.Plucker
open Isospectral
noncomputable section
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 6

variable {S ι κ : Type} [CommRing S] [Algebra ℂ S] [Fintype ι] [Fintype κ]
  {lam : YoungDiagram} (p : ChartRing lam →ₐ[ℂ] S)

local notation "A" => (MvPolynomial ((ι ⊕ κ) × Fin 2) S ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)
local notation "B" => Subalgebra.toSubmodule (firstBlockSpan ι κ p)

/-- The permutations of the labels within the two blocks fix every element of `firstBlockSpan`. -/
theorem firstBlockSpan_fixed (g : Equiv.Perm ι) (h : Equiv.Perm κ) (x : A) (hx : x ∈ B) :
    orderedSpectrumFibreRelabel (g.sumCongr h) p x = x := by
  change x ∈ Submodule.span S (Set.range (firstBlockProduct ι κ p)) at hx
  induction hx using Submodule.span_induction with
  | zero => exact map_zero _
  | add _ _ _ _ hx hy => rw [map_add, hx, hy]
  | smul c _ _ hx => rw [map_smul, hx]
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    rw [firstBlockProduct_eq_labelledProduct, orderedSpectrumFibreRelabel_mk, labelledProduct_rename]
    congr 2
    funext j
    cases j <;> rfl

variable [DecidableEq ι] [DecidableEq κ]

/-- The linear map from the ordered output to `firstBlockSpan` that sends an element to the sum of
its images under the permutations of the labels within the two blocks. -/
def blockTrace (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (p : ChartRing lam →ₐ[ℂ] S) :
    (MvPolynomial ((ι ⊕ κ) × Fin 2) S ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p) →ₗ[S]
    (firstBlockSpan ι κ p).toSubmodule :=
  (∑ g : Equiv.Perm ι, ∑ h : Equiv.Perm κ,
    (orderedSpectrumFibreRelabel (g.sumCongr h) p).toLinearMap).codRestrict
      (firstBlockSpan ι κ p).toSubmodule fun x => by
        simp only [LinearMap.sum_apply, AlgEquiv.toLinearMap_apply]
        exact blockOrbitSum_mem p _ (firstBlockSpan_powerSum p ι κ) x

/-- On `firstBlockSpan` the map `blockTrace` is multiplication by the number of permutations within
the two blocks. -/
theorem blockTrace_comp_subtype :
    (blockTrace ι κ p).comp (B).subtype =
      ((Fintype.card (Equiv.Perm ι) : S) * (Fintype.card (Equiv.Perm κ) : S)) •
        (LinearMap.id : B →ₗ[S] B) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (∑ g : Equiv.Perm ι, ∑ h : Equiv.Perm κ,
    (orderedSpectrumFibreRelabel (g.sumCongr h) p).toLinearMap) (x : A) =
      ((Fintype.card (Equiv.Perm ι) : S) * (Fintype.card (Equiv.Perm κ) : S)) • (x : A)
  simp only [LinearMap.sum_apply, AlgEquiv.toLinearMap_apply,
    firstBlockSpan_fixed p _ _ _ x.property, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul S, smul_smul]

/-- The inclusion of `firstBlockSpan` into the ordered output has a left inverse, the average over
the permutations within the two blocks. -/
theorem firstBlockSpan_split :
    ∃ r : A →ₗ[S] B, r.comp (B).subtype = LinearMap.id := by
  let m := Fintype.card (Equiv.Perm ι)
  let n := Fintype.card (Equiv.Perm κ)
  let c := algebraMap ℂ S ((m : ℂ) * (n : ℂ))⁻¹
  have hc : c * ((m : S) * (n : S)) = 1 := by
    have hn : (m : ℂ) * (n : ℂ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    simpa only [map_mul, map_natCast, map_one, c] using congrArg (algebraMap ℂ S) (inv_mul_cancel₀ hn)
  refine ⟨c • blockTrace ι κ p, ?_⟩
  rw [LinearMap.smul_comp, blockTrace_comp_subtype, smul_smul, hc, one_smul]

end
end UnionCorr.Plucker
