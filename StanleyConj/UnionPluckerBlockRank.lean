import StanleyConj.UnionPluckerBlock
import StanleyConj.UnionPluckerRegular

/-!
# The rank of the span B

This is the fifth part of step 4 of the proof in `notes/grojnowski_union/grassmannian_section.md`.
Let `E` be the sum of the permutations of the labels within the two blocks, as an endomorphism of
the ordered output. Only the identity contributes to its trace, which is therefore `(a + b)!`. The
image of `E` lies in `firstBlockSpan`, and `E` acts there as multiplication by `a! b!`. So `a! b!`
times the rank of `firstBlockSpan` is `(a + b)!`, and the rank is `(a + b).choose a`
(`firstBlockSpan_basis`). Of the two admitted results of Haiman, this uses only the flatness
theorem.
-/

open MvPolynomial
namespace UnionCorr.Plucker
open Isospectral
noncomputable section

set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 6
set_option backward.isDefEq.respectTransparency false

variable {S ι κ : Type} [CommRing S] [Algebra ℂ S] [IsLocalRing S]
  [Fintype ι] [Fintype κ] [Nonempty (ι ⊕ κ)]
  {lam : YoungDiagram} (p : ChartRing lam →ₐ[ℂ] S)

local notation "A" => (MvPolynomial ((ι ⊕ κ) × Fin 2) S ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)
local notation "B" => Subalgebra.toSubmodule (firstBlockSpan ι κ p)

/-- The sum of the permutations of the labels within the two blocks has trace `N!` on the ordered
output, where `N` is the total number of labels. -/
theorem trace_blockTrace [DecidableEq ι] [DecidableEq κ]
    (hc : Fintype.card (ι ⊕ κ) = Fintype.card (Cell lam)) :
    LinearMap.trace S A ((B).subtype.comp (blockTrace ι κ p)) =
      ((Fintype.card (ι ⊕ κ)).factorial : S) := by
  have he : (B).subtype.comp (blockTrace ι κ p) =
      ∑ g : Equiv.Perm ι, ∑ h : Equiv.Perm κ,
        (orderedSpectrumFibreRelabel (g.sumCongr h) p).toLinearMap := rfl
  rw [he, map_sum, Finset.sum_eq_single 1]
  · rw [map_sum, Finset.sum_eq_single 1]
    · have h : (1 : Equiv.Perm ι).sumCongr (1 : Equiv.Perm κ) = (1 : Equiv.Perm (ι ⊕ κ)) := by
        ext x
        cases x <;> rfl
      rw [h]
      exact trace_relabel_one hc p
    · intro h _ hh
      apply trace_relabel_zero hc _ _ p
      intro e
      apply hh
      ext j
      exact Sum.inr.inj (DFunLike.congr_fun e (Sum.inr j))
    · simp
  · intro g _ hg
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro h _
    apply trace_relabel_zero hc _ _ p
    intro e
    apply hg
    ext i
    exact Sum.inl.inj (DFunLike.congr_fun e (Sum.inl i))
  · simp

/-- Over a local complex algebra, `firstBlockSpan` has a basis whose size is the binomial
coefficient of the total number of labels and the number of labels in the first block. -/
theorem firstBlockSpan_basis (hc : Fintype.card (ι ⊕ κ) = Fintype.card (Cell lam)) :
    Nonempty (Module.Basis (Fin ((Fintype.card ι + Fintype.card κ).choose (Fintype.card ι))) S B) := by
  classical
  have hc' : Fintype.card (ι ⊕ κ) = lam.size := hc.trans (by simp [Cell, YoungDiagram.size])
  let : Module.Finite S A := orderedSpectrumFibre_finite (ι := ι ⊕ κ) p
  let : Module.Flat S A := orderedSpectrumFibre_flat p hc'
  let : Module.Free S A := Module.free_of_flat_of_isLocalRing
  obtain ⟨r, hr⟩ := firstBlockSpan_split (ι := ι) (κ := κ) p
  let : Module.Projective S B := Module.Projective.of_split (B).subtype r hr
  let : Module.Finite S B := Module.Finite.of_surjective r (fun x =>
    ⟨(B).subtype x, DFunLike.congr_fun hr x⟩)
  let : Module.Free S B := Module.free_of_flat_of_isLocalRing
  have ht := trace_blockTrace p hc
  rw [LinearMap.trace_comp_comm', blockTrace_comp_subtype, map_smul, smul_eq_mul,
    LinearMap.trace_id, Fintype.card_perm, Fintype.card_perm, Fintype.card_sum,
    ← Nat.cast_mul, ← Nat.cast_mul] at ht
  let : CharZero S := charZero_of_injective_algebraMap (algebraMap ℂ S).injective
  have hn := Nat.cast_injective (R := S) ht
  refine ⟨Module.finBasisOfFinrankEq S _ ?_⟩
  apply Nat.mul_left_cancel (Nat.mul_pos (Nat.factorial_pos (Fintype.card ι))
    (Nat.factorial_pos (Fintype.card κ)))
  rw [hn, mul_comm _ (Nat.choose _ _), ← mul_assoc]
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (Fintype.card ι) (Fintype.card κ))
  rw [Nat.add_sub_cancel_left] at h
  exact h.symm

end
end UnionCorr.Plucker
