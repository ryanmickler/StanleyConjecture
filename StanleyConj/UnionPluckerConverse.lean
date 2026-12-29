import StanleyConj.UnionPluckerInclusion
import StanleyConj.UnionPluckerOrbit
import StanleyConj.UnionPluckerPower
import StanleyConj.UnionPluckerSigns

/-!
# From the union correspondence to the span Γ

This completes step 3 of the proof in `notes/grojnowski_union/grassmannian_section.md`. Suppose that
the pair `(P, Q)` comes from the union correspondence. By step 1 the functional `inputAlternant` is
defined on the ordered output, so it is multiplication by an element `z` followed by the
alternation. Both functionals change by the same sign under the permutations within the two blocks,
so `z` can be replaced by its average over them. The average lies in `firstBlockSpan`
(`exists_firstBlock_multiplier`), and elements of `firstBlockSpan` give functions in `Γ`
(`firstBlock_multiplier_mem_gammaSpan`).

Together with `UnionPluckerInclusion` this proves part 2 of the theorem,
`hasUnionInputs_iff_mem_gammaSpan`. The rank of `Γ` is not used.
-/

open MvPolynomial
namespace UnionCorr.Plucker
open Isospectral
noncomputable section
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 6

variable {S : Type} [CommRing S] [Algebra ℂ S] {lam μ ν : YoungDiagram} {a b : ℕ}
  (p : ChartRing lam →ₐ[ℂ] S) (u : ChartRing μ →ₐ[ℂ] S) (v : ChartRing ν →ₐ[ℂ] S)
  (h0 : (0, 0) ∈ lam.cells) (hμ : (0, 0) ∈ μ.cells) (hν : (0, 0) ∈ ν.cells)

local notation "Y" => Cell μ ⊕ Cell ν
local notation "I" => orderedSpectrumFibreIdeal lam (Y) p
local notation "J" => orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) u v
local notation "D" => MvPolynomial ((Y) × Fin 2) S
local notation "A" => (D ⧸ I)
local notation "B" => firstBlockSpan (Cell μ) (Cell ν) p
local notation "Plane" => MvPolynomial (Fin 2) S

/-- Let `l` be a linear functional on the ordered output that changes by the sign under the
permutations within the two blocks. Then `l` is multiplication by an element of `firstBlockSpan`
followed by the alternation. The proof averages a representing element over these permutations,
whose number is invertible in a complex algebra. -/
theorem exists_firstBlock_multiplier (d : Cell lam ≃ Cell μ ⊕ Cell ν)
    (l : Module.Dual S A)
    (hl : ∀ (g : Equiv.Perm (Cell μ)) (h : Equiv.Perm (Cell ν)) (y : A),
      l (orderedSpectrumFibreRelabel (g.sumCongr h) p y) = (orderedSign S (g.sumCongr h) : S) * l y) :
    ∃ x ∈ B, ∀ y, outputAlternant p h0 d (x * y) = l y := by
  obtain ⟨x, hx⟩ := outputAlternant_surjective p h0 d l
  have he (g : Equiv.Perm (Cell μ)) (h : Equiv.Perm (Cell ν)) (y : A) :
      outputAlternant p h0 d (orderedSpectrumFibreRelabel (g.sumCongr h) p x * y) = l y := by
    obtain ⟨z, rfl⟩ := (orderedSpectrumFibreRelabel (g.sumCongr h) p).surjective y
    rw [← map_mul, outputAlternant_relabel, hx, hl]
  let m := Fintype.card (Equiv.Perm (Cell μ))
  let n := Fintype.card (Equiv.Perm (Cell ν))
  let c := algebraMap ℂ S ((m : ℂ) * (n : ℂ))⁻¹
  have hc : c * ((m : S) * (n : S)) = 1 := by
    have hn : (m : ℂ) * (n : ℂ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    simpa only [map_mul, map_natCast, map_one, c] using congrArg (algebraMap ℂ S) (inv_mul_cancel₀ hn)
  have hm := blockOrbitSum_mem p (B) (firstBlockSpan_powerSum p (Cell μ) (Cell ν)) x
  refine ⟨_, (B).smul_mem hm c, fun y => ?_⟩
  simp only [smul_mul_assoc, Finset.sum_mul, map_smul, map_sum, he, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul S, smul_smul]
  change (c * ((m : S) * (n : S))) • l y = l y
  rw [hc, one_smul]

/-- If `inputAlternant` is defined on the ordered output, it is multiplication by an element of
`firstBlockSpan` followed by the alternation. -/
theorem FactorsThroughOutput.exists_multiplier (d : Cell lam ≃ Cell μ ⊕ Cell ν)
    (ht : FactorsThroughOutput p u v hμ hν) :
    ∃ x ∈ B, ∀ f : D, outputAlternant p h0 d (x * Ideal.Quotient.mk (I) f) =
      inputAlternant u v hμ hν (Ideal.Quotient.mk (J) f) := by
  obtain ⟨l, hl⟩ := ht
  have hsign (g : Equiv.Perm (Cell μ)) (h : Equiv.Perm (Cell ν)) (y : A) :
      l (orderedSpectrumFibreRelabel (g.sumCongr h) p y) =
        (orderedSign S (g.sumCongr h) : S) * l y := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [orderedSpectrumFibreRelabel_mk, hl, hl, inputAlternant_rename]
  obtain ⟨x, hx, he⟩ := exists_firstBlock_multiplier p h0 d l hsign
  exact ⟨x, hx, fun f => (he _).trans (hl f)⟩

variable (s : Fin a ≃ Cell μ) (t : Fin b ≃ Cell ν) (e : Cell lam ≃ Fin a ⊕ Fin b)

/-- Every pair `(U, W)` of blocks of columns consists of the coordinates of some list of
polynomials. -/
theorem labelledBlocks_surjective : Function.Surjective (labelledBlocks p s t) := by
  rintro ⟨U, W⟩
  choose f hf using fun i => planeColumn_surjective p (fun j => U j i)
  choose g hg using fun i => planeColumn_surjective p (fun j => W j i)
  refine ⟨Sum.elim (f ∘ s.symm) (g ∘ t.symm), ?_⟩
  apply Prod.ext
  · ext i j
    simp [labelledBlocks, planeColumns, hf]
  · ext i j
    simp [labelledBlocks, planeColumns, hg]

/-- For every element `x` of `firstBlockSpan`, multiplication by `x` followed by the alternation is
given on labelled products by a function in `Γ`. -/
theorem firstBlock_multiplier_mem_gammaSpan (x : A) (hx : x ∈ B) :
    ∃ F ∈ gammaSpan p e, ∀ w : (Y) → Plane,
      outputAlternant p h0 (e.trans (s.sumCongr t)) (x * Ideal.Quotient.mk (I) (labelledProduct w)) =
        F (labelledBlocks p s t w) := by
  change x ∈ Submodule.span S (Set.range (firstBlockProduct (Cell μ) (Cell ν) p)) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    refine ⟨_, Submodule.subset_span ⟨Ideal.Quotient.mk (chartFamilyEquiv lam p).1 f, rfl⟩,
      fun w => ?_⟩
    rw [firstBlockProduct_eq_labelledProduct]
    exact generatorFunctional_apply p s t e h0 f w
  | zero => exact ⟨0, Submodule.zero_mem _, fun _ => by rw [zero_mul, map_zero]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨F, hF, hf⟩ := hx
    obtain ⟨G, hG, hg⟩ := hy
    exact ⟨F + G, Submodule.add_mem _ hF hG, fun w => by
      rw [add_mul, map_add, hf, hg, Pi.add_apply]⟩
  | smul c x _ hx =>
    obtain ⟨F, hF, hf⟩ := hx
    exact ⟨c • F, Submodule.smul_mem _ c hF, fun w => by
      rw [smul_mul_assoc, map_smul, hf, Pi.smul_apply]⟩

/-- Let `a` and `b` be positive, and let `P` and `Q` have right inverses. If the pair `(P, Q)` comes
from the union correspondence, then `segrePlucker P Q` lies in `Γ`. -/
theorem mem_gammaSpan_of_hasUnionInputs [IsLocalRing S] (ha : 0 < a) (hb : 0 < b)
    {P : Matrix (Fin a) (Cell lam) S} {Q : Matrix (Fin b) (Cell lam) S}
    (hP : IsSplitQuotient P) (hQ : IsSplitQuotient Q)
    (h : HasUnionInputs p P Q) : segrePlucker P Q ∈ gammaSpan p e := by
  obtain ⟨α, β, p₁, p₂, hα, hβ, h₁, h₂, hm, hn, ht⟩ := (hasUnionInputs_iff p ha hb e P Q).mp h
  let i : Fin a ≃ Cell α := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe]; exact h₁.symm)
  let j : Fin b ≃ Cell β := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe]; exact h₂.symm)
  have hl := lam.up_left_mem (Nat.zero_le _) (Nat.zero_le _) (e.symm (.inl ⟨0, ha⟩)).2
  obtain ⟨x, hx, he⟩ := FactorsThroughOutput.exists_multiplier p p₁ p₂ hl hα hβ
    (e.trans (i.sumCongr j)) ht
  obtain ⟨F, hF, hf⟩ := firstBlock_multiplier_mem_gammaSpan p hl i j e x hx
  obtain ⟨c, hc, hd⟩ := inputAlternant_eq_unit_mul_segrePlucker p p₁ p₂ i j hα hβ hP hQ hm hn
  have eq : c • segrePlucker P Q = F := by
    funext uv
    obtain ⟨w, rfl⟩ := labelledBlocks_surjective p i j uv
    rw [Pi.smul_apply, smul_eq_mul, ← hd, ← he, hf]
  exact ((gammaSpan p e).smul_mem_iff_of_isUnit hc).mp (eq.symm ▸ hF)

/-- Part 2 of the theorem. Let `a` and `b` be positive with `a + b = |λ|`, and let `P` and `Q` have
right inverses. The pair `(P, Q)` comes from the union correspondence if and only if
`segrePlucker P Q` lies in `Γ`. This holds over every local complex algebra in `Type`. -/
theorem hasUnionInputs_iff_mem_gammaSpan [IsLocalRing S] (ha : 0 < a) (hb : 0 < b)
    {P : Matrix (Fin a) (Cell lam) S} {Q : Matrix (Fin b) (Cell lam) S}
    (hP : IsSplitQuotient P) (hQ : IsSplitQuotient Q) :
    HasUnionInputs p P Q ↔ segrePlucker P Q ∈ gammaSpan p e :=
  ⟨mem_gammaSpan_of_hasUnionInputs p e ha hb hP hQ,
    hasUnionInputs_of_mem_gammaSpan p e ha hb hP hQ⟩

end
end UnionCorr.Plucker
