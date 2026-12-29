import StanleyConj.UnionPluckerBlockRank
import StanleyConj.UnionPluckerSplitting

/-!
# The union correspondence is a linear section of a Grassmannian

This completes the proof in `notes/grojnowski_union/grassmannian_section.md` of the theorem stated
in `UnionPluckerSection`. An element of `firstBlockSpan` gives a function in `Γ`, and every function
in `Γ` arises in this way. By `split_of_evaluation` the span `Γ` is a direct summand of the module
of all functions, isomorphic to `firstBlockSpan`, whose rank is a binomial coefficient
(`gammaSpanRank_holds`). This is part 1 of the theorem. Part 2 is
`hasUnionInputs_iff_mem_gammaSpan`, and `GrassmannianLinearSection_holds` combines them.
-/

open MvPolynomial
namespace UnionCorr.Plucker
open Isospectral
noncomputable section

set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 6
set_option backward.isDefEq.respectTransparency false

variable {S : Type} [CommRing S] [Algebra ℂ S] {lam μ ν : YoungDiagram} {a b : ℕ}
  (p : ChartRing lam →ₐ[ℂ] S) (h0 : (0, 0) ∈ lam.cells)
  (s : Fin a ≃ Cell μ) (t : Fin b ≃ Cell ν) (e : Cell lam ≃ Fin a ⊕ Fin b)

local notation "Y" => Cell μ ⊕ Cell ν
local notation "I" => orderedSpectrumFibreIdeal lam (Y) p
local notation "A" => (MvPolynomial ((Y) × Fin 2) S ⧸ I)
local notation "B" => firstBlockSpan (Cell μ) (Cell ν) p
local notation "Plane" => MvPolynomial (Fin 2) S

omit [Algebra ℂ S] in
/-- The images of the labelled products span every quotient of the labelled polynomial ring. -/
theorem labelledProduct_span {ι : Type} [Fintype ι]
    (J : Ideal (MvPolynomial (ι × Fin 2) S)) :
    Submodule.span S (Set.range fun w : ι → Plane => Ideal.Quotient.mk J (labelledProduct w)) = ⊤ := by
  let W := Submodule.span S (Set.range fun w : ι → Plane => Ideal.Quotient.mk J (labelledProduct w))
  let π := Ideal.Quotient.mkₐ S J
  have he : W.mkQ.comp π.toLinearMap = 0 := by
    apply labelledProduct_ext
    intro w
    exact (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨w, rfl⟩)
  apply top_unique
  intro x _
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (Submodule.Quotient.mk_eq_zero W).mp (DFunLike.congr_fun he f)

/-- For every function `F` in `Γ` there is an element `x` of `firstBlockSpan` such that
multiplication by `x` followed by the alternation has the values of `F` on labelled products. -/
theorem exists_firstBlock_of_mem_gammaSpan (F : ColumnBlocks lam a b S → S)
    (hF : F ∈ gammaSpan p e) :
    ∃ x ∈ B, ∀ w : (Y) → Plane,
      outputAlternant p h0 (e.trans (s.sumCongr t)) (x * Ideal.Quotient.mk (I) (labelledProduct w)) =
        F (labelledBlocks p s t w) := by
  unfold gammaSpan at hF
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨f, rfl⟩ := hF
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective f
    refine ⟨firstBlockProduct (Cell μ) (Cell ν) p g, ?_, fun w => ?_⟩
    · change _ ∈ Submodule.span S (Set.range (firstBlockProduct (Cell μ) (Cell ν) p))
      exact Submodule.subset_span ⟨g, rfl⟩
    · rw [firstBlockProduct_eq_labelledProduct]
      exact generatorFunctional_apply p s t e h0 g w
  | zero => exact ⟨0, (B).zero_mem, fun _ => by rw [zero_mul, map_zero]; rfl⟩
  | add F G _ _ hF hG =>
    obtain ⟨x, hx, hf⟩ := hF
    obtain ⟨y, hy, hg⟩ := hG
    exact ⟨x + y, (B).add_mem hx hy, fun w => by rw [add_mul, map_add, hf, hg, Pi.add_apply]⟩
  | smul c F _ hF =>
    obtain ⟨x, hx, hf⟩ := hF
    exact ⟨c • x, (B).smul_mem hx c, fun w => by rw [smul_mul_assoc, map_smul, hf, Pi.smul_apply]⟩

/-- Over a local complex algebra, `Γ` is a direct summand of the module of all functions of
`(U, W)`, and it is isomorphic to `firstBlockSpan`. -/
theorem gammaSpan_split [IsLocalRing S] (s : Fin a ≃ Cell μ) (t : Fin b ≃ Cell ν)
    (e : Cell lam ≃ Fin a ⊕ Fin b) (h : (0, 0) ∈ lam.cells) :
    IsComplemented (gammaSpan p e) ∧ Nonempty ((B).toSubmodule ≃ₗ[S] gammaSpan p e) := by
  let d := e.trans (s.sumCongr t)
  have hc : Fintype.card (Y) = lam.size := (Fintype.card_congr d.symm).trans
    (by simp [Cell, YoungDiagram.size])
  let : Nonempty (Y) := ⟨d ⟨(0, 0), h⟩⟩
  let : Module.Finite S A := orderedSpectrumFibre_finite (ι := Y) p
  let : Module.Flat S A := orderedSpectrumFibre_flat p hc
  let : Module.Free S A := Module.free_of_flat_of_isLocalRing
  obtain ⟨r, hr⟩ := firstBlockSpan_split (ι := Cell μ) (κ := Cell ν) p
  exact split_of_evaluation (B).toSubmodule (gammaSpan p e)
    (fun w => Ideal.Quotient.mk (I) (labelledProduct w)) (labelledBlocks p s t)
    (outputAlternant p h d) (labelledBlocks_surjective p s t)
    (outputAlternant_surjective p h d) (labelledProduct_span (I))
    (firstBlock_multiplier_mem_gammaSpan p h s t e)
    (exists_firstBlock_of_mem_gammaSpan p h s t e) r hr

/-- For every `n` there is a diagram with `n` cells. Only the number of its cells is used, to label
a block. -/
private theorem exists_cell_labels (n : ℕ) : ∃ ρ : YoungDiagram, Nonempty (Fin n ≃ Cell ρ) := by
  let ρ : YoungDiagram :=
    { cells := Finset.range 1 ×ˢ Finset.range n
      isLowerSet := by
        intro x y h hy
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hy ⊢
        exact ⟨lt_of_le_of_lt h.1 hy.1, lt_of_le_of_lt h.2 hy.2⟩ }
  exact ⟨ρ, Fintype.card_eq.mp (by simp [Cell, ρ])⟩

/-- Part 1 of the theorem. Over a local complex algebra, for positive `a`, the span `Γ` is a direct
summand of the module of all functions of `(U, W)`, and it is free of rank `(a + b).choose a`. -/
theorem gammaSpanRank_holds [IsLocalRing S] (ha : 0 < a) : GammaSpanRank p e := by
  obtain ⟨μ, ⟨s⟩⟩ := exists_cell_labels a
  obtain ⟨ν, ⟨t⟩⟩ := exists_cell_labels b
  have hl := lam.up_left_mem (Nat.zero_le _) (Nat.zero_le _) (e.symm (.inl ⟨0, ha⟩)).2
  have hc := Fintype.card_congr (e.trans (s.sumCongr t)).symm
  let : Nonempty (Cell μ ⊕ Cell ν) := ⟨.inl (s ⟨0, ha⟩)⟩
  obtain ⟨hs, ⟨f⟩⟩ := gammaSpan_split p s t e hl
  have hb := firstBlockSpan_basis p hc
  rw [← Fintype.card_congr s, ← Fintype.card_congr t, Fintype.card_fin, Fintype.card_fin] at hb
  obtain ⟨basis⟩ := hb
  exact ⟨hs, ⟨basis.map f⟩⟩

/-- **The union correspondence is a linear section of a Grassmannian.** This proves
`GrassmannianLinearSection` for all local complex algebras in `Type`, including algebras with
nilpotent elements. For an output point of length `a + b`, with `a` and `b` positive, the span `Γ`
is a direct summand of the module of functions, free of rank `(a + b).choose a`. A pair of quotients
of ranks `a` and `b` comes from the union correspondence if and only if its function
`segrePlucker P Q` lies in `Γ`.

The proof depends on two published results of Haiman, admitted as
`Isospectral.haiman2001_theorem_1_orderedChart_flat` and
`Isospectral.haiman2001_prop_3_7_4_orderedChart_pairing`. An outline is in
`notes/grojnowski_union/grassmannian_section.md`. -/
theorem GrassmannianLinearSection_holds : GrassmannianLinearSection.{0} := by
  intro S _ _ _ lam p a b ha hb e
  exact ⟨gammaSpanRank_holds p e ha, fun _ _ hP hQ =>
    hasUnionInputs_iff_mem_gammaSpan p e ha hb hP hQ⟩

end
end UnionCorr.Plucker
