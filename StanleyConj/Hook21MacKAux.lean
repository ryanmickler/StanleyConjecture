import StanleyConj.ZetaTarget
import StanleyConj.UnionFKTheorem

/-!
# The `K`-polynomial of `TC_0 Y_n` at any characters

Lemmas for the `K`-theoretic chain for the L-shaped triples (`Hook21MacKChain.lean`).

* `kEval_TCY_at`: the `K`-polynomial form of `tcYClass` (`ZetaTCYClass.lean`): at any characters
  `φ` with no total-degree part, `𝒦(TC_0 Y_n)` evaluated at `e^{ε₁} = u`, `e^{ε₂} = v` is `𝒦(𝒫)`
  evaluated through `φ`. It generalizes `StairTC.kEval_TCY` (`UnionStaircaseTC.lean`), the case
  `φ = stairHom n`, with the same proof.
* `eq_top_of_algEquiv`, `eq_top_of_map_rename_inl`: the unit ideal is preserved by isomorphisms of
  quotient rings and detected after adding variables.

These lemmas hold for every triple.

**Sources.** `union_correspondence_note.tex` (version of 7 December 2026), proof of Corollary 6.3
(iii), for `kEval_TCY_at`. The note is ours and unpublished. The other lemmas are proved here from
the definitions.
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

namespace Zeta

namespace MacK

open Classical StairTC

noncomputable section

set_option linter.unusedSectionVars false

variable {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-! ## `𝒦(TC_0 Y_n)` at any characters -/

theorem rhoPhi_eq {n : ℕ} (φ : Wt n →+ (TBasis →₀ ℤ)) (x : Option (GBasis n) →₀ ℤ) :
    rhoPhi φ x = φ (forgetHom n x) + x none • Finsupp.single TBasis.deg 1 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, Finsupp.add_apply, add_smul]; abel1
  | single o k =>
    rcases o with _ | b
    · simp [rhoPhi_single_none, forgetHom_single_none]
    · simp [rhoPhi_single_some, forgetHom_single_some]

/-- **The `K`-polynomial of `TC_0 Y_n` at any characters**, the `K`-polynomial form of `tcYClass`
(`union_correspondence_note.tex`, proof of Cor. 6.3 (iii)). For `n ≥ 3`, with `YnClassEq n`
(`𝒦(Y_n) = 𝒦(𝒫)`), and any additive `φ` from the weights of the torus of rank `2n` to those of
`𝕋` with no total-degree part: the `K`-polynomial of the tangent cone of `Y_n` at `0`, in the
grading by `𝕋` through `φ` and the total degree, evaluated at `e^{ε₁} = u`, `e^{ε₂} = v`, is
`Σ_γ 𝒦(𝒫)_γ u^{φ(γ)₁} v^{φ(γ)₂}`. -/
theorem kEval_TCY_at (n : ℕ) (hn : 3 ≤ n) (hY : YnClassEq n) (φ : Wt n →+ (TBasis →₀ ℤ))
    (hφ : ∀ γ, φ γ TBasis.deg = 0) {F : Type*} [Field F] (u v : F) :
    kEval u v (kPoly (refineW TBasis.deg (fun m => φ (wY m))) (tangentConeIdeal (Yideal n))) =
      ∑ᶠ γ : Wt n, (kPoly wP (Pideal n) γ : F) * u ^ (φ γ TBasis.e1) * v ^ (φ γ TBasis.e2) := by
  have hpos : IsPositiveGrading (refineW TBasis.deg (fun m => φ (wY m))) :=
    isPositive_of_deg _ (refineW_deg _ (fun m => hφ _))
  have hk : kPoly (refineW TBasis.deg (fun m => φ (wY m))) (tangentConeIdeal (Yideal n)) =
      kPush (rhoPhi φ) (wYR n) (tangentConeIdeal (Yideal n)) := by
    rw [← kPoly_comp (wYR n) (rhoPhi φ) (wYR_positive n hn) (by rw [rhoPhi_wYR]; exact hpos)
      _ (TCY_homogeneous_wYR n), rhoPhi_wYR]
  have hfin := kPoly_support_finite (wYR n) (wYR_positive n hn) _ (TCY_homogeneous_wYR n)
  rw [hk, ← kPoly_TCY n hn hY, kPoly_wY_push n hn]
  unfold kEval kPush
  simp_rw [mul_assoc]
  rw [finsum_push (rhoPhi φ) _ hfin (fun δ => u ^ δ TBasis.e1 * v ^ δ TBasis.e2),
    finsum_push (forgetHom n) _ hfin
      (fun ζ => u ^ (φ ζ TBasis.e1) * v ^ (φ ζ TBasis.e2))]
  refine finsum_congr fun x => ?_
  rw [rhoPhi_eq]
  simp

/-! ## The unit ideal under isomorphisms -/

/-- An isomorphism of quotient rings sends the unit ideal to the unit ideal. -/
theorem eq_top_of_algEquiv {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)}
    (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)) (h : I = ⊤) : J = ⊤ := by
  rw [← Ideal.Quotient.subsingleton_iff] at h ⊢
  exact e.symm.toEquiv.subsingleton

/-- An ideal whose extension to more variables is the unit ideal is the unit ideal. -/
theorem eq_top_of_map_rename_inl {α β : Type*} (J : Ideal (MvPolynomial α ℂ))
    (h : J.map (rename (Sum.inl : α → α ⊕ β)) = ⊤) : J = ⊤ := by
  rw [← Window.comap_map_rename_inl (β := β) J, h, Ideal.comap_top]

end

end MacK

end Zeta

end UnionCorr
