import StanleyConj.WindowDefs

/-!
# The surjectivity in the proof of Prop. 2.1.

This file proves `DerivativeOnto` (`WindowDefs.lean`), a statement of linear algebra over a
commutative ring: the Kodaira–Spencer step in the proof that nested pairs are smooth over
commuting matrices. The proof is elementary.

**Sources.** `stanley/hidden_structure_2/window_germ_note.tex` (ours, note of 8 December 2026),
proof of Prop. 2.1.
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

namespace Window

/-- The surjectivity in the proof of Prop. 2.1 of `window_germ_note.tex` (`DerivativeOnto`):
for a free `F₁`, `Φ₀ = q ∘ π₀` onto, and `S` such that every `A` has `π₀ ∘ (A - s) = h ∘ M₀` for
some `s ∈ S` and `h`, the map `(s, δ) ↦ Φ₀ ∘ s + δ ∘ M₀` sends `S × Hom(F₀, W)` onto
`Hom(F₁, W)`. -/
theorem derivativeOnto : DerivativeOnto := by
  intro R F₀ F₁ I W _ _ _ _ _ _ _ _ _ _ π₀ q M₀ S hΦ hS t
  obtain ⟨A, hA⟩ := Module.projective_lifting_property (q ∘ₗ π₀) t hΦ
  obtain ⟨s, hs, h, hh⟩ := hS A
  refine ⟨s, hs, q ∘ₗ h, ?_⟩
  rw [← hA]
  ext x
  have hx := LinearMap.congr_fun hh x
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub] at hx ⊢
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, ← hx, map_sub]
  abel

/-- If `π₀ ∘ M₀ = 0` and every `A` is `s + (P M₀ - M₀ Q)` with `s ∈ S`, then
`π₀ ∘ (A - s) = (π₀ ∘ P) ∘ M₀`, so the hypothesis of `DerivativeOnto` on `S` holds. -/
theorem derivativeOnto_hyp_of_decomp {R F₀ F₁ I : Type} [CommRing R] [AddCommGroup F₀]
    [Module R F₀] [AddCommGroup F₁] [Module R F₁] [AddCommGroup I] [Module R I]
    (π₀ : F₀ →ₗ[R] I) (M₀ : F₁ →ₗ[R] F₀) (S : Set (F₁ →ₗ[R] F₀)) (hM : π₀ ∘ₗ M₀ = 0)
    (hS : ∀ A, ∃ s ∈ S, ∃ (P : F₀ →ₗ[R] F₀) (Q : F₁ →ₗ[R] F₁), A = s + (P ∘ₗ M₀ - M₀ ∘ₗ Q)) :
    ∀ A : F₁ →ₗ[R] F₀, ∃ s ∈ S, ∃ h : F₀ →ₗ[R] I, π₀ ∘ₗ (A - s) = h ∘ₗ M₀ := by
  intro A
  obtain ⟨s, hs, P, Q, rfl⟩ := hS A
  refine ⟨s, hs, π₀ ∘ₗ P, ?_⟩
  ext x
  have h0 : π₀ (M₀ (Q x)) = 0 := by simpa using LinearMap.congr_fun hM (Q x)
  simp [h0]

end Window

end

end UnionCorr
