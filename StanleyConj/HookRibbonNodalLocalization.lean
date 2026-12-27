import StanleyConj.HookRibbonNodalJets
import StanleyConj.UnionFKDerivedRestriction
import Mathlib.RingTheory.Localization.Ideal

/-!
# Scheme-theoretic inverse image in a localized chart

For §2 of Codex, `bdd_hook_germ.md` at `52e4bc7`, specialize finite-order
inversion to a map given on a principal open. We extend each ideal to the
localization and contract it to polynomial coordinates. This retains
nilpotents. At every finite order the denominator is a unit.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open UnionCorr UnionCorr.StairTC MvPolynomial

variable {σ τ : Type} (N : σ → Pol τ) (D : Pol τ)

/-- Pullback by the tuple of fractions with numerators `N` and common
denominator `D`, over the whole principal open. -/
def fractions : Pol σ →ₐ[ℂ] Localization.Away D :=
  aeval fun i => Ring.inverse (algebraMap _ (Localization.Away D) D) *
    algebraMap _ (Localization.Away D) (N i)

/-- Clearing the common denominator on a coordinate. -/
theorem fractions_X (i : σ) :
    algebraMap _ (Localization.Away D) D * fractions N D (X i) =
      algebraMap _ (Localization.Away D) (N i) := by
  rw [fractions, aeval_X, ← mul_assoc, Ring.mul_inverse_cancel _
    (IsLocalization.Away.algebraMap_isUnit D), one_mul]

/-- Polynomial ideal of the scheme-theoretic closure of the inverse
image on the principal open. -/
def pullIdeal (I : Ideal (Pol σ)) : Ideal (Pol τ) :=
  (I.map (fractions N D)).under (Pol τ)

/-- A finite inverse of `D` can be chosen to have constant coefficient one. -/
theorem inverse_jet (hD : constantCoeff D = 1) (n : ℕ) :
    ∃ Q : Pol τ, constantCoeff Q = 1 ∧ D * Q - 1 ∈ degGe n := by
  let π := Ideal.Quotient.mk (degGe (n+1) : Ideal (Pol τ))
  have hu : IsUnit (π D) := isUnit_mk_of_degGe_le le_rfl (by rw [hD]; exact one_ne_zero)
  obtain ⟨u,hu⟩ := hu
  obtain ⟨Q,hQ⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : Pol τ ⧸ degGe (n+1))
  have he : D * Q - 1 ∈ degGe (n+1) := by
    apply Ideal.Quotient.eq.mp
    change π (D * Q) = π 1
    change π Q = _ at hQ
    rw [map_mul, hQ, map_one, ← hu, Units.mul_inv]
  refine ⟨Q, ?_, degGe_mono (Nat.le_succ n) he⟩
  have ht := constantCoeff_of_mem_degGe_one (degGe_mono (Nat.succ_pos n) he)
  rwa [map_sub, map_mul, hD, one_mul, map_one, sub_eq_zero] at ht

/-- Reduction on the principal open induces the expected polynomial
substitution when `Q` inverts the denominator modulo order `n`. -/
theorem fractions_reduce {n : ℕ} (π : Localization.Away D →ₐ[ℂ] Pol τ ⧸ degGe n)
    (hπ : ∀ g : Pol τ, π (algebraMap _ _ g) = Ideal.Quotient.mk _ g)
    {Q : Pol τ} (hQ : D * Q - 1 ∈ degGe n) :
    π.comp (fractions N D) =
      (Ideal.Quotient.mkₐ ℂ (degGe n)).comp (aeval (fun i => Q * N i)) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X]
  let ρ := Ideal.Quotient.mk (degGe n : Ideal (Pol τ))
  have hinv : ρ D * ρ Q = 1 := by
    rw [← map_mul, ← map_one ρ]
    exact Ideal.Quotient.eq.mpr hQ
  have he := congrArg π (fractions_X N D i)
  rw [map_mul, hπ, hπ] at he
  change ρ D * _ = ρ (N i) at he
  change _ = ρ (Q * N i)
  rw [map_mul, ← he, ← mul_assoc, mul_comm (ρ Q), hinv, one_mul]

variable {J : Ideal (Pol σ)} (E : LinearChart J τ)

/-- Each truncation of the contracted ideal is the image of the original
equations by a polynomial substitution with the prescribed linear part. -/
theorem fractions_jet (hD : constantCoeff D = 1)
    (hL : ∀ i, N i - E.L (X i) ∈ degGe 2)
    (hJ : ∀ f ∈ J, fractions N D f = 0) (I : Ideal (Pol σ)) (n : ℕ) :
    ∃ F, E.JetAt I (pullIdeal N D I) n F := by
  obtain ⟨Q,hq,hQ⟩ := inverse_jet D hD n
  let F : Pol σ →ₐ[ℂ] Pol τ := aeval (fun i => Q * N i)
  let ρ := Ideal.Quotient.mkₐ ℂ (degGe n : Ideal (Pol τ))
  have hu : IsUnit (ρ D) := isUnit_mk_of_degGe_le le_rfl (by rw [hD]; exact one_ne_zero)
  let π : Localization.Away D →ₐ[ℂ] Pol τ ⧸ degGe n :=
    IsLocalization.Away.liftAlgHom D (f := ρ) hu
  have hπ (g : Pol τ) : π (algebraMap _ _ g) = Ideal.Quotient.mk _ g :=
    IsLocalization.Away.lift_eq D (g := ρ.toRingHom) hu g
  have he : π.comp (fractions N D) = ρ.comp F := fractions_reduce N D π hπ hQ
  refine ⟨F, ?_, ?_, ?_⟩
  · intro i
    have h₁ := mem_degGe_one (show constantCoeff (Q-1) = 0 by simp [hq])
    have h₂ := mem_degGe_of_isHomogeneous (E.linear i)
    rw [show F (X i) = Q * N i from aeval_X _ _, show Q * N i - E.L (X i) =
      Q * (N i - E.L (X i)) + (Q-1) * E.L (X i) by ring]
    exact add_mem (Ideal.mul_mem_left _ _ (hL i)) (mul_mem_degGe h₁ h₂)
  · intro f hf
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (ρ.comp F) f = 0
    rw [← he, AlgHom.comp_apply, hJ f hf, map_zero]
  · have hc : Ideal.Quotient.mk (degGe n : Ideal (Pol τ)) =
        π.toRingHom.comp (algebraMap (Pol τ) (Localization.Away D)) :=
      RingHom.ext fun g => (hπ g).symm
    have hr : (Ideal.Quotient.mk (degGe n)).comp F.toRingHom =
        π.toRingHom.comp (fractions N D).toRingHom :=
      congrArg AlgHom.toRingHom he.symm
    rw [hr, hc, pullIdeal, ← Ideal.map_map, ← Ideal.map_map,
      IsLocalization.map_under (Submonoid.powers D) (Localization.Away D)]
    rfl

end SymFun.HookRibbon.Nodal
