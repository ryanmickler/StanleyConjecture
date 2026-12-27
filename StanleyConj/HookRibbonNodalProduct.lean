import StanleyConj.HookRibbonNodalChart
import StanleyConj.HookRibbonNodalLocalization
import StanleyConj.HookRibbonModel

/-!
# The localized hook chart with additional affine coordinates

For Codex, `bdd_hook_germ.md` at `52e4bc7`, §§2–3, leave the
commuting-pair coordinates fixed and change the Hilbert chart only. We
include any number of additional coordinates in the first summand to
match the order of `Window.ACoord`.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open UnionCorr UnionCorr.Window UnionCorr.StairTC MvPolynomial

variable {σ τ : Type} (α : Type)

/-- Extend a polynomial substitution by the identity on the first block. -/
def withFree (L : Pol σ →ₐ[ℂ] Pol τ) : Pol (α ⊕ σ) →ₐ[ℂ] Pol (α ⊕ τ) :=
  aeval (Sum.elim (fun i => X (.inl i)) (fun j => rename Sum.inr (L (X j))))

/-- The first block is unchanged. -/
theorem withFree_left (L : Pol σ →ₐ[ℂ] Pol τ) (i : α) :
    withFree α L (X (.inl i)) = X (.inl i) := by
  rw [withFree, aeval_X]
  rfl

/-- Substitution in the second block commutes with its inclusion. -/
theorem withFree_right (L : Pol σ →ₐ[ℂ] Pol τ) (g : Pol σ) :
    withFree α L (rename Sum.inr g) = rename Sum.inr (L g) := by
  have he : (withFree α L).comp (rename Sum.inr) = (rename Sum.inr).comp L := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, rename_X, withFree, aeval_X]
    rfl
  exact DFunLike.congr_fun he g

/-- A coordinate in the second block is substituted by the corresponding
coordinate image in the second block. -/
theorem withFree_X (L : Pol σ →ₐ[ℂ] Pol τ) (j : σ) :
    withFree α L (X (.inr j)) = rename Sum.inr (L (X j)) := by
  rw [← withFree_right, rename_X]

/-- Extending a linear substitution leaves it linear. -/
theorem withFree_linear (L : Pol σ →ₐ[ℂ] Pol τ) (h : ∀ i, (L (X i)).IsHomogeneous 1)
    (j : α ⊕ σ) : (withFree α L (X j)).IsHomogeneous 1 := by
  cases j with
  | inl i => rw [withFree_left]; exact isHomogeneous_X _ _
  | inr j => rw [withFree_X]; exact (h j).rename_isHomogeneous

/-- A split differential remains split after adding free variables. -/
def LinearChart.withFreeVars {J : Ideal (Pol σ)} (E : LinearChart J τ) :
    LinearChart (J.map (rename (Sum.inr : σ → α ⊕ σ))) (α ⊕ τ) where
  L := withFree α E.L
  G := withFree α E.G
  linear := withFree_linear α E.L E.linear
  section_linear := withFree_linear α E.G E.section_linear
  split f := by
    have he : (withFree α E.L).comp (withFree α E.G) = AlgHom.id ℂ _ := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      cases j with
      | inl i => rw [withFree_left, withFree_left]
      | inr j => rw [withFree_X, withFree_right, E.split, rename_X]
    exact DFunLike.congr_fun he f
  defect j := by
    cases j with
    | inl i => rw [withFree_left, withFree_left, sub_self]; exact zero_mem _
    | inr j =>
      rw [withFree_X, withFree_right, ← rename_X (Sum.inr : σ → α ⊕ σ), ← map_sub]
      let r : Pol σ →ₐ[ℂ] Pol (α ⊕ σ) := rename Sum.inr
      exact tangentCone_map_mem r r (J.map r) J
        (fun i => by rw [show r (X i) = X (Sum.inr i) from rename_X _ _]; exact isHomogeneous_X _ _)
        (fun i => by rw [sub_self]; exact zero_mem _) 1 (by simp)
        (fun g hg => by rw [one_mul]; exact Ideal.mem_map_of_mem r hg) _ (E.defect j)

variable (a b : ℕ)

/-- The common denominator in the parameter block. -/
def blockDen : Pol (α ⊕ Param a b) := rename Sum.inr (chartDen a b)

/-- The extra coordinates have numerator equal to themselves times
the denominator. The chart coordinates use the orbit numerators. -/
def blockNum : α ⊕ ChartVar (hookShape a b) → Pol (α ⊕ Param a b) :=
  Sum.elim (fun i => X (.inl i) * blockDen α a b)
    (fun j => rename Sum.inr (chartNum a b j))

/-- The denominator is one at zero, also with free coordinates. -/
theorem blockDen_zero : constantCoeff (blockDen α a b) = 1 := by
  rw [blockDen, constantCoeff_rename, ← eval_zero, chartDen_zero]

/-- Linear parts of the block numerators are the product differential. -/
theorem blockNum_linear (j : α ⊕ ChartVar (hookShape a b)) :
    blockNum α a b j - withFree α (hookLinear a b).L (X j) ∈ degGe 2 := by
  cases j with
  | inl i =>
    rw [withFree_left, blockNum, Sum.elim_inl]
    have h := mem_degGe_one (show constantCoeff (blockDen α a b - 1) = 0 by
      rw [map_sub, blockDen_zero, map_one, sub_self])
    simpa only [mul_sub, mul_one] using mul_mem_degGe (X_mem_degGe_one (.inl i)) h
  | inr j =>
    rw [blockNum, Sum.elim_inr, withFree_X, hookLinear_X, ← map_sub]
    have ht : constantCoeff (chartNum a b j) = 0 := by
      rw [← eval_zero]
      exact congrFun (chartNum_zero a b) j
    exact algHom_mem_degGe (rename Sum.inr) (fun k => by simp)
      (sub_homogeneousComponent_mem (mem_degGe_one ht))

/-- In the localized ring the chart equations vanish under the
product substitution. This uses the scheme-theoretic chart equations. -/
theorem blockNum_chart (g : Pol (α ⊕ ChartVar (hookShape a b)))
    (hg : g ∈ (chartIdeal (hookShape a b)).map (rename Sum.inr)) :
    fractions (blockNum α a b) (blockDen α a b) g = 0 := by
  let D := blockDen α a b
  let ρ := (algebraMap _ (Localization.Away D)).comp
    (rename (R := ℂ) (Sum.inr : Param a b → α ⊕ Param a b)).toRingHom
  have hu : IsUnit (ρ (chartDen a b)) := IsLocalization.Away.algebraMap_isUnit D
  let z := Ring.inverse (ρ (chartDen a b)) • (ρ ∘ chartNum a b)
  let φ := fractions (blockNum α a b) D
  have he : φ.comp (rename Sum.inr) = aeval z := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, rename_X, aeval_X]
    unfold φ fractions
    rw [aeval_X]
    rfl
  have h : (chartIdeal (hookShape a b)).map
      (rename (Sum.inr : _ → α ⊕ ChartVar (hookShape a b))) ≤ RingHom.ker φ := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    change φ (rename Sum.inr f) = 0
    rw [← AlgHom.comp_apply, he]
    exact (chartIdeal_le_ker_aeval z).mpr (chartFractions_isChartPoint a b ρ hu) hf
  exact h hg

end SymFun.HookRibbon.Nodal
