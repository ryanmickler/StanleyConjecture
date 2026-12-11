import StanleyConj.UnionFibreHom

/-!
# Degree zero of the coordinate Koszul complex

For two modules over the ordered plane the first cochain differential of
the Koszul resolution of the diagonal is the difference between the coordinate
actions on the target and source. Its kernel consists of ambient-linear maps.
For the two fibres of Appendix F we identify the block-equivariant cocycles
with `orderedFibreHom` and evaluate the normalized trace functional on the
cocycle given by restriction.
-/

open MvPolynomial

namespace UnionCorr.Isospectral

noncomputable section

section PolynomialModules

variable {R σ : Type*} [CommRing R]
variable (M N : Type*) [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
variable [Module (MvPolynomial σ R) M] [Module (MvPolynomial σ R) N]
variable [IsScalarTower R (MvPolynomial σ R) M] [IsScalarTower R (MvPolynomial σ R) N]

/-- The first Koszul cochain differential for the coordinate differences of
the diagonal. Its component at `i` sends `φ` to `Xᵢ ∘ φ − φ ∘ Xᵢ`, using
the actions of the same polynomial variable on the two modules. -/
def coordinateKoszulD₀ : (M →ₗ[R] N) →ₗ[R] (σ → M →ₗ[R] N) where
  toFun φ i := (DistribSMul.toLinearMap R N (X i : MvPolynomial σ R)).comp φ -
    φ.comp (DistribSMul.toLinearMap R M (X i : MvPolynomial σ R))
  map_add' φ ψ := by
    ext i x
    simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
  map_smul' c φ := by
    ext i x
    simp [smul_sub]

/-- A base-linear map between polynomial modules is a degree-zero cocycle
precisely when it intertwines multiplication by every polynomial. The
argument by polynomial induction works over any commutative base ring. -/
theorem mem_ker_coordinateKoszulD₀_iff (φ : M →ₗ[R] N) :
    φ ∈ (coordinateKoszulD₀ (σ := σ) M N).ker ↔
      ∀ (f : MvPolynomial σ R) (x : M), φ (f • x) = f • φ x := by
  constructor
  · intro h
    have hX (i : σ) (x : M) : φ ((X i : MvPolynomial σ R) • x) = (X i : MvPolynomial σ R) • φ x := by
      have hi := LinearMap.congr_fun (congrFun (LinearMap.mem_ker.mp h) i) x
      exact (sub_eq_zero.mp hi).symm
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      intro x
      simpa only [C_eq_algebraMap, IsScalarTower.algebraMap_smul] using φ.map_smul c x
    | add f g hf hg =>
      intro x
      rw [add_smul, add_smul, map_add, hf, hg]
    | mul_X f i hf =>
      intro x
      rw [mul_smul, mul_smul, hf, hX]
  · intro h
    apply LinearMap.mem_ker.mpr
    funext i
    apply LinearMap.ext
    intro x
    exact sub_eq_zero.mpr (h (X i) x).symm

end PolynomialModules

variable {μ ν lam : YoungDiagram} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The degree-zero cocycles commuting with the two block permutations, in
the complex-linear model for the ordered fibres. The cocycle condition
imposes all coordinate commutators at once. -/
def orderedFibreKoszulCocycles (ι κ : Type*) [Fintype ι] [Fintype κ] (p : ChartRing lam →ₐ[ℂ] ℂ)
    (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ) :
    let A := OrderedBlockPlane ι κ
    Submodule ℂ ((A ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p) →ₗ[ℂ]
      (A ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)) where
  carrier := {φ | φ ∈ (coordinateKoszulD₀ (R := ℂ) (σ := (ι ⊕ κ) × Fin 2) _ _).ker ∧
    ∀ (g : Equiv.Perm ι × Equiv.Perm κ) x,
      φ (orderedSpectrumFibreRelabel (g.1.sumCongr g.2) p x) = orderedSpectrumFibreProductRelabel g p₁ p₂ (φ x)}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => (map_zero _).symm⟩
  add_mem' := by
    rintro φ ψ ⟨hφ, eφ⟩ ⟨hψ, eψ⟩
    exact ⟨Submodule.add_mem _ hφ hψ, fun g x => by simp only [LinearMap.add_apply, eφ g, eψ g, map_add]⟩
  smul_mem' := by
    rintro c φ ⟨hφ, eφ⟩
    exact ⟨Submodule.smul_mem _ _ hφ, fun g x => by simp only [LinearMap.smul_apply, eφ g, map_smul]⟩

/-- Forgetting ambient linearity identifies the affine equivariant Hom with
the block-equivariant degree-zero Koszul cocycles. The inverse recovers
ambient linearity from the vanishing of the coordinate commutators. -/
def orderedFibreHomEquivKoszulCocycles (ι κ : Type*) [Fintype ι] [Fintype κ]
    (p : ChartRing lam →ₐ[ℂ] ℂ) (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ) :
    orderedFibreHom ι κ p p₁ p₂ ≃ₗ[ℂ] orderedFibreKoszulCocycles ι κ p p₁ p₂ where
  toFun φ := ⟨φ.val.restrictScalars ℂ,
    (mem_ker_coordinateKoszulD₀_iff _ _ _).mpr (fun f x => φ.val.map_smul f x), φ.property⟩
  invFun φ := ⟨{ toAddHom := φ.val.toAddHom
                 map_smul' := (mem_ker_coordinateKoszulD₀_iff _ _ _).mp φ.property.1 }, φ.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On the containment locus, the functional on the degree-zero Koszul term
takes the value one on the restriction cocycle. This supplies the fibrewise
unit computation before a relative complex or its global section is constructed. -/
theorem normalizedTraceAtOne_restriction_cocycle (p : ChartRing lam →ₐ[ℂ] ℂ)
    (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ)
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν))
    (h : orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂) :
    normalizedTraceAtOne _ _ ((orderedFibreHomEquivKoszulCocycles ι κ p p₁ p₂
      (orderedFibreRestriction p p₁ p₂ h)).val) = 1 :=
  orderedFibreHomAtOne_restriction p p₁ p₂ hι hκ h

end
end UnionCorr.Isospectral
