import StanleyConj.WindowDefs
import StanleyConj.UnionTCEquiv
import StanleyConj.UnionTCFiltration
import StanleyConj.UnionKPolyFree

/-!
# Tangent cones of general triples: cones at a point, locality, Hilbert functions

This file proves that tangent cones are local (the tangent cone of a variety at a point depends
only on a neighbourhood of the point) and that equivariantly isomorphic germs have tangent cones
with the same Hilbert function. It is general material, for every triple `(μ, ν; λ)`. The
statements are elementary and ours, and no source is used.

* `IsLinearIso` (an isomorphism of the coordinate rings of two tangent cones
  that maps each coordinate to the class of a linear form), `prodIdeal` (the ideal of a product),
  `stab` (the ideal of `Z × ℂ^a`), `tcAt J p` (the tangent cone of `Z(J)` at `p`), and the
  statement `TCLocal` (tangent cones are local).
* `tcLocal : TCLocal`, with `lowForm_mem_of_mul_mem`, `transl_transl_neg`,
  `constantCoeff_transl`.
* `hilb_tangentCone_eq_of_equiv` (an equivariant isomorphism gives tangent cones with the same
  Hilbert function) and `kTS_finite` (the `K`-polynomial of the tangent space of the chart has
  finite support).
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

/-! ## Cones -/

section Cones

variable {σ τ : Type*}

/-- `e` is induced by a linear isomorphism of the Zariski tangent spaces: it maps each coordinate
to the class of a linear form. -/
def IsLinearIso {J : Ideal (MvPolynomial σ ℂ)} {J' : Ideal (MvPolynomial τ ℂ)}
    (e : (MvPolynomial σ ℂ ⧸ J) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J')) : Prop :=
  ∀ v : σ, ∃ g : MvPolynomial τ ℂ, g.IsHomogeneous 1 ∧
    e (Ideal.Quotient.mk J (X v)) = Ideal.Quotient.mk J' g

/-- The ideal of a product `Z × Z'`. -/
def prodIdeal (J : Ideal (MvPolynomial σ ℂ)) (J' : Ideal (MvPolynomial τ ℂ)) :
    Ideal (MvPolynomial (σ ⊕ τ) ℂ) :=
  J.map (rename Sum.inl) ⊔ J'.map (rename Sum.inr)

/-- The ideal of `Z × ℂ^a`. -/
def stab (J : Ideal (MvPolynomial σ ℂ)) (a : ℕ) : Ideal (MvPolynomial (σ ⊕ Fin a) ℂ) :=
  J.map (rename Sum.inl)

/-- The tangent cone of `Z(J)` at the point `p`. `Window.transl p` is `f ↦ f(· + p)`, so
`J.map (Window.transl p)` is the ideal of `Z(J) - p`. -/
def tcAt (J : Ideal (MvPolynomial σ ℂ)) (p : σ → ℂ) : Ideal (MvPolynomial σ ℂ) :=
  tangentConeIdeal (J.map (Window.transl p))

end Cones

/-- **Tangent cones are local**: if `J ≤ J'`, `h(p) ≠ 0`, and every `f ∈ J'` has `h^N f ∈ J` for
some `N`, then `Z(J)` and `Z(J')` have the same tangent cone at `p`. -/
def TCLocal : Prop :=
  ∀ (σ : Type) (J J' : Ideal (MvPolynomial σ ℂ)) (p : σ → ℂ) (h : MvPolynomial σ ℂ),
    J ≤ J' → eval p h ≠ 0 → (∀ f ∈ J', ∃ N : ℕ, h ^ N * f ∈ J) → tcAt J p = tcAt J' p

/-! ## Tangent cones are local -/

open StairTC StairTC.FreeAux

/-- If `g(0) ≠ 0` and `g f ∈ I`, the form of lowest degree of `f` lies in the tangent cone ideal
of `I`: the component of degree `lowDeg f` of `g f` is `g(0) · lowForm f`. -/
theorem lowForm_mem_of_mul_mem {σ : Type*} (I : Ideal (MvPolynomial σ ℂ))
    (g f : MvPolynomial σ ℂ) (hc : constantCoeff g ≠ 0) (hgf : g * f ∈ I) :
    lowForm f ∈ tangentConeIdeal I := by
  have hf : f ∈ (degGe (lowDeg f) : Ideal (MvPolynomial σ ℂ)) := mem_degGe_lowDeg f
  have hg' : g - C (constantCoeff g) ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ)) :=
    mem_degGe_one (by simp)
  have h1 : (g - C (constantCoeff g)) * f ∈ (degGe (1 + lowDeg f) : Ideal (MvPolynomial σ ℂ)) :=
    mul_mem_degGe hg' hf
  have h2 : homogeneousComponent (lowDeg f) ((g - C (constantCoeff g)) * f) = 0 := by
    ext e
    rw [coeff_homogeneousComponent, coeff_zero]
    split_ifs with he
    · exact (mem_degGe_iff_coeff _ _).1 h1 e (by omega)
    · rfl
  have h3 : homogeneousComponent (lowDeg f) (g * f) = C (constantCoeff g) * lowForm f := by
    have h : g * f = (g - C (constantCoeff g)) * f + C (constantCoeff g) * f := by ring
    rw [h, map_add, h2, zero_add, homogeneousComponent_C_mul]
    rfl
  have h0 : g * f ∈ (degGe (0 + lowDeg f) : Ideal (MvPolynomial σ ℂ)) :=
    mul_mem_degGe (mem_degGe_zero g) hf
  rw [zero_add] at h0
  have h4 := homogeneousComponent_mem_tangentConeIdeal I hgf (k := lowDeg f) h0
  rw [h3] at h4
  have h5 := (tangentConeIdeal I).mul_mem_left (C (constantCoeff g)⁻¹) h4
  rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul] at h5

/-- `Window.transl p` is surjective: `transl p (transl (-p) f) = f`. -/
theorem transl_transl_neg {σ : Type*} (p : σ → ℂ) (f : MvPolynomial σ ℂ) :
    Window.transl p (Window.transl (-p) f) = f := by
  have h : (Window.transl p).comp (Window.transl (-p)) = AlgHom.id ℂ (MvPolynomial σ ℂ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [Window.transl]
  exact congrArg (fun φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ => φ f) h

/-- The constant coefficient of the translate of `h` by `p` is `h(p)`. -/
theorem constantCoeff_transl {σ : Type*} (p : σ → ℂ) (h : MvPolynomial σ ℂ) :
    constantCoeff (Window.transl p h) = eval p h := by
  have h1 : (constantCoeff : MvPolynomial σ ℂ →+* ℂ).comp
      (Window.transl p : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom = eval p := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [Window.transl]
    · intro i; simp [Window.transl]
  exact congrArg (fun φ : MvPolynomial σ ℂ →+* ℂ => φ h) h1

/- Proof (source). Not a step of the note (the note uses it without statement in the proofs after
Lemma 5.1). In TeX:

Let $\tau_p f = f(\cdot + p)$, an automorphism of $\mathbb{C}[\sigma]$, so that
$\tau_p(J) \subseteq \tau_p(J')$ are ideals and
$\mathrm{TC}_p(J) \subseteq \mathrm{TC}_p(J')$. Let $f \in \tau_p(J')$, $f = \tau_p f'$ with
$f' \in J'$, and $h^N f' \in J$. Then $g := \tau_p(h^N)$ has $g(0) = h(p)^N \neq 0$ and
$g f \in \tau_p(J)$. With $k$ the lowest degree of $f$, the component of degree $k$ of $g f$ is
$g(0)$ times the lowest form of $f$, and $g f$ has no monomial of degree $< k$, so this component
lies in the tangent cone ideal of $\tau_p(J)$.

The Lean proof follows this; it does not use that the lowest form of a product is the product of
the lowest forms, only the case where one factor has a nonzero constant term. -/
/-- **Tangent cones are local** (`TCLocal`): if `J ≤ J'`, `h(p) ≠ 0`, and every `f ∈ J'` has
`h^N f ∈ J` for some `N`, then `Z(J)` and `Z(J')` have the same tangent cone at `p`. -/
theorem tcLocal : TCLocal := by
  intro σ J J' p h hJ hp hloc
  apply le_antisymm
  · exact Ideal.span_mono (Set.image_mono (Ideal.map_mono hJ))
  · apply Ideal.span_le.2
    rintro _ ⟨f, hf, rfl⟩
    have hsurj : Function.Surjective (Window.transl p : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) :=
      fun f => ⟨_, transl_transl_neg p f⟩
    obtain ⟨f', hf', rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1 hf
    obtain ⟨N, hN⟩ := hloc f' hf'
    apply lowForm_mem_of_mul_mem _ (Window.transl p (h ^ N))
    · rw [constantCoeff_transl, map_pow]
      exact pow_ne_zero _ hp
    · rw [← map_mul]
      exact Ideal.mem_map_of_mem _ hN

/-! ## Tangent cones of equivariantly isomorphic germs -/

/-- An equivariant isomorphism `ℂ[σ]/I ≃ ℂ[τ]/J`, with nonzero coordinate weights without a
total-degree part and `J` homogeneous, gives tangent cones with the same Hilbert function in the
grading by `𝕋` and the total degree. -/
theorem hilb_tangentCone_eq_of_equiv {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] (wσ : σ → TBasis →₀ ℤ) (wτ : τ → TBasis →₀ ℤ) (hσ : ∀ v, wσ v ≠ 0)
    (hτ : ∀ u, wτ u ≠ 0) (hσ0 : ∀ v, wσ v TBasis.deg = 0) (hτ0 : ∀ u, wτ u TBasis.deg = 0)
    (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ)) (hJ : IsHomogeneousIdeal wτ J)
    (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)) (he : IsEquivariant wσ wτ e) :
    hilb (refineW TBasis.deg wσ) (tangentConeIdeal I) =
      hilb (refineW TBasis.deg wτ) (tangentConeIdeal J) := by
  obtain ⟨hI, Φ, Ψ, hΦ, hΨ, hΦ0, hΨ0, hΦI, hΨJ, hΨΦ, hΦΨ, -⟩ :=
    exists_maps_of_equiv wσ wτ hσ hτ I J hJ e he
  funext δ
  by_cases hδ : δ TBasis.deg < 0
  · rw [hilb_refineW_eq_zero _ _ hσ0 _ _ hδ, hilb_refineW_eq_zero _ _ hτ0 _ _ hδ]
  push_neg at hδ
  set k := (δ TBasis.deg).toNat with hk
  set γ := δ - (k : ℤ) • Finsupp.single TBasis.deg 1 with hγdef
  have hkδ : (k : ℤ) = δ TBasis.deg := Int.toNat_of_nonneg hδ
  have hγ : γ TBasis.deg = 0 := by simp [γ, hkδ]
  have hδγ : δ = γ + (k : ℤ) • Finsupp.single TBasis.deg 1 := by simp [γ]
  have h1 := hilb_tangentCone_add_truncDim TBasis.deg wσ hσ0 I hI γ hγ k
  have h2 := hilb_tangentCone_add_truncDim TBasis.deg wτ hτ0 J hJ γ hγ k
  have ht := fun j => truncDim_eq_of_maps wσ wτ I J Φ Ψ hΦ hΨ hΦ0 hΨ0 hΦI hΨJ hΨΦ hΦΨ γ j
  rw [hδγ, ht k, ht (k + 1)] at *
  omega

/-- The `K`-polynomial `𝒦(V_T)` of the tangent space `V_T` of the chart at `I_T` has finitely
many nonzero coefficients. -/
theorem kTS_finite (μ ν lam : YoungDiagram) : (Function.support (kTS μ ν lam)).Finite :=
  kPoly_support_finite _ (isPositive_of_deg _ (refineW_deg _ (wT_deg _ _ _))) _
    (isHomogeneousIdeal_tangentConeIdeal _ _ (wT_deg _ _ _) _ (chartIdealT_homogeneous _ _ _))

end

end UnionCorr
