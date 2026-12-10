import StanleyConj.GenTangentConeDefs

/-!
# Equivariant isomorphisms preserve the truncations `ℂ[z]/(I + 𝔪^k)`

An isomorphism `e : ℂ[σ]/I ≃ ℂ[τ]/J` that sends each coordinate to the class of a polynomial of
the same torus weight (`IsEquivariant`), with all coordinate weights nonzero and `J` homogeneous,
lifts to graded algebra maps `Φ : ℂ[σ] → ℂ[τ]`, `Ψ : ℂ[τ] → ℂ[σ]` that are inverse to each other
modulo `I` and `J` and preserve the maximal ideals of the origins. Such maps preserve
`dim (ℂ[z]/(I + 𝔪^k))_γ` for every torus degree `γ` and every `k`. The tangent cones of two
equivariantly isomorphic germs then have the same Hilbert function (`GenTangentCone.lean`,
`UnionStaircaseTC.lean`). The file is elementary and uses no external source.

* `truncDim_eq_of_maps`: the second statement.
* `exists_maps_of_equiv`: the first statement. It also gives the homogeneity of `I`.
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

namespace StairTC

variable {σ τ G : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

section Helpers

omit [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-! ## Algebra maps sending coordinates to homogeneous polynomials -/

/-- An algebra map sending each coordinate to a homogeneous polynomial of the coordinate's weight
sends homogeneous polynomials to homogeneous polynomials of the same weight. -/
theorem isWeightedHomogeneous_algHom {M : Type*} [AddCommMonoid M] {wσ : σ → M} {wτ : τ → M}
    (Φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (hΦ : ∀ v, IsWeightedHomogeneous wτ (Φ (X v)) (wσ v)) {f : MvPolynomial σ ℂ} {m : M}
    (hf : IsWeightedHomogeneous wσ f m) : IsWeightedHomogeneous wτ (Φ f) m := by
  classical
  rw [MvPolynomial.aeval_unique Φ, f.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, algebraMap_eq]
  have hw : Finsupp.weight wσ d = m := hf (mem_support_iff.mp hd)
  have h1 := (isWeightedHomogeneous_C wτ (coeff d f)).mul
    (IsWeightedHomogeneous.prod d.support (fun i => (Φ ∘ X) i ^ d i) (fun i => d i • wσ i)
      fun i _ => (hΦ i).pow (d i))
  rw [zero_add] at h1
  rw [← hw, Finsupp.weight_apply]
  exact h1

/-- A homogeneous polynomial of nonzero weight has constant coefficient zero. -/
theorem constantCoeff_eq_zero_of_isWeightedHomogeneous {M : Type*} [AddCommMonoid M]
    {w : σ → M} {p : MvPolynomial σ ℂ} {m : M} (hp : IsWeightedHomogeneous w p m) (hm : m ≠ 0) :
    constantCoeff p = 0 := by
  by_contra h
  rw [constantCoeff_eq] at h
  have h1 := hp h
  rw [map_zero] at h1
  exact hm h1.symm

/-! ## The ideals `degGe k` -/

/-- Every polynomial lies in `degGe 0`. -/
theorem mem_degGe_zero (f : MvPolynomial σ ℂ) : f ∈ degGe 0 := fun _ _ => Nat.zero_le _

/-- `degGe l ⊆ degGe k` for `k ≤ l`. -/
theorem mem_degGe_of_le {k l : ℕ} (hkl : k ≤ l) {f : MvPolynomial σ ℂ} (hf : f ∈ degGe l) :
    f ∈ degGe k := fun d hd => hkl.trans (hf d hd)

/-- `degGe a · degGe b ⊆ degGe (a + b)`. -/
theorem mul_mem_degGe {a b : ℕ} {f g : MvPolynomial σ ℂ} (hf : f ∈ degGe a) (hg : g ∈ degGe b) :
    f * g ∈ degGe (a + b) := by
  classical
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul f g hd)
  rw [map_add Finsupp.degree]
  exact Nat.add_le_add (hf x hx) (hg y hy)

/-- The `n`-th power of an element of `degGe 1` lies in `degGe n`. -/
theorem pow_mem_degGe {f : MvPolynomial σ ℂ} (hf : f ∈ degGe 1) (n : ℕ) : f ^ n ∈ degGe n := by
  induction n with
  | zero => exact mem_degGe_zero _
  | succ n ih => rw [pow_succ]; exact mul_mem_degGe ih hf

/-- A finite product of elements of `degGe (n i)` lies in `degGe (∑ n i)`. -/
theorem prod_mem_degGe {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) (n : ι → ℕ)
    (h : ∀ i ∈ s, f i ∈ degGe (n i)) : ∏ i ∈ s, f i ∈ degGe (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact mem_degGe_zero _
  | insert _ _ hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_degGe (h _ (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A polynomial with constant coefficient zero lies in `degGe 1`. -/
theorem mem_degGe_one {f : MvPolynomial σ ℂ} (hf : constantCoeff f = 0) : f ∈ degGe 1 := by
  intro d hd
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rw [Finsupp.degree_eq_zero_iff] at h0
  subst h0
  exact mem_support_iff.mp hd (by rw [← constantCoeff_eq]; exact hf)

/-- An algebra map sending each coordinate to a polynomial with constant coefficient zero maps
`degGe k` into `degGe k`. -/
theorem algHom_mem_degGe (Φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (hΦ0 : ∀ v, constantCoeff (Φ (X v)) = 0) {k : ℕ} {f : MvPolynomial σ ℂ} (hf : f ∈ degGe k) :
    Φ f ∈ degGe k := by
  classical
  rw [MvPolynomial.aeval_unique Φ, f.as_sum, map_sum]
  refine Ideal.sum_mem _ fun d hd => ?_
  rw [aeval_monomial]
  refine Ideal.mul_mem_left _ _ (mem_degGe_of_le (hf d hd) ?_)
  exact prod_mem_degGe d.support (fun i => (Φ ∘ X) i ^ d i) (fun i => d i)
    fun i _ => pow_mem_degGe (mem_degGe_one (hΦ0 i)) (d i)

/-- Under the hypotheses of `algHom_mem_degGe` and `Φ(I) ⊆ J`, `Φ` maps `I + degGe k` into
`J + degGe k`. -/
theorem algHom_mem_sup_degGe (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ))
    (Φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (hΦ0 : ∀ v, constantCoeff (Φ (X v)) = 0) (hΦI : ∀ f ∈ I, Φ f ∈ J) {k : ℕ}
    {f : MvPolynomial σ ℂ} (hf : f ∈ I ⊔ degGe k) : Φ f ∈ J ⊔ degGe k := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
  rw [map_add]
  exact Submodule.add_mem_sup (hΦI a ha) (algHom_mem_degGe Φ hΦ0 hb)

/-! ## The induced map of truncations -/

/-- The map `(ℂ[σ]/(I + degGe k))_γ → (ℂ[τ]/(J + degGe k))_γ` induced by `Φ`. -/
def truncMap (wσ : σ → G →₀ ℤ) (wτ : τ → G →₀ ℤ)
    (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ))
    (Φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (hΦ : ∀ v, IsWeightedHomogeneous wτ (Φ (X v)) (wσ v))
    (hΦ0 : ∀ v, constantCoeff (Φ (X v)) = 0) (hΦI : ∀ f ∈ I, Φ f ∈ J) (γ : G →₀ ℤ) (k : ℕ) :
    (gradedPiece wσ γ ⧸ ((I ⊔ degGe k).restrictScalars ℂ).comap (gradedPiece wσ γ).subtype) →ₗ[ℂ]
      (gradedPiece wτ γ ⧸ ((J ⊔ degGe k).restrictScalars ℂ).comap (gradedPiece wτ γ).subtype) :=
  Submodule.mapQ _ _
    (Φ.toLinearMap.restrict fun f (hf : f ∈ gradedPiece wσ γ) =>
      (isWeightedHomogeneous_algHom Φ hΦ hf : Φ f ∈ gradedPiece wτ γ))
    fun _ hf => algHom_mem_sup_degGe I J Φ hΦ0 hΦI hf

/-- `truncMap` on the class of `f` is the class of `Φ f`. -/
theorem truncMap_mk (wσ : σ → G →₀ ℤ) (wτ : τ → G →₀ ℤ)
    (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ))
    (Φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (hΦ : ∀ v, IsWeightedHomogeneous wτ (Φ (X v)) (wσ v))
    (hΦ0 : ∀ v, constantCoeff (Φ (X v)) = 0) (hΦI : ∀ f ∈ I, Φ f ∈ J) (γ : G →₀ ℤ) (k : ℕ)
    (f : gradedPiece wσ γ) :
    truncMap wσ wτ I J Φ hΦ hΦ0 hΦI γ k (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ⟨Φ f, isWeightedHomogeneous_algHom Φ hΦ f.2⟩ :=
  rfl

end Helpers

/-- Graded maps, inverse to each other modulo `I` and `J` and preserving the maximal ideals of the
origins, preserve `dim (ℂ[z]/(I + 𝔪^k))_γ`. -/
theorem truncDim_eq_of_maps (wσ : σ → G →₀ ℤ) (wτ : τ → G →₀ ℤ)
    (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ))
    (Φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ) (Ψ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ)
    (hΦ : ∀ v, IsWeightedHomogeneous wτ (Φ (X v)) (wσ v))
    (hΨ : ∀ u, IsWeightedHomogeneous wσ (Ψ (X u)) (wτ u))
    (hΦ0 : ∀ v, constantCoeff (Φ (X v)) = 0) (hΨ0 : ∀ u, constantCoeff (Ψ (X u)) = 0)
    (hΦI : ∀ f ∈ I, Φ f ∈ J) (hΨJ : ∀ g ∈ J, Ψ g ∈ I)
    (hΨΦ : ∀ f, Ψ (Φ f) - f ∈ I) (hΦΨ : ∀ g, Φ (Ψ g) - g ∈ J) (γ : G →₀ ℤ) (k : ℕ) :
    truncDim wσ I γ k = truncDim wτ J γ k := by
  unfold truncDim
  refine (LinearEquiv.ofLinear (truncMap wσ wτ I J Φ hΦ hΦ0 hΦI γ k)
    (truncMap wτ wσ J I Ψ hΨ hΨ0 hΨJ γ k) ?_ ?_).finrank_eq
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun g => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply, truncMap_mk]
    rw [Submodule.Quotient.eq]
    exact Ideal.mem_sup_left (hΦΨ g)
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun f => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply, truncMap_mk]
    rw [Submodule.Quotient.eq]
    exact Ideal.mem_sup_left (hΨΦ f)

/-- An equivariant isomorphism `ℂ[σ]/I ≃ ℂ[τ]/J` with nonzero coordinate weights and `J`
homogeneous: `I` is homogeneous, and there are maps `Φ`, `Ψ` as in `truncDim_eq_of_maps`. -/
theorem exists_maps_of_equiv (wσ : σ → TBasis →₀ ℤ) (wτ : τ → TBasis →₀ ℤ)
    (hσ : ∀ v, wσ v ≠ 0) (hτ : ∀ u, wτ u ≠ 0)
    (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ)) (hJ : IsHomogeneousIdeal wτ J)
    (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)) (he : IsEquivariant wσ wτ e) :
    IsHomogeneousIdeal wσ I ∧
      ∃ (Φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ) (Ψ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ),
        (∀ v, IsWeightedHomogeneous wτ (Φ (X v)) (wσ v)) ∧
        (∀ u, IsWeightedHomogeneous wσ (Ψ (X u)) (wτ u)) ∧
        (∀ v, constantCoeff (Φ (X v)) = 0) ∧ (∀ u, constantCoeff (Ψ (X u)) = 0) ∧
        (∀ f ∈ I, Φ f ∈ J) ∧ (∀ g ∈ J, Ψ g ∈ I) ∧
        (∀ f, Ψ (Φ f) - f ∈ I) ∧ (∀ g, Φ (Ψ g) - g ∈ J) ∧
        (∀ f, Ideal.Quotient.mk J (Φ f) = e (Ideal.Quotient.mk I f)) := by
  choose gv hgv using he
  obtain ⟨Φ, hΦX⟩ : ∃ Φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ, ∀ v, Φ (X v) = gv v :=
    ⟨aeval gv, aeval_X gv⟩
  have hΦhom : ∀ v, IsWeightedHomogeneous wτ (Φ (X v)) (wσ v) := fun v => by
    rw [hΦX]; exact (hgv v).1
  have hkey : ∀ f, Ideal.Quotient.mk J (Φ f) = e (Ideal.Quotient.mk I f) := by
    have h : (Ideal.Quotient.mkₐ ℂ J).comp Φ =
        (e : (MvPolynomial σ ℂ ⧸ I) →ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)).comp (Ideal.Quotient.mkₐ ℂ I) := by
      apply MvPolynomial.algHom_ext
      intro v
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.coe_coe, hΦX]
      exact ((hgv v).2).symm
    intro f
    exact AlgHom.congr_fun h f
  have hmem : ∀ f, Φ f ∈ J ↔ f ∈ I := by
    intro f
    rw [← Ideal.Quotient.eq_zero_iff_mem, hkey, ← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff e e.injective
  have hcomp : ∀ f γ, Φ (weightedHomogeneousComponent wσ γ f) =
      weightedHomogeneousComponent wτ γ (Φ f) := fun f γ =>
    (KTheory.component_map wσ wτ Φ.toLinearMap
      (fun _ _ hf => isWeightedHomogeneous_algHom Φ hΦhom hf) f γ).symm
  have hI : IsHomogeneousIdeal wσ I := by
    intro f hf γ
    rw [← hmem, hcomp]
    exact hJ _ ((hmem f).mpr hf) γ
  choose h hh using fun u : τ =>
    Ideal.Quotient.mk_surjective (I := I) (e.symm (Ideal.Quotient.mk J (X u)))
  have hΦh : ∀ u, Φ (weightedHomogeneousComponent wσ (wτ u) (h u)) - X u ∈ J := by
    intro u
    have h1 : Φ (h u) - X u ∈ J := by
      rw [← Ideal.Quotient.eq, hkey, hh, AlgEquiv.apply_symm_apply]
    have h2 := hJ _ h1 (wτ u)
    rwa [map_sub, ← hcomp, IsWeightedHomogeneous.weightedHomogeneousComponent_same
      (isWeightedHomogeneous_X ℂ wτ u)] at h2
  obtain ⟨Ψ, hΨX⟩ : ∃ Ψ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ,
      ∀ u, Ψ (X u) = weightedHomogeneousComponent wσ (wτ u) (h u) :=
    ⟨aeval fun u => weightedHomogeneousComponent wσ (wτ u) (h u), aeval_X _⟩
  have hΦΨ : ∀ g, Ideal.Quotient.mk J (Φ (Ψ g)) = Ideal.Quotient.mk J g := by
    have h' : (Ideal.Quotient.mkₐ ℂ J).comp (Φ.comp Ψ) = Ideal.Quotient.mkₐ ℂ J := by
      apply MvPolynomial.algHom_ext
      intro u
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hΨX]
      exact Ideal.Quotient.eq.mpr (hΦh u)
    intro g
    exact AlgHom.congr_fun h' g
  refine ⟨hI, Φ, Ψ, hΦhom, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hkey⟩
  · intro u
    rw [hΨX]
    exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
  · intro v
    rw [hΦX]
    exact constantCoeff_eq_zero_of_isWeightedHomogeneous (hgv v).1 (hσ v)
  · intro u
    rw [hΨX]
    exact constantCoeff_eq_zero_of_isWeightedHomogeneous
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _) (hτ u)
  · intro f hf
    exact (hmem f).mpr hf
  · intro g hg
    rw [← hmem, ← Ideal.Quotient.eq_zero_iff_mem, hΦΨ, Ideal.Quotient.eq_zero_iff_mem]
    exact hg
  · intro f
    rw [← Ideal.Quotient.eq]
    apply e.injective
    rw [← hkey, ← hkey, hΦΨ]
  · intro g
    rw [← Ideal.Quotient.eq]
    exact hΦΨ g

end StairTC

end

end UnionCorr
