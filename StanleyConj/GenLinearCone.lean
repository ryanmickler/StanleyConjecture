import StanleyConj.TangentSpaceProof
import StanleyConj.WindowAideal
import StanleyConj.WGACor44Maps
import StanleyConj.GenKTT

/-!
# Linear tangent cones of the union correspondence: `K`-polynomial and class

This file proves that when the tangent cone `TC_T` of the union correspondence at `I_T` is linearly
isomorphic to a vector space, its `K`-polynomial and its class (multidegree) are products over a
sub-multiset of the chart weights, and that the class of the tangent space `V_T` of the chart is
such a product. The results hold for every triple `T = (μ, ν; λ)`. The file imports no file for
`ν = (2, 1^k)`.

**Sources.**
* `positivity_s85_from_smoothness_for_lean.md` (`stanley/hidden_structure_2/`, report of
  9 December 2026), §2, steps 1 and 2.
* `positivity_notes.md` (`stanley/hidden_structure_2/`), 59.2, a section of 8 December 2026.
* `union_correspondence_note.tex` (version of 7 December 2026): the results are proved without its
  Claim K.
* The results are ours and unpublished.

**The torus.** The ideal `unionIdeal μ ν λ` of `𝔏` in the chart at `I_T` is homogeneous for the
weights `wT` of `𝕋` (`unionIdeal_homogeneous`): the torus scales the chart coordinates by the
characters of their weights, and on the matrices of multiplication by `x`, `y` this is the scaled
conjugation `t_d D⁻¹ (·) D` by a diagonal matrix `D`, which preserves the conditions defining
`unionSet` (the tools are those of `WindowAideal.lean`). So the tangent cone ideal is homogeneous
for `wT'` (`tc_homogeneous`).

**A linear cone.** `KTT.SmoothAtDim T d` gives an isomorphism `e` of `ℂ[V_T]/I` (with `I` the
tangent cone ideal) onto a polynomial ring that sends each coordinate to the class of a linear
form. Then `I` is the ideal of the polynomials vanishing on the image `W` of a linear map
(`exists_linMap_of_linearIso`). Since `I` is homogeneous, `W` is homogeneous
(`isWtHom_of_vanishing`, by the double annihilator of `W`). A homogeneous basis of `W`
(`WGA.Cor44.exists_wtBasis`) presents `ℂ[V_T]/I` as a polynomial ring equivariantly
(`exists_isPres_vanishing`, the argument of `TSProof.exists_isPres`). The `K`-polynomial of a
presented quotient is `∏ (1 - e^v)` over a sub-multiset `N` of the coordinate weights
(`kPoly_eq_altSumM_of_isPres`): the classes give `∏_{τ} v · [I] = ∏_{σ} v`, and the factors are
linear forms with total-degree coordinate `1`, which are primes of `ℚ[ε₁, ε₂, σ]`, pairwise
non-associate unless equal (`le_of_prod_lin_dvd`).

**Statements.**
* `onUnion_of_smoothAtDim`: `SmoothAtDim T d` implies `I_T ∈ 𝔏`.
* `linearCone_of_smoothAtDim`: under `SmoothAtDim`, `𝒦(TC_T) = ∏_{v ∈ N} (1 - e^v)` and
  `[TC_T] = ∏_{v ∈ N} v` for a sub-multiset `N` of the chart weights `wT'`.
* `tangentSpace_linear`: the same for the tangent space `V_T` of the chart, with no hypothesis.
* `degEval_classTC`, `degEval_classTS`: at `ε₁ = ε₂ = 0`, `σ = 1` both classes are `1` (report §2,
  step 2: "a linear subspace has class 1 at ε₁ = ε₂ = 0, σ = 1").
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

namespace LinCone

open Window.AidealAux

/-! ## The torus preserves the union correspondence -/

section Torus

/-- The value at `τ` of the character of the weight of `x` or `y`. -/
def tT (τ : TBasis → ℂˣ) (d : Dir) : ℂˣ := chiU (dirWt d) τ

/-- The value at `τ` of the character of the weight `j ε₁ + i ε₂` of the cell `(i, j)`. -/
def eT {ρ : YoungDiagram} (τ : TBasis → ℂˣ) (c : Cell ρ) : ℂˣ := chiU (cellWt c.1) τ

/-- At `τ · z` the matrix of `d` in the chart of `ρ` is `t_d E⁻¹ (mulMat z d) E`, with `E` the
diagonal matrix of the characters of the cells. -/
theorem mulMat_torusAct (ρ : YoungDiagram) (τ : TBasis → ℂˣ) (z : ChartVar ρ → ℂ) (d : Dir) :
    mulMat ρ (torusAct (chartWt ρ) τ z) d = (tT τ d : ℂ) •
      (Matrix.diagonal (fun b => (eT τ b : ℂ)⁻¹) * mulMat ρ z d *
        Matrix.diagonal (fun c => (eT τ c : ℂ))) := by
  ext b c
  have hb := Units.ne_zero (eT τ b)
  have hc := Units.ne_zero (eT τ c)
  have ht := Units.ne_zero (tT τ d)
  simp only [Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
  unfold mulMat
  by_cases h1 : step d c.1 ∉ ρ.cells
  · rw [dif_pos h1, dif_pos h1]
    have hw : chiU (chartWt ρ ⟨(d, b, c), h1⟩) τ = tT τ d * eT τ c * (eT τ b)⁻¹ := by
      simp only [chartWt, chiU_sub, chiU_add, tT, eT]
    show (chiU (chartWt ρ ⟨(d, b, c), h1⟩) τ : ℂ) * z ⟨(d, b, c), h1⟩ = _
    rw [hw]
    push_cast
    field_simp
  · rw [dif_neg h1, dif_neg h1]
    by_cases h2 : b.1 = step d c.1
    · have he : (eT τ b : ℂ) = eT τ c * tT τ d := by
        unfold eT tT
        rw [h2, UnionCorr.cellWt_step, chiU_add, Units.val_mul, mul_comm]
      rw [if_pos h2, he]
      field_simp
    · rw [if_neg h2]
      simp

/-- The torus maps chart points of `U_ρ` to chart points. -/
theorem isChartPoint_torusAct (ρ : YoungDiagram) (τ : TBasis → ℂˣ) {z : ChartVar ρ → ℂ}
    (h : IsChartPoint ρ z) : IsChartPoint ρ (torusAct (chartWt ρ) τ z) := by
  unfold IsChartPoint at h ⊢
  rw [mulMat_torusAct, mulMat_torusAct]
  exact conj_comm (diag_mul_inv (eT τ)) _ _ h

/-- The substitutions `x ↦ t_x x`, `y ↦ t_y y` and `x ↦ t_x⁻¹ x`, `y ↦ t_y⁻¹ y` are inverse. -/
theorem scaleP_tT_inv (τ : TBasis → ℂˣ) :
    Function.LeftInverse (scaleP ![(tT τ .x : ℂ), tT τ .y])
      (scaleP ![(tT τ .x : ℂ)⁻¹, (tT τ .y : ℂ)⁻¹]) := by
  have ht1 : (tT τ .x : ℂ) ≠ 0 := Units.ne_zero _
  have ht2 : (tT τ .y : ℂ) ≠ 0 := Units.ne_zero _
  exact scaleP_scaleP _ _ (by intro i; fin_cases i <;> simp [ht1, ht2])

/-- The substitutions `x ↦ t_x⁻¹ x`, `y ↦ t_y⁻¹ y` and `x ↦ t_x x`, `y ↦ t_y y` are inverse. -/
theorem scaleP_inv_tT (τ : TBasis → ℂˣ) :
    Function.LeftInverse (scaleP ![(tT τ .x : ℂ)⁻¹, (tT τ .y : ℂ)⁻¹])
      (scaleP ![(tT τ .x : ℂ), tT τ .y]) := by
  have ht1 : (tT τ .x : ℂ) ≠ 0 := Units.ne_zero _
  have ht2 : (tT τ .y : ℂ) ≠ 0 := Units.ne_zero _
  exact scaleP_scaleP _ _ (by intro i; fin_cases i <;> simp [ht1, ht2])

/-- The ideal of the point `τ · z` of `U_ρ` is the image of the ideal of `z` under
`x ↦ t_x⁻¹ x`, `y ↦ t_y⁻¹ y`. -/
theorem pointIdeal_torusAct (ρ : YoungDiagram) (τ : TBasis → ℂˣ) (z : ChartVar ρ → ℂ) :
    pointIdeal ρ (torusAct (chartWt ρ) τ z) =
      Ideal.map (scaleP ![(tT τ .x : ℂ)⁻¹, (tT τ .y : ℂ)⁻¹]) (pointIdeal ρ z) := by
  have hPQ := diag_inv_mul (eT (ρ := ρ) τ)
  have hQP := diag_mul_inv (eT (ρ := ρ) τ)
  unfold pointIdeal
  rw [mulMat_torusAct, mulMat_torusAct, conj_evalPair_set hPQ hQP,
    ← Set.image_eq_preimage_of_inverse (scaleP_tT_inv τ) (scaleP_inv_tT τ), ← Ideal.map_span]

/-- The image of an intersection of ideals under an automorphism is the intersection of the
images. -/
theorem map_inf_of_inverse (φ ψ : Plane →ₐ[ℂ] Plane) (h1 : Function.LeftInverse φ ψ)
    (h2 : Function.LeftInverse ψ φ) (I J : Ideal Plane) :
    Ideal.map φ (I ⊓ J) = Ideal.map φ I ⊓ Ideal.map φ J := by
  let e : Plane ≃+* Plane := RingEquiv.ofRingHom (φ : Plane →+* Plane) (ψ : Plane →+* Plane)
    (RingHom.ext fun f => h1 f) (RingHom.ext fun f => h2 f)
  have he : ∀ K : Ideal Plane, Ideal.map φ K = Ideal.comap e.symm K :=
    fun K => (Ideal.map_comap_of_equiv (I := K) e :)
  rw [he, he, he, Ideal.comap_inf]

/-- The torus `𝕋`, acting on the chart of `H_{|μ|} × H_{|ν|} × H_{|λ|}` with the weights `wT`,
maps `unionSet` into itself. -/
theorem unionSet_torusAct {μ ν lam : YoungDiagram} (τ : TBasis → ℂˣ) {z : TVar μ ν lam → ℂ}
    (hz : z ∈ unionSet μ ν lam) : torusAct (wT μ ν lam) τ z ∈ unionSet μ ν lam := by
  obtain ⟨h1, h2, h3, hsup, hinf⟩ := hz
  have e1 : comp1 (torusAct (wT μ ν lam) τ z) = torusAct (chartWt μ) τ (comp1 z) := rfl
  have e2 : comp2 (torusAct (wT μ ν lam) τ z) = torusAct (chartWt ν) τ (comp2 z) := rfl
  have e3 : comp3 (torusAct (wT μ ν lam) τ z) = torusAct (chartWt lam) τ (comp3 z) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]
    exact isChartPoint_torusAct μ τ h1
  · rw [e2]
    exact isChartPoint_torusAct ν τ h2
  · rw [e3]
    exact isChartPoint_torusAct lam τ h3
  · rw [e1, e2, pointIdeal_torusAct, pointIdeal_torusAct, ← Ideal.map_sup, hsup, Ideal.map_top]
  · rw [e1, e2, e3, pointIdeal_torusAct, pointIdeal_torusAct, pointIdeal_torusAct, hinf,
      map_inf_of_inverse _ _ (scaleP_inv_tT τ) (scaleP_tT_inv τ)]

/-- **The ideal of `𝔏` in the chart at `I_T` is homogeneous for `𝕋`**: it is the vanishing ideal
of a set stable under the torus. -/
theorem unionIdeal_homogeneous (μ ν lam : YoungDiagram) :
    IsHomogeneousIdeal (wT μ ν lam) (unionIdeal μ ν lam) :=
  vanishingIdeal_isHomogeneous _ _ fun τ _ hz => unionSet_torusAct τ hz

/-- **The tangent cone ideal of `𝔏` at `I_T` is homogeneous for `𝕋` and the total degree.** -/
theorem tc_homogeneous (μ ν lam : YoungDiagram) :
    IsHomogeneousIdeal (wT' μ ν lam) (tangentConeIdeal (unionIdeal μ ν lam)) :=
  StairTC.isHomogeneousIdeal_tangentConeIdeal TBasis.deg (wT μ ν lam) (wT_deg μ ν lam) _
    (unionIdeal_homogeneous μ ν lam)

end Torus

/-! ## Ideals of linear subspaces -/

section Linear

/-- A monomial of total degree `1` is a coordinate. -/
theorem exists_eq_single_of_degree_eq_one {τ : Type*} {d : τ →₀ ℕ} (h : d.degree = 1) :
    ∃ k, d = Finsupp.single k 1 := by
  classical
  have hc : Multiset.card (Finsupp.toMultiset d) = 1 := by
    rw [Finsupp.card_toMultiset]
    exact h
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 hc
  exact ⟨a, by rw [Finsupp.toMultiset_eq_iff.1 ha, Multiset.toFinsupp_singleton]⟩

/-- A polynomial homogeneous of degree `1` is the linear form of its coefficients. -/
theorem eq_sum_of_isHomogeneous_one {τ : Type*} [Fintype τ] [DecidableEq τ]
    {g : MvPolynomial τ ℂ} (h : g.IsHomogeneous 1) :
    g = ∑ k, C (coeff (Finsupp.single k 1) g) * X k := by
  ext d
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_X]
  by_cases hd : ∃ k, Finsupp.single k 1 = d
  · obtain ⟨k, rfl⟩ := hd
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      rw [if_neg, mul_zero]
      intro hbk
      exact hb (Finsupp.single_left_injective one_ne_zero hbk)
    · simp
  · push Not at hd
    simp only [hd, if_false, mul_zero, Finset.sum_const_zero]
    by_contra hc
    obtain ⟨k, hk⟩ := exists_eq_single_of_degree_eq_one
      (by_contra fun hne => hc (h.coeff_eq_zero hne))
    exact hd k hk.symm

/-- The linear map `t ↦ (Σ_k (coefficient of X k in g v) t_k)_v` of a family of linear forms. -/
def linMapOf {σ τ : Type*} [Fintype τ] (g : σ → MvPolynomial τ ℂ) : (τ → ℂ) →ₗ[ℂ] (σ → ℂ) :=
  LinearMap.pi fun v => ∑ k, coeff (Finsupp.single k 1) (g v) • LinearMap.proj k

/-- The coordinate `v` of `linMapOf g` at the `k`-th basis vector is the coefficient of `X k` in
`g v`. -/
theorem linMapOf_single {σ τ : Type*} [Fintype τ] [DecidableEq τ] (g : σ → MvPolynomial τ ℂ)
    (k : τ) (v : σ) : linMapOf g (Pi.single k 1) v = coeff (Finsupp.single k 1) (g v) := by
  simp [linMapOf, LinearMap.pi_apply, Pi.single_apply]

/-- **A linear isomorphism onto a polynomial ring.** If `ℂ[σ]/I ≅ ℂ[τ]` by an isomorphism sending
each coordinate to the class of a linear form, then `I` is the ideal of the polynomials vanishing
on the image of a linear map `ℂ^τ → ℂ^σ`. -/
theorem exists_linMap_of_linearIso {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] {I : Ideal (MvPolynomial σ ℂ)}
    (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ (⊥ : Ideal (MvPolynomial τ ℂ))))
    (he : IsLinearIso e) :
    ∃ A : (τ → ℂ) →ₗ[ℂ] (σ → ℂ), ∀ f, f ∈ I ↔ ∀ z ∈ LinearMap.range A, eval z f = 0 := by
  choose g hg1 hg2 using he
  set A := linMapOf g with hAdef
  have hpull : ∀ v, Window.pullLin A (X v) = g v := by
    intro v
    rw [Window.pullLin, aeval_X]
    simp only [hAdef, linMapOf_single]
    exact (eq_sum_of_isHomogeneous_one (hg1 v)).symm
  have key : ∀ f, e (Ideal.Quotient.mk I f) =
      Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial τ ℂ)) (Window.pullLin A f) := by
    have h : (e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ I)) =
        (Ideal.Quotient.mkₐ ℂ (⊥ : Ideal (MvPolynomial τ ℂ))).comp (Window.pullLin A) := by
      apply MvPolynomial.algHom_ext
      intro v
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      exact (hg2 v).trans (by rw [hpull])
    intro f
    exact AlgHom.congr_fun h f
  refine ⟨A, fun f => ?_⟩
  have h1 : f ∈ I ↔ Window.pullLin A f = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← map_eq_zero_iff e e.injective, key,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]
  rw [h1]
  constructor
  · rintro h0 _ ⟨t, rfl⟩
    rw [← WGA.Cor44.eval_pullLin, h0, map_zero]
  · intro h0
    apply MvPolynomial.funext
    intro t
    rw [WGA.Cor44.eval_pullLin, map_zero]
    exact h0 _ ⟨t, rfl⟩

/-- The component of weight `γ` (refined by the total degree `1`) of the linear form of `φ`,
evaluated at `x`, is `φ` of the component of weight `γ` of `x`. -/
theorem eval_component_lp {σ : Type*} [Fintype σ] [DecidableEq σ] (w₀ : σ → TBasis →₀ ℤ)
    (φ : (σ → ℂ) →ₗ[ℂ] ℂ) (γ : TBasis →₀ ℤ) (x : σ → ℂ) :
    eval x (weightedHomogeneousComponent (refineW TBasis.deg w₀)
      (γ + Finsupp.single TBasis.deg 1) (WGA.Cor44.lp φ)) = φ (WGA.wtProj w₀ γ x) := by
  have hc : ∀ v, weightedHomogeneousComponent (refineW TBasis.deg w₀)
      (γ + Finsupp.single TBasis.deg 1) (C (φ (Pi.single v 1)) * X v) =
        if w₀ v = γ then C (φ (Pi.single v 1)) * X v else 0 := by
    intro v
    have hv : IsWeightedHomogeneous (refineW TBasis.deg w₀) (C (φ (Pi.single v 1)) * X v)
        (refineW TBasis.deg w₀ v) := by
      have h := (isWeightedHomogeneous_C (refineW TBasis.deg w₀) (φ (Pi.single v 1))).mul
        (isWeightedHomogeneous_X ℂ (refineW TBasis.deg w₀) v)
      rwa [zero_add] at h
    by_cases h : w₀ v = γ
    · rw [if_pos h]
      apply IsWeightedHomogeneous.weightedHomogeneousComponent_same
      convert hv using 1
      simp [refineW, h]
    · rw [if_neg h]
      apply IsWeightedHomogeneous.weightedHomogeneousComponent_ne _ hv
      intro h'
      apply h
      simpa [refineW] using h'.symm
  rw [← WGA.Cor44.eval_lp φ (WGA.wtProj w₀ γ x), WGA.Cor44.lp, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hc v]
  by_cases h : w₀ v = γ
  · simp [WGA.wtProj, h]
  · simp [WGA.wtProj, h]

/-- **The zero set of a homogeneous ideal of a linear subspace is homogeneous.** If `I` is
homogeneous for `w₀` refined by the total degree and `I` is the ideal of the polynomials vanishing
on the subspace `V`, then `V` is homogeneous for `w₀`. The proof uses the double annihilator of
`V` and the components of the linear forms vanishing on `V`. -/
theorem isWtHom_of_vanishing {σ : Type*} [Fintype σ] [DecidableEq σ] (w₀ : σ → TBasis →₀ ℤ)
    (V : Submodule ℂ (σ → ℂ)) (I : Ideal (MvPolynomial σ ℂ))
    (hI : IsHomogeneousIdeal (refineW TBasis.deg w₀) I)
    (hV : ∀ f, f ∈ I ↔ ∀ z ∈ V, eval z f = 0) : WGA.IsWtHom w₀ V := by
  intro γ x hx
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := V), Submodule.mem_dualCoannihilator]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  have h1 : WGA.Cor44.lp φ ∈ I := (hV _).2 fun z hz => by
    rw [WGA.Cor44.eval_lp]
    exact hφ z hz
  have h2 := (hV _).1 (hI _ h1 (γ + Finsupp.single TBasis.deg 1)) x hx
  rwa [eval_component_lp] at h2

/-- **The coordinate ring of a homogeneous subspace**, for every ideal with that zero set. For a
subspace `V` homogeneous for the weights `wt` and the ideal `I` of the polynomials vanishing on
`V`, `ℂ[ι]/I` is presented as a polynomial ring in `dim V` variables whose weights `L k` are
weights of coordinates. This is `TSProof.exists_isPres`, with `I` in place of `linIdeal V` and
with the conclusion on the weights instead of the character. -/
theorem exists_isPres_vanishing {ι : Type} [Fintype ι] [DecidableEq ι] (wt : ι → TBasis →₀ ℤ)
    (V : Submodule ℂ (ι → ℂ)) (hV : WGA.IsWtHom wt V) (I : Ideal (MvPolynomial ι ℂ))
    (hI : ∀ f, f ∈ I ↔ ∀ z ∈ V, eval z f = 0) :
    ∃ (N : ℕ) (L : Fin N → TBasis →₀ ℤ) (Φ : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial (Fin N) ℂ)
      (Ψ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial ι ℂ),
      TSProof.IsPres (refineW TBasis.deg wt) (refineW TBasis.deg L) I Φ Ψ ∧
        ∀ k, L k ∈ Finset.univ.image wt := by
  obtain ⟨N, hN⟩ : ∃ N, Module.finrank ℂ V = N := ⟨_, rfl⟩
  obtain ⟨b, L, hbV, hbw, hLim, hli, hspan, -⟩ := WGA.Cor44.exists_wtBasis wt V hV N hN
  let B : (Fin N → ℂ) →ₗ[ℂ] (ι → ℂ) := Fintype.linearCombination ℂ b
  have hB : ∀ t, B t = ∑ k, t k • b k := fun t => Fintype.linearCombination_apply ℂ b t
  have hBV : ∀ t, B t ∈ V := fun t => by
    rw [hB]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hbV k)
  have hker : LinearMap.ker B = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro t ht
    exact hli t (by rw [← hB]; exact ht)
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective B hker
  have hψB : ∀ t, ψ (B t) = t := fun t => by
    have := LinearMap.congr_fun hψ t
    simpa using this
  let ℓ : Fin N → MvPolynomial ι ℂ := fun k =>
    ∑ v, C (ψ (fun j => if v = j then 1 else 0) k) * X v
  let Φ : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial (Fin N) ℂ := aeval fun v => ∑ k, C (b k v) * X k
  let Ψ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial ι ℂ := aeval ℓ
  have hℓ : ∀ k z, eval z (ℓ k) = ψ z k := by
    intro k z
    rw [LinearMap.pi_apply_eq_sum_univ ψ z]
    simp only [ℓ, map_sum, map_mul, eval_C, eval_X, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  have hΦev : ∀ t f, eval t (Φ f) = eval (B t) f := by
    intro t f
    have h : (eval t).comp (Φ : MvPolynomial ι ℂ →+* MvPolynomial (Fin N) ℂ) = eval (B t) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [Φ]
      · intro v
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom, Φ, aeval_X,
          map_sum, map_mul, eval_C, eval_X, hB, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    exact RingHom.congr_fun h f
  have hΨev : ∀ z g, eval z (Ψ g) = eval (ψ z) g := by
    intro z g
    have h : (eval z).comp (Ψ : MvPolynomial (Fin N) ℂ →+* MvPolynomial ι ℂ) = eval (ψ z) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [Ψ]
      · intro k
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom, Ψ, aeval_X,
          eval_X, hℓ]
    exact RingHom.congr_fun h g
  refine ⟨N, L, Φ, Ψ, ⟨?_, ?_, ?_, ?_⟩, hLim⟩
  · -- `Φ` sends a coordinate to a polynomial of the same weight
    intro v
    show IsWeightedHomogeneous _ (aeval _ (X v)) _
    rw [aeval_X]
    refine IsWeightedHomogeneous.sum _ _ _ fun k _ => ?_
    by_cases h0 : b k v = 0
    · rw [h0, C_0, zero_mul]
      exact isWeightedHomogeneous_zero _ _ _
    · have hw : wt v = L k := by
        by_contra hne
        exact h0 (hbw k v hne)
      have h := (isWeightedHomogeneous_C (refineW TBasis.deg L) (b k v)).mul
        (isWeightedHomogeneous_X ℂ (refineW TBasis.deg L) k)
      rw [zero_add] at h
      convert h using 1
      simp [refineW, hw]
  · -- `Φ` vanishes on `I`, since `B t ∈ V`
    intro f hf
    apply MvPolynomial.funext
    intro t
    rw [hΦev, map_zero]
    exact (hI f).1 hf _ (hBV t)
  · -- `Φ (Ψ t_k) = t_k`
    intro k
    apply MvPolynomial.funext
    intro t
    rw [hΦev]
    show eval (B t) (aeval ℓ (X k)) = _
    rw [aeval_X, hℓ, hψB, eval_X]
  · -- `z_v - Ψ (Φ z_v)` vanishes on `V`
    intro v
    rw [hI]
    intro z hz
    obtain ⟨c, rfl⟩ := hspan z hz
    rw [map_sub, eval_X, hΨev, hΦev, eval_X]
    have h : ψ (∑ k, c k • b k) = c := by
      rw [← hB]
      exact hψB c
    rw [h, hB, sub_self]

/-- **An equivariant presentation of a linear cone.** If `I` is homogeneous for `w₀` refined by the
total degree and `ℂ[σ]/I ≅ ℂ[τ]` by an isomorphism sending each coordinate to the class of a linear
form, then `ℂ[σ]/I` has an equivariant presentation as a polynomial ring whose variables have
weights of coordinates, refined by the total degree `1`. -/
theorem exists_isPres_of_linearIso {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] (w₀ : σ → TBasis →₀ ℤ) {I : Ideal (MvPolynomial σ ℂ)}
    (hI : IsHomogeneousIdeal (refineW TBasis.deg w₀) I)
    (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ (⊥ : Ideal (MvPolynomial τ ℂ))))
    (he : IsLinearIso e) :
    ∃ (N : ℕ) (L : Fin N → TBasis →₀ ℤ) (Φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial (Fin N) ℂ)
      (Ψ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial σ ℂ),
      TSProof.IsPres (refineW TBasis.deg w₀) (refineW TBasis.deg L) I Φ Ψ ∧
        ∀ k, L k ∈ Finset.univ.image w₀ := by
  obtain ⟨A, hA⟩ := exists_linMap_of_linearIso e he
  exact exists_isPres_vanishing w₀ _ (isWtHom_of_vanishing w₀ _ I hI hA) I hA

end Linear

/-! ## Products of linear forms with total-degree coordinate `1` -/

section Factor

/-- A weight with total-degree coordinate `1` is not `0`. -/
theorem ne_zero_of_deg {v : TBasis →₀ ℤ} (h : v TBasis.deg = 1) : v ≠ 0 := by
  intro h0
  rw [h0] at h
  simp at h

/-- Two linear forms with total-degree coordinate `1`, one dividing the other, are equal. -/
theorem eq_of_lin_dvd {a b : TBasis →₀ ℤ} (ha : a TBasis.deg = 1) (hb : b TBasis.deg = 1)
    (h : lin a ∣ lin b) : a = b := by
  have ha0 : lin a ≠ 0 := Identification.lin_ne_zero (ne_zero_of_deg ha)
  have hb0 : lin b ≠ 0 := Identification.lin_ne_zero (ne_zero_of_deg hb)
  by_contra hne
  refine JackPoly.not_dvd_of_forall_ne_C_mul (JackPoly.lin_isHomogeneous a)
    (JackPoly.lin_isHomogeneous b) ha0 hb0 (fun c hc => ?_) h
  have h1 := congrArg (coeff (Finsupp.single TBasis.deg 1)) hc
  rw [coeff_C_mul, JackPoly.coeff_lin, JackPoly.coeff_lin, ha, hb] at h1
  have hc1 : c = 1 := by
    push_cast at h1
    linarith
  rw [hc1, C_1, one_mul] at hc
  apply hne
  ext i
  have h2 := congrArg (coeff (Finsupp.single i 1)) hc
  rw [JackPoly.coeff_lin, JackPoly.coeff_lin] at h2
  exact_mod_cast h2.symm

/-- **Unique factorization for products of linear forms.** If the weights of `M₁` and `M₂` have
total-degree coordinate `1` and `∏_{M₁} v` divides `∏_{M₂} v` in `ℚ[ε₁, ε₂, σ]`, then
`M₁ ≤ M₂`. -/
theorem le_of_prod_lin_dvd : ∀ {M₁ M₂ : Multiset (TBasis →₀ ℤ)},
    (∀ v ∈ M₁, v TBasis.deg = 1) → (∀ v ∈ M₂, v TBasis.deg = 1) →
      (M₁.map lin).prod ∣ (M₂.map lin).prod → M₁ ≤ M₂ := by
  intro M₁
  induction M₁ using Multiset.induction_on with
  | empty => intro M₂ _ _ _; exact Multiset.zero_le _
  | cons a M₁ ih =>
    intro M₂ h₁ h₂ h
    have ha := h₁ a (Multiset.mem_cons_self a M₁)
    have ha0 : lin a ≠ 0 := Identification.lin_ne_zero (ne_zero_of_deg ha)
    rw [Multiset.map_cons, Multiset.prod_cons] at h
    have hpa : Prime (lin a) :=
      JackPoly.prime_of_isHomogeneous_one (JackPoly.lin_isHomogeneous a) ha0
    obtain ⟨b, hbM, hab⟩ := hpa.exists_mem_multiset_map_dvd (dvd_trans (dvd_mul_right _ _) h)
    have hba : a = b := eq_of_lin_dvd ha (h₂ b hbM) hab
    subst hba
    rw [← Multiset.cons_erase hbM, Multiset.map_cons, Multiset.prod_cons] at h
    have h' := (mul_dvd_mul_iff_left ha0).1 h
    rw [← Multiset.cons_erase hbM]
    exact Multiset.cons_le_cons a (ih (fun v hv => h₁ v (Multiset.mem_cons_of_mem hv))
      (fun v hv => h₂ v (Multiset.mem_of_mem_erase hv)) h')

/-- Two multisets of weights with total-degree coordinate `1` and the same product of linear forms
are equal. -/
theorem eq_of_prod_lin_eq {M₁ M₂ : Multiset (TBasis →₀ ℤ)} (h₁ : ∀ v ∈ M₁, v TBasis.deg = 1)
    (h₂ : ∀ v ∈ M₂, v TBasis.deg = 1) (h : (M₁.map lin).prod = (M₂.map lin).prod) : M₁ = M₂ :=
  le_antisymm (le_of_prod_lin_dvd h₁ h₂ (h ▸ dvd_refl _))
    (le_of_prod_lin_dvd h₂ h₁ (h ▸ dvd_refl _))

end Factor

/-! ## The `K`-polynomial of a presented quotient -/

section KPoly

open StairTC

/-- **The `K`-polynomial of a quotient presented as a polynomial ring.** Let `I` be homogeneous for
weights `w` with total-degree coordinate `1`, and let `ℂ[σ]/I` be presented as the polynomial ring
`ℂ[τ]` with weights `wτ` of total-degree coordinate `1`. Then
`𝒦(ℂ[σ]/I) = ∏_{v ∈ N} (1 - e^v)` for a sub-multiset `N` of the weights `w`. -/
theorem kPoly_eq_altSumM_of_isPres {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] {w : σ → TBasis →₀ ℤ} {wτ : τ → TBasis →₀ ℤ}
    (hw : ∀ v, w v TBasis.deg = 1) (hwτ : ∀ k, wτ k TBasis.deg = 1)
    {I : Ideal (MvPolynomial σ ℂ)} (hI : IsHomogeneousIdeal w I)
    {Φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ} {Ψ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ}
    (hP : TSProof.IsPres w wτ I Φ Ψ) :
    ∃ N : Multiset (TBasis →₀ ℤ), N ≤ (Finset.univ : Finset σ).val.map w ∧
      kPoly w I = altSumM N delta0 := by
  have hdσ : ∀ v ∈ (Finset.univ : Finset σ).val.map w, v TBasis.deg = 1 := by
    intro v hv
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hv
    exact hw x
  have hdτ : ∀ v ∈ (Finset.univ : Finset τ).val.map wτ, v TBasis.deg = 1 := by
    intro v hv
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hv
    exact hwτ x
  have hh := TSProof.hilb_eq_of_isPres (fun v => ne_zero_of_deg (hw v))
    (fun k => ne_zero_of_deg (hwτ k)) hP
  have hk : kPoly w I =
      altSumM ((Finset.univ : Finset σ).val.map w) (fun γ => (hilb wτ ⊥ γ : ℤ)) := by
    rw [kPoly_eq_altSum, altSum_eq_altSumM, hh]
  have hbot : altSumM ((Finset.univ : Finset τ).val.map wτ) (fun γ => (hilb wτ ⊥ γ : ℤ)) =
      delta0 := by
    rw [← altSum_eq_altSumM, ← kPoly_eq_altSum]
    funext γ
    rw [FreeAux.kPoly_bot wτ (isPositive_of_deg wτ hwτ) γ]
    simp only [delta0]
    congr
  generalize (Finset.univ : Finset σ).val.map w = Mσ at hdσ hk ⊢
  generalize (Finset.univ : Finset τ).val.map wτ = Mτ at hdτ hbot
  generalize (fun γ => (hilb wτ ⊥ γ : ℤ)) = H at hk hbot
  have hrel : altSumM Mτ (kPoly w I) = altSumM Mσ delta0 := by
    rw [hk, ← altSumM_add, add_comm, altSumM_add, hbot]
  have hfin : (Function.support (kPoly w I)).Finite :=
    kPoly_support_finite w (isPositive_of_deg w hw) I hI
  have hcl := congrArg mdegF hrel
  rw [mdegF_altSumM _ (fun v hv => ne_zero_of_deg (hdτ v hv)) _ hfin,
    mdegF_altSumM _ (fun v hv => ne_zero_of_deg (hdσ v hv)) _ delta0_support_finite,
    mdegF_delta0, mul_one] at hcl
  have hle : Mτ ≤ Mσ := le_of_prod_lin_dvd hdτ hdσ ⟨_, hcl.symm⟩
  refine ⟨Mσ - Mτ, Multiset.sub_le_self _ _, ?_⟩
  rw [hk]
  conv_lhs => rw [← tsub_add_cancel_of_le hle]
  rw [altSumM_add, hbot]

/-- Under the conclusion of `kPoly_eq_altSumM_of_isPres`, the multidegree is `∏_{v ∈ N} v`. -/
theorem mdeg_eq_prod {σ : Type*} [Fintype σ] [DecidableEq σ] {w : σ → TBasis →₀ ℤ}
    {I : Ideal (MvPolynomial σ ℂ)} {N : Multiset (TBasis →₀ ℤ)} (hN : ∀ v ∈ N, v ≠ 0)
    (hk : kPoly w I = altSumM N delta0) : mdeg w I = (N.map lin).prod := by
  rw [mdeg_eq_mdegF, hk, mdegF_altSumM _ hN _ delta0_support_finite, mdegF_delta0, mul_one]

end KPoly

/-! ## Smooth points -/

section Smooth

open KTT

/-- `lowForm f` is the constant term of `f` when it is not `0`. -/
theorem lowForm_of_constantCoeff_ne_zero {σ : Type*} {f : MvPolynomial σ ℂ}
    (h : constantCoeff f ≠ 0) : lowForm f = C (constantCoeff f) := by
  have h0 : (0 : σ →₀ ℕ) ∈ f.support := by
    rw [mem_support_iff]
    rwa [constantCoeff_eq] at h
  have hdeg : lowDeg f = 0 := by
    have hne : f.support.Nonempty := ⟨0, h0⟩
    rw [lowDeg, dif_pos hne]
    apply Nat.eq_zero_of_le_zero
    have := Finset.min'_le (f.support.image Finsupp.degree) 0
      (Finset.mem_image_of_mem _ h0)
    simpa using this
  rw [lowForm, hdeg, homogeneousComponent_zero, constantCoeff_eq]

/-- **A smooth point lies on `𝔏`** (report §2, step 1: smoothness "contains `I_T ∈ 𝔏`"). If
`I_T ∉ 𝔏`, some element of the ideal of `𝔏` in the chart has a nonzero constant term, so the
tangent cone ideal contains a unit and its quotient is `0`, which is not a polynomial ring. -/
theorem onUnion_of_smoothAtDim {T : Triple} {d : ℕ} (h : SmoothAtDim T d) : T.OnU := by
  obtain ⟨e, -⟩ := h
  intro f hf
  by_contra hc
  have hmem : C (constantCoeff f) ∈ T.tc := by
    rw [← lowForm_of_constantCoeff_ne_zero hc]
    exact Ideal.subset_span ⟨f, hf, rfl⟩
  have htop : T.tc = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ hmem ((isUnit_iff_ne_zero.2 hc).map C)
  have h1 : Ideal.Quotient.mk T.tc (1 : MvPolynomial T.V ℂ) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, htop]
    exact Submodule.mem_top
  rw [map_one] at h1
  have h2 := congrArg e h1
  rw [map_one, map_zero] at h2
  have h3 : Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (Fin d) ℂ)) (1 : MvPolynomial (Fin d) ℂ) =
      0 := by
    rw [map_one]
    exact h2
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot] at h3
  exact one_ne_zero h3

/-- `wT'` is `wT` refined by the total degree. -/
theorem wT'_eq_refineW (μ ν lam : YoungDiagram) :
    wT' μ ν lam = refineW TBasis.deg (wT μ ν lam) := rfl

/-- **The tangent cone at a smooth point is a linear space** (report §2, step 1). If
`SmoothAtDim (μ, ν, λ) d`, there is a sub-multiset `N` of the chart weights `wT'` with
`𝒦(TC_T) = ∏_{v ∈ N} (1 - e^v)` and `[TC_T] = ∏_{v ∈ N} v` in the chart space, and every `v ∈ N`
has total-degree coordinate `1`. The proof uses no `sorry`. -/
theorem linearCone_of_smoothAtDim {μ ν lam : YoungDiagram} {d : ℕ}
    (h : SmoothAtDim (μ, ν, lam) d) :
    ∃ N : Multiset (TBasis →₀ ℤ),
      N ≤ (Finset.univ : Finset (TVar μ ν lam)).val.map (wT' μ ν lam) ∧
      kTC μ ν lam = altSumM N delta0 ∧ classTC μ ν lam = (N.map lin).prod ∧
      ∀ v ∈ N, v TBasis.deg = 1 := by
  obtain ⟨e, he⟩ := h
  have hI : IsHomogeneousIdeal (refineW TBasis.deg (wT μ ν lam))
      (tangentConeIdeal (unionIdeal μ ν lam)) := tc_homogeneous μ ν lam
  obtain ⟨n, L, Φ, Ψ, hP, hL⟩ := exists_isPres_of_linearIso (wT μ ν lam) hI e he
  have hLdeg : ∀ k, refineW TBasis.deg L k TBasis.deg = 1 := by
    refine refineW_deg L fun j => ?_
    obtain ⟨u, -, hu⟩ := Finset.mem_image.mp (hL j)
    rw [← hu]
    exact wT_deg μ ν lam u
  have hwdeg : ∀ v, refineW TBasis.deg (wT μ ν lam) v TBasis.deg = 1 :=
    refineW_deg _ (wT_deg μ ν lam)
  obtain ⟨N, hN, hk⟩ := kPoly_eq_altSumM_of_isPres hwdeg hLdeg hI hP
  have hNdeg : ∀ v ∈ N, v TBasis.deg = 1 := by
    intro v hv
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hN hv)
    exact hwdeg x
  refine ⟨N, hN, hk, ?_, hNdeg⟩
  exact mdeg_eq_prod (fun v hv => ne_zero_of_deg (hNdeg v hv)) hk

/-- **The tangent space of the chart is a linear space** (the same statement for `V_T`): there is
a sub-multiset `N` of the chart weights `wT'` with `𝒦(V_T) = ∏_{v ∈ N} (1 - e^v)` and
`[V_T] = ∏_{v ∈ N} v` in the chart space, and every `v ∈ N` has total-degree coordinate `1`. The
presentation is that of `TSProof.tangentSpaceKPoly_proved`. It reaches no `sorry`
(`#sorry_deps`, 9 December 2026): Fogarty's dimension bound (`WGA.dimLowerBound`) and Stacks tags
00KQ and 00NQ, which `WGA.initialChart` uses, are proved. -/
theorem tangentSpace_linear (μ ν lam : YoungDiagram) :
    ∃ N : Multiset (TBasis →₀ ℤ),
      N ≤ (Finset.univ : Finset (TVar μ ν lam)).val.map (wT' μ ν lam) ∧
      kTS μ ν lam = altSumM N delta0 ∧ classTS μ ν lam = (N.map lin).prod ∧
      ∀ v ∈ N, v TBasis.deg = 1 := by
  obtain ⟨N₁, L₁, Φ₁, Ψ₁, hP₁, hL₁⟩ := TSProof.exists_isPres_chart μ
  obtain ⟨N₂, L₂, Φ₂, Ψ₂, hP₂, hL₂⟩ := TSProof.exists_isPres_chart ν
  obtain ⟨N₃, L₃, Φ₃, Ψ₃, hP₃, hL₃⟩ := TSProof.exists_isPres_chart lam
  have hP := TSProof.isPres_sum hP₁ (TSProof.isPres_sum hP₂ hP₃)
  rw [← TSProof.tangentConeIdeal_chartIdealT] at hP
  have hwσ : Sum.elim (refineW TBasis.deg (chartWt μ))
      (Sum.elim (refineW TBasis.deg (chartWt ν)) (refineW TBasis.deg (chartWt lam))) =
        wT' μ ν lam := by
    funext v
    rcases v with v | v | v <;> rfl
  rw [hwσ] at hP
  have hLdeg : ∀ {ρ : YoungDiagram} {n : ℕ} {L : Fin n → TBasis →₀ ℤ},
      (Finset.univ : Finset (Fin n)).val.map L = tangentWts ρ → ∀ k, L k TBasis.deg = 0 := by
    intro ρ n L hL k
    exact tangentWts_deg ρ _ (hL ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ k))
  have hτdeg : ∀ k, Sum.elim (refineW TBasis.deg L₁)
      (Sum.elim (refineW TBasis.deg L₂) (refineW TBasis.deg L₃)) k TBasis.deg = 1 := by
    rintro (k | k | k)
    · exact refineW_deg L₁ (hLdeg hL₁) k
    · exact refineW_deg L₂ (hLdeg hL₂) k
    · exact refineW_deg L₃ (hLdeg hL₃) k
  have hσdeg : ∀ v, wT' μ ν lam v TBasis.deg = 1 := refineW_deg _ (wT_deg μ ν lam)
  have hI : IsHomogeneousIdeal (wT' μ ν lam) (tangentConeIdeal (chartIdealT μ ν lam)) :=
    StairTC.isHomogeneousIdeal_tangentConeIdeal _ _ (wT_deg _ _ _) _
      (chartIdealT_homogeneous _ _ _)
  obtain ⟨N, hN, hk⟩ := kPoly_eq_altSumM_of_isPres hσdeg hτdeg hI hP
  have hNdeg : ∀ v ∈ N, v TBasis.deg = 1 := by
    intro v hv
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hN hv)
    exact hσdeg x
  exact ⟨N, hN, hk, mdeg_eq_prod (fun v hv => ne_zero_of_deg (hNdeg v hv)) hk, hNdeg⟩

end Smooth

/-! ## The evaluation `ε₁ = ε₂ = 0`, `σ = 1` -/

section DegEval

/-- The algebra map `ε₁ ↦ 0`, `ε₂ ↦ 0`, `σ ↦ 1` from `ℚ[ε₁, ε₂, σ]` to `ℚ`, with `σ` the weight of
the total degree. -/
def degEval : MvPolynomial TBasis ℚ →ₐ[ℚ] ℚ :=
  aeval fun b => match b with
    | .e1 => 0
    | .e2 => 0
    | .deg => 1

/-- `degEval` of a linear form is its total-degree coordinate. -/
theorem degEval_lin (γ : TBasis →₀ ℤ) : degEval (lin γ) = γ TBasis.deg := by
  induction γ using Finsupp.induction_linear with
  | zero => simp [Moments.lin_zero]
  | add f g hf hg =>
    rw [JackPoly.lin_add, map_add, hf, hg, Finsupp.add_apply]
    push_cast
    ring
  | single b k =>
    have : lin (Finsupp.single b k) = C (k : ℚ) * X b := by
      simp [lin, Finsupp.sum_single_index]
    rw [this]
    rcases b <;> simp [degEval]

/-- A product of linear forms with total-degree coordinate `1` has `degEval` equal to `1`. -/
theorem degEval_prod_lin {N : Multiset (TBasis →₀ ℤ)} (hN : ∀ v ∈ N, v TBasis.deg = 1) :
    degEval (N.map lin).prod = 1 := by
  rw [map_multiset_prod, Multiset.map_map]
  apply Multiset.prod_eq_one
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hx
  simp only [Function.comp_apply, degEval_lin, hN v hv, Int.cast_one]

/-- **The class of the tangent cone at a smooth point is `1` at `ε₁ = ε₂ = 0`, `σ = 1`** (report
§2, step 2). -/
theorem degEval_classTC {μ ν lam : YoungDiagram} {d : ℕ} (h : KTT.SmoothAtDim (μ, ν, lam) d) :
    degEval (classTC μ ν lam) = 1 := by
  obtain ⟨N, -, -, hc, hN⟩ := linearCone_of_smoothAtDim h
  rw [hc, degEval_prod_lin hN]

/-- **The class of the tangent space `V_T` of the chart is `1` at `ε₁ = ε₂ = 0`, `σ = 1`.** -/
theorem degEval_classTS (μ ν lam : YoungDiagram) : degEval (classTS μ ν lam) = 1 := by
  obtain ⟨N, -, -, hc, hN⟩ := tangentSpace_linear μ ν lam
  rw [hc, degEval_prod_lin hN]

end DegEval

end LinCone

end

end UnionCorr
