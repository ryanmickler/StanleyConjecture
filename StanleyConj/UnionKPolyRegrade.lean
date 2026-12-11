import StanleyConj.GenTangentConeDefs

/-!
# Coarsening a grading, and the tangent cone of a positively graded ideal

For an ideal `I` of `ℂ[σ]` homogeneous for a grading `w` by `G →₀ ℤ`, this file compares the
`K`-polynomials of `I` for `w` and for a coarser grading `ρ ∘ w`, and shows that the tangent
cone ideal of `I` at the origin has the Hilbert function of `I`. It is used for the classes of
tangent cones in `UnionStaircaseTC.lean`, `WindowCor.lean` and `Hook21MacKAux.lean`.

**Sources.** `union_correspondence_note.tex` (version of 7 December 2026), proof of
Corollary 6.3 (iii). The rest is elementary commutative algebra.

* `isHomogeneousIdeal_comp`: an ideal homogeneous for `w` is homogeneous for `ρ ∘ w`.
* `kPoly_comp`: for positive gradings `w` and `ρ ∘ w` and an ideal homogeneous for `w`, the
  `K`-polynomial for `ρ ∘ w` is the image of the one for `w` (`kPush`).
* `tangentConeIdeal_eq_initIdeal`: for an ideal homogeneous for `w`, the tangent cone ideal is the
  initial ideal `initIdeal w 1 I` of `GeoInitial.lean` for the total degree.
* `isHomogeneousIdeal_tangentConeIdeal_self`, `hilb_tangentConeIdeal`: the tangent cone ideal is
  homogeneous for `w`, and for a positive grading it has the Hilbert function of `I` (each graded
  piece is finite-dimensional, `finrank_span_initForm`). This is the step "the associated graded
  ring has the same graded pieces" of `union_correspondence_note.tex`, proof of Cor. 6.3 (iii).

## Proofs

* The `w`-component of degree `γ` of the `ρ ∘ w`-component of degree `δ` of `f` is the
  `w`-component of `f` of degree `γ` if `ρ γ = δ`, and `0` otherwise
  (`component_component_comp_of_eq`, `component_component_comp_of_ne`).
* The `ρ ∘ w`-graded piece of degree `δ` is the span `winSub w {γ | ρ γ = δ}` of the monomials
  whose `w`-degree is sent to `δ` (`gradedPiece_comp`), so `KTheory.finrank_winSub_quot` gives
  `hilb (ρ ∘ w) I δ = Σ_{ρ γ = δ} hilb w I γ` (`hilb_comp`). The sum over the subsets `T` of the
  coordinates is exchanged with the sum over `γ`.
* For the weight `1` the initial form is the form of lowest degree (`initForm_one_eq_lowForm`).
  The form of lowest degree of `f ∈ I` is the sum of the components of total degree `lowDeg f` of
  the `w`-components of `f`, each of which is `0` or an initial form (`lowForm_mem_initIdeal`).
* The two bullets of the proof of `Geo.exists_degeneration` for a general weight `ω`
  (`isHomogeneousIdeal_initIdeal`, `hilb_initIdeal`).
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

namespace StairTC

variable {σ G G' : Type*} [Fintype σ] [DecidableEq σ]

/-! ## Coarsening the grading -/

omit [Fintype σ] [DecidableEq σ] in
/-- The weight of an exponent for `ρ ∘ w` is the image under `ρ` of its weight for `w`. -/
theorem weight_comp (w : σ → G →₀ ℤ) (ρ : (G →₀ ℤ) →+ (G' →₀ ℤ)) (d : σ →₀ ℕ) :
    Finsupp.weight (fun m => ρ (w m)) d = ρ (Finsupp.weight w d) := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, map_finsuppSum]
  simp only [map_nsmul]

omit [Fintype σ] [DecidableEq σ] in
/-- The `w`-component of degree `γ` of the `ρ ∘ w`-component of degree `δ` of `f` is the
`w`-component of `f` when `ρ γ = δ`. -/
theorem component_component_comp_of_eq (w : σ → G →₀ ℤ) (ρ : (G →₀ ℤ) →+ (G' →₀ ℤ))
    (f : MvPolynomial σ ℂ) (γ : G →₀ ℤ) (δ : G' →₀ ℤ) (h : ρ γ = δ) :
    weightedHomogeneousComponent w γ (weightedHomogeneousComponent (fun m => ρ (w m)) δ f) =
      weightedHomogeneousComponent w γ f := by
  classical
  ext d
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent,
    coeff_weightedHomogeneousComponent, weight_comp]
  by_cases hd : Finsupp.weight w d = γ
  · rw [if_pos hd, if_pos hd, if_pos (by rw [hd, h])]
  · rw [if_neg hd, if_neg hd]

omit [Fintype σ] [DecidableEq σ] in
/-- The `w`-component of degree `γ` of the `ρ ∘ w`-component of degree `δ` of `f` vanishes when
`ρ γ ≠ δ`. -/
theorem component_component_comp_of_ne (w : σ → G →₀ ℤ) (ρ : (G →₀ ℤ) →+ (G' →₀ ℤ))
    (f : MvPolynomial σ ℂ) (γ : G →₀ ℤ) (δ : G' →₀ ℤ) (h : ρ γ ≠ δ) :
    weightedHomogeneousComponent w γ (weightedHomogeneousComponent (fun m => ρ (w m)) δ f) = 0 := by
  classical
  ext d
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent, weight_comp,
    coeff_zero]
  by_cases hd : Finsupp.weight w d = γ
  · rw [if_pos hd, if_neg (by rw [hd]; exact h)]
  · rw [if_neg hd]

/-- An ideal of `ℂ[σ]` homogeneous for a grading `w` by `G →₀ ℤ` is homogeneous for the coarser
grading `ρ ∘ w`, for every additive homomorphism `ρ : (G →₀ ℤ) → (G' →₀ ℤ)`. -/
theorem isHomogeneousIdeal_comp (w : σ → G →₀ ℤ) (ρ : (G →₀ ℤ) →+ (G' →₀ ℤ))
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) :
    IsHomogeneousIdeal (fun m => ρ (w m)) I := by
  intro f hf δ
  apply KTheory.mem_of_components w (I.restrictScalars ℂ)
  intro γ
  by_cases h : ρ γ = δ
  · rw [component_component_comp_of_eq w ρ f γ δ h]
    exact hI f hf γ
  · rw [component_component_comp_of_ne w ρ f γ δ h]
    exact zero_mem _

omit [Fintype σ] [DecidableEq σ] in
/-- The `ρ ∘ w`-graded piece of degree `δ` is the span of the monomials whose `w`-degree is sent
to `δ` by `ρ`. -/
theorem gradedPiece_comp (w : σ → G →₀ ℤ) (ρ : (G →₀ ℤ) →+ (G' →₀ ℤ)) (δ : G' →₀ ℤ) :
    gradedPiece (fun m => ρ (w m)) δ = KTheory.winSub w {γ | ρ γ = δ} := by
  show weightedHomogeneousSubmodule ℂ (fun m => ρ (w m)) δ = _
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported, KTheory.winSub]
  congr 1
  ext d
  simp only [Set.mem_setOf_eq, weight_comp]

omit [Fintype σ] [DecidableEq σ] in
/-- Equal subspaces have quotients by the same subspace of equal dimension. -/
theorem finrank_quot_comap_congr {P Q : Submodule ℂ (MvPolynomial σ ℂ)} (h : P = Q)
    (J : Submodule ℂ (MvPolynomial σ ℂ)) :
    Module.finrank ℂ (P ⧸ J.comap P.subtype) = Module.finrank ℂ (Q ⧸ J.comap Q.subtype) := by
  subst h
  rfl

omit [DecidableEq σ] in
/-- For a positive grading `ρ ∘ w`, finitely many monomials have a `w`-degree sent to `δ` by
`ρ`. -/
theorem finite_monomials_comp (w : σ → G →₀ ℤ) (ρ : (G →₀ ℤ) →+ (G' →₀ ℤ))
    (hρw : IsPositiveGrading (fun m => ρ (w m))) (δ : G' →₀ ℤ) :
    {d : σ →₀ ℕ | Finsupp.weight w d ∈ {γ | ρ γ = δ}}.Finite := by
  obtain ⟨χ, hχ⟩ := hρw
  apply (KTheory.finite_chi_le (fun m => ρ (w m)) χ hχ (χ δ)).subset
  intro d hd
  simp only [Set.mem_setOf_eq] at hd ⊢
  rw [weight_comp, hd]

open Classical in
omit [DecidableEq σ] in
/-- The Hilbert function for `ρ ∘ w` in degree `δ` is the sum of the Hilbert function for `w`
over the degrees `γ` with `ρ γ = δ`. -/
theorem hilb_comp (w : σ → G →₀ ℤ) (ρ : (G →₀ ℤ) →+ (G' →₀ ℤ)) (hw : IsPositiveGrading w)
    (hρw : IsPositiveGrading (fun m => ρ (w m))) (I : Ideal (MvPolynomial σ ℂ))
    (hI : IsHomogeneousIdeal w I) (δ : G' →₀ ℤ) :
    (hilb (fun m => ρ (w m)) I δ : ℤ) = ∑ᶠ γ, if ρ γ = δ then (hilb w I γ : ℤ) else 0 := by
  have h := KTheory.finrank_winSub_quot w hw I hI {γ | ρ γ = δ}
    (finite_monomials_comp w ρ hρw δ)
  have e : hilb (fun m => ρ (w m)) I δ = Module.finrank ℂ (KTheory.winSub w {γ | ρ γ = δ} ⧸
      (I.restrictScalars ℂ).comap (KTheory.winSub w {γ | ρ γ = δ}).subtype) :=
    finrank_quot_comap_congr (gradedPiece_comp w ρ δ) _
  rw [e, h]
  refine finsum_congr fun γ => ?_
  by_cases hγ : ρ γ = δ
  · rw [if_pos (show γ ∈ {γ | ρ γ = δ} from hγ), if_pos hγ]
  · rw [if_neg (show γ ∉ {γ | ρ γ = δ} from hγ), if_neg hγ]

open Classical in
omit [DecidableEq σ] in
/-- For a positive grading `ρ ∘ w`, finitely many degrees `γ` with `ρ γ = δ` have a nonzero
Hilbert function for `w`. -/
theorem support_hilb_comp_finite (w : σ → G →₀ ℤ) (ρ : (G →₀ ℤ) →+ (G' →₀ ℤ))
    (hρw : IsPositiveGrading (fun m => ρ (w m))) (I : Ideal (MvPolynomial σ ℂ)) (δ : G' →₀ ℤ) :
    (Function.support fun γ => if ρ γ = δ then (hilb w I γ : ℤ) else 0).Finite := by
  apply ((finite_monomials_comp w ρ hρw δ).image (Finsupp.weight w)).subset
  intro γ hγ
  rw [Function.mem_support] at hγ
  split_ifs at hγ with h
  · by_contra hc
    apply hγ
    rw [KTheory.hilb_eq_zero_of_no_monomial w I γ, Nat.cast_zero]
    intro d hd
    exact hc ⟨d, by simp only [Set.mem_setOf_eq]; rw [hd]; exact h, hd⟩
  · exact absurd rfl hγ

/-- Let `w` and `ρ ∘ w` be positive gradings and `I` an ideal homogeneous for `w`. Then the
`K`-polynomial of `I` for `ρ ∘ w` is the image under `ρ` of its `K`-polynomial for `w`:
its coefficient in degree `δ` is the sum of the coefficients for `w` in the degrees `γ` with
`ρ γ = δ` (`kPush`). -/
theorem kPoly_comp (w : σ → G →₀ ℤ) (ρ : (G →₀ ℤ) →+ (G' →₀ ℤ)) (hw : IsPositiveGrading w)
    (hρw : IsPositiveGrading (fun m => ρ (w m))) (I : Ideal (MvPolynomial σ ℂ))
    (hI : IsHomogeneousIdeal w I) :
    kPoly (fun m => ρ (w m)) I = kPush ρ w I := by
  classical
  funext δ
  set F : Finset σ → (G →₀ ℤ) → ℤ :=
    fun T γ => if ρ γ = δ then (hilb w I (γ - ∑ m ∈ T, w m) : ℤ) else 0 with hF
  have hFfin : ∀ T, (Function.support (F T)).Finite := by
    intro T
    apply ((support_hilb_comp_finite w ρ hρw I (δ - ρ (∑ m ∈ T, w m))).preimage
      (f := fun γ => γ - ∑ m ∈ T, w m) sub_left_injective.injOn).subset
    intro γ hγ
    simp only [Function.mem_support, Set.mem_preimage, hF, ne_eq, map_sub,
      sub_left_inj] at hγ ⊢
    exact hγ
  have hT : ∀ T : Finset σ,
      (hilb (fun m => ρ (w m)) I (δ - ∑ m ∈ T, ρ (w m)) : ℤ) = ∑ᶠ γ, F T γ := by
    intro T
    rw [hilb_comp w ρ hw hρw I hI]
    have := finsum_comp_equiv (Equiv.subRight (∑ m ∈ T, w m))
      (f := fun γ => if ρ γ = δ - ∑ m ∈ T, ρ (w m) then (hilb w I γ : ℤ) else 0)
    rw [← this]
    refine finsum_congr fun γ => ?_
    simp only [Equiv.subRight_apply, hF, map_sub, map_sum, sub_left_inj]
  have h1 : kPoly (fun m => ρ (w m)) I δ = ∑ᶠ γ, ∑ T ∈ (Finset.univ : Finset σ).powerset,
      (-1) ^ T.card * F T γ := by
    rw [finsum_sum_comm _ _ (fun T _ => (hFfin T).subset fun γ hγ => right_ne_zero_of_mul hγ)]
    unfold kPoly
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← mul_finsum' _ _ (hFfin T), ← hT]
  have h2 : kPush ρ w I δ = ∑ᶠ γ, ∑ T ∈ (Finset.univ : Finset σ).powerset,
      (-1) ^ T.card * F T γ := by
    unfold kPush
    refine finsum_congr fun γ => ?_
    rw [finsum_eq_if]
    unfold kPoly
    by_cases h : ρ γ = δ
    · rw [if_pos h]
      refine Finset.sum_congr rfl fun T _ => ?_
      simp only [hF, if_pos h]
    · rw [if_neg h]
      symm
      refine Finset.sum_eq_zero fun T _ => ?_
      simp only [hF, if_neg h, mul_zero]
  rw [h1, h2]

/-! ## The tangent cone -/

omit [Fintype σ] [DecidableEq σ] in
/-- The weight of an exponent for the weight `1` on every coordinate is its total degree. -/
theorem weight_one_eq_degree (d : σ →₀ ℕ) :
    Finsupp.weight (fun _ : σ => (1 : ℕ)) d = d.degree := by
  rw [Finsupp.degree_eq_weight_one]

omit [Fintype σ] [DecidableEq σ] in
/-- The least total degree of a monomial of `f` is at most the degree of every monomial of `f`. -/
theorem lowDeg_le (f : MvPolynomial σ ℂ) {d : σ →₀ ℕ} (hd : d ∈ f.support) :
    lowDeg f ≤ d.degree := by
  have hne : f.support.Nonempty := ⟨d, hd⟩
  rw [lowDeg, dif_pos hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hd)

omit [Fintype σ] [DecidableEq σ] in
/-- The initial form of `f` for the weight `1` on every coordinate is the form of lowest
degree. -/
theorem initForm_one_eq_lowForm (f : MvPolynomial σ ℂ) :
    initForm (fun _ => 1) f = lowForm f := by
  classical
  by_cases hf : f = 0
  · subst hf
    rw [initForm_zero, lowForm, map_zero]
  have hne : f.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
    exact hf
  obtain ⟨d, hd, hdeg⟩ : ∃ d ∈ f.support, d.degree = lowDeg f := by
    rw [lowDeg, dif_pos hne]
    obtain ⟨d, hd, h⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image Finsupp.degree))
    exact ⟨d, hd, h⟩
  show initForm (fun _ => 1) f = weightedHomogeneousComponent (fun _ => 1) (lowDeg f) f
  apply initForm_eq_of
  · intro h0
    have h := congrArg (coeff d) h0
    rw [coeff_weightedHomogeneousComponent, coeff_zero,
      if_pos (by rw [weight_one_eq_degree, hdeg])] at h
    exact (mem_support_iff.mp hd) h
  · intro j hj
    apply weightedHomogeneousComponent_eq_zero'
    intro e he hej
    rw [weight_one_eq_degree] at hej
    have := lowDeg_le f he
    omega

omit [Fintype σ] [DecidableEq σ] in
/-- For an ideal `I` homogeneous for `w`, the form of lowest degree of an element of `I` lies in
the initial ideal for the weight `1`. -/
theorem lowForm_mem_initIdeal (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ))
    (hI : IsHomogeneousIdeal w I) (f : MvPolynomial σ ℂ) (hf : f ∈ I) :
    lowForm f ∈ initIdeal w (fun _ => 1) I := by
  classical
  have hdecomp : lowForm f = ∑ γ ∈ (weightedHomogeneousComponent_finsupp (w := w) f).toFinset,
      homogeneousComponent (lowDeg f) (weightedHomogeneousComponent w γ f) := by
    rw [lowForm, ← map_sum]
    congr 1
    rw [← finsum_eq_sum _ (weightedHomogeneousComponent_finsupp f),
      finsum_weightedHomogeneousComponent]
  rw [hdecomp]
  refine Ideal.sum_mem _ fun γ _ => ?_
  set g := weightedHomogeneousComponent w γ f with hg
  have hgI : g ∈ I := hI f hf γ
  have hsupp : ∀ e ∈ g.support, lowDeg f ≤ e.degree := by
    intro e he
    apply lowDeg_le
    rw [mem_support_iff] at he ⊢
    rw [hg, coeff_weightedHomogeneousComponent] at he
    split_ifs at he
    · exact he
    · exact absurd rfl he
  by_cases h0 : homogeneousComponent (lowDeg f) g = 0
  · rw [h0]
    exact zero_mem _
  · have hin : initForm (fun _ => 1) g = homogeneousComponent (lowDeg f) g := by
      apply initForm_eq_of (fun _ => 1) g (lowDeg f) h0
      intro j hj
      apply weightedHomogeneousComponent_eq_zero'
      intro e he hej
      rw [weight_one_eq_degree] at hej
      have := hsupp e he
      omega
    rw [← hin]
    exact Submodule.subset_span ⟨g, hgI, γ, weightedHomogeneousComponent_mem w f γ, rfl⟩

/-- For an ideal `I` homogeneous for some grading `w`, the tangent cone ideal of `I` at the
origin (spanned by the forms of lowest degree of the elements of `I`) equals the initial ideal
`initIdeal w 1 I` for the weight `1` on every coordinate. -/
theorem tangentConeIdeal_eq_initIdeal (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ))
    (hI : IsHomogeneousIdeal w I) : tangentConeIdeal I = initIdeal w (fun _ => 1) I := by
  apply le_antisymm
  · rw [tangentConeIdeal, Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact lowForm_mem_initIdeal w I hI f hf
  · intro x hx
    have hx' : x ∈ Submodule.span ℂ (initSet w (fun _ => 1) I) := hx
    have hle : Submodule.span ℂ (initSet w (fun _ => 1) I) ≤
        (tangentConeIdeal I).restrictScalars ℂ := by
      rw [Submodule.span_le]
      rintro _ ⟨f, hfI, γ, -, rfl⟩
      rw [initForm_one_eq_lowForm]
      exact Ideal.subset_span ⟨f, hfI, rfl⟩
    exact hle hx'

omit [Fintype σ] [DecidableEq σ] in
/-- The initial ideal `initIdeal w ω I` is homogeneous for `w`. -/
theorem isHomogeneousIdeal_initIdeal (w : σ → G →₀ ℤ) (ω : σ → ℕ)
    (I : Ideal (MvPolynomial σ ℂ)) : IsHomogeneousIdeal w (initIdeal w ω I) := by
  intro f hf γ
  refine Submodule.span_mono ?_ (comp_mem_span_initForm w ω I γ f hf)
  rintro _ ⟨g, ⟨hgI, hgγ⟩, rfl⟩
  exact ⟨g, hgI, γ, hgγ, rfl⟩

omit [DecidableEq σ] in
/-- For a positive grading `w`, the initial ideal `initIdeal w ω I` has the Hilbert function of
`I`. -/
theorem hilb_initIdeal (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w) (ω : σ → ℕ)
    (I : Ideal (MvPolynomial σ ℂ)) : hilb w (initIdeal w ω I) = hilb w I := by
  classical
  funext γ
  haveI := finiteDimensional_gradedPiece w hw γ
  have hJ : ((initIdeal w ω I).restrictScalars ℂ ⊓ gradedPiece w γ :
      Submodule ℂ (MvPolynomial σ ℂ)) = Submodule.span ℂ (initForm ω ''
        (I.restrictScalars ℂ ⊓ gradedPiece w γ : Submodule ℂ (MvPolynomial σ ℂ))) := by
    apply le_antisymm
    · rintro x ⟨hxJ, hxγ⟩
      have := comp_mem_span_initForm w ω I γ x hxJ
      rwa [weightedHomogeneousComponent_of_mem hxγ, if_pos rfl] at this
    · rw [Submodule.span_le]
      rintro _ ⟨g, ⟨hgI, hgγ⟩, rfl⟩
      exact ⟨Submodule.subset_span ⟨g, hgI, γ, hgγ, rfl⟩, initForm_mem_gradedPiece ω w γ hgγ⟩
  have hdim : ∀ K : Ideal (MvPolynomial σ ℂ), hilb w K γ =
      Module.finrank ℂ (gradedPiece w γ) - Module.finrank ℂ
        (K.restrictScalars ℂ ⊓ gradedPiece w γ : Submodule ℂ (MvPolynomial σ ℂ)) := by
    intro K
    have h1 := Submodule.finrank_quotient_add_finrank
      ((K.restrictScalars ℂ).comap (gradedPiece w γ).subtype)
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_comm] at h1
    rw [hilb]
    omega
  rw [hdim, hdim, hJ, finrank_span_initForm ω (gradedPiece w γ)
    (fun k f hf => comp_mem_gradedPiece ω w γ k hf) _ inf_le_right]

/-- The tangent cone ideal at the origin of an ideal homogeneous for `w` is homogeneous for `w`. -/
theorem isHomogeneousIdeal_tangentConeIdeal_self (w : σ → G →₀ ℤ)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) :
    IsHomogeneousIdeal w (tangentConeIdeal I) := by
  rw [tangentConeIdeal_eq_initIdeal w I hI]
  exact isHomogeneousIdeal_initIdeal w _ I

/-- For a positive grading `w` and an ideal `I` homogeneous for `w`, the tangent cone ideal of `I`
at the origin has the same Hilbert function for `w` as `I`. -/
theorem hilb_tangentConeIdeal (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) :
    hilb w (tangentConeIdeal I) = hilb w I := by
  rw [tangentConeIdeal_eq_initIdeal w I hI]
  exact hilb_initIdeal w hw _ I

omit [Fintype σ] [DecidableEq σ] in
/-- For a homogeneous ideal the initial ideal is unchanged by coarsening its grading. -/
theorem initIdeal_comp (w : σ → G →₀ ℤ) (ρ : (G →₀ ℤ) →+ (G' →₀ ℤ))
    (ω : σ → ℕ) (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) :
    initIdeal (fun m => ρ (w m)) ω I = initIdeal w ω I := by
  classical
  apply le_antisymm
  · change Submodule.span ℂ _ ≤ (initIdeal w ω I).restrictScalars ℂ
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, _, _, rfl⟩
    let k := (omegaLift ω f).natTrailingDegree
    have hcomm (j : ℕ) (γ : G →₀ ℤ) :
        weightedHomogeneousComponent ω j (weightedHomogeneousComponent w γ f) =
          weightedHomogeneousComponent w γ (weightedHomogeneousComponent ω j f) := by
      ext d
      simp only [coeff_weightedHomogeneousComponent]
      split_ifs <;> rfl
    change initForm ω f ∈ initIdeal w ω I
    rw [initForm_eq_component]
    apply KTheory.mem_of_components w ((initIdeal w ω I).restrictScalars ℂ)
    intro γ
    rw [← hcomm]
    by_cases hz : weightedHomogeneousComponent ω k (weightedHomogeneousComponent w γ f) = 0
    · rw [hz]
      exact zero_mem _
    · rw [← initForm_eq_of ω _ k hz (fun j hj => by
          rw [hcomm, ← coeff_omegaLift,
            Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj, map_zero])]
      exact Submodule.subset_span
        ⟨_, hI f hf γ, γ, weightedHomogeneousComponent_mem w f γ, rfl⟩
  · change Submodule.span ℂ _ ≤ (initIdeal (fun m => ρ (w m)) ω I).restrictScalars ℂ
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, γ, hγ, rfl⟩
    refine Submodule.subset_span ⟨f, hf, ρ γ, ?_, rfl⟩
    rw [gradedPiece, mem_weightedHomogeneousSubmodule] at hγ ⊢
    intro d hd
    rw [weight_comp, hγ hd]

omit [Fintype σ] [DecidableEq σ] in
/-- Injective regradings preserve the initial ideal, even without homogeneity. -/
theorem initIdeal_comp_injective (w : σ → G →₀ ℤ) (ρ : (G →₀ ℤ) →+ (G' →₀ ℤ))
    (hρ : Function.Injective ρ) (ω : σ → ℕ) (I : Ideal (MvPolynomial σ ℂ)) :
    initIdeal (fun m => ρ (w m)) ω I = initIdeal w ω I := by
  suffices he : initSet (fun m => ρ (w m)) ω I = initSet w ω I by
    ext f
    change f ∈ Submodule.span ℂ _ ↔ f ∈ Submodule.span ℂ _
    rw [he]
  ext f
  constructor
  · rintro ⟨g, hg, δ, hd, rfl⟩
    by_cases h : g = 0
    · subst g
      exact ⟨0, zero_mem _, 0, zero_mem _, rfl⟩
    obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (support_nonempty.mpr h).ne_empty
    rw [gradedPiece, mem_weightedHomogeneousSubmodule] at hd
    refine ⟨g, hg, Finsupp.weight w m, ?_, rfl⟩
    rw [gradedPiece, mem_weightedHomogeneousSubmodule]
    intro n hn
    apply hρ
    rw [← weight_comp, ← weight_comp, hd hn, hd (mem_support_iff.mp hm)]
  · rintro ⟨g, hg, γ, hd, rfl⟩
    refine ⟨g, hg, ρ γ, ?_, rfl⟩
    rw [gradedPiece, mem_weightedHomogeneousSubmodule] at hd ⊢
    intro d h
    rw [weight_comp, hd h]

omit [DecidableEq σ] in
/-- The initial ideal preserves the full `K`-polynomial in a positive grading. -/
theorem kPoly_initIdeal (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (ω : σ → ℕ) (I : Ideal (MvPolynomial σ ℂ)) :
    kPoly w (initIdeal w ω I) = kPoly w I := by
  funext γ
  unfold kPoly
  rw [hilb_initIdeal w hw ω I]

end StairTC

end

end UnionCorr
