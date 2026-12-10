import StanleyConj.GeoExternal

/-!
# The degeneration to `(Z ∩ 𝕍⁺) × (Z ∩ 𝕍⁻)`, algebraic form

This file proves the algebraic form of the degeneration of `Z` to `(Z ∩ 𝕍⁺) × (Z ∩ 𝕍⁻)`: the
inclusion `geo:eq:inclusion` together with (C3) for the one-parameter family `φ_s`.

**Sources.** Ours and unpublished. The draft is `geo_section_draft.tex` (version of 5 December 2026,
in `stanley/hidden_structure_2/` of the worktree `subdivision-content-extraction-5ccead`), the draft
section "Stanley non-negativity via geometry", proof of Proposition `geo:prop:degeneration`. Its
(C3) is the degeneration part of A. Knutson and E. Miller, *Gröbner geometry of Schubert
polynomials*, Ann. of Math. 161 (2005), Theorem I.7.1, which is replaced here by a proof.

The fibre `Z₀` of the family is the zero set of the initial ideal `in_ω(I)` for the nonnegative
weight `ω(z_m) = -χ(w m)` on the negative coordinates and `ω(z_m) = 0` on the positive ones. For a
homogeneous `f ∈ I`, `in_ω(f)` is `f(z⁺, 0)` if that is nonzero, and `f(0, z⁻)` if that is
nonzero. So `in_ω(I)` contains `extSum (idealPlus I) (idealMinus I)`. Each graded piece of
`ℂ[z]` is finite-dimensional, and taking initial forms of an echelon basis of `I_γ` shows that
`in_ω(I)` has the Hilbert function of `I`. This replaces the citation of (C3) by a proof.
-/

open MvPolynomial

namespace Geo

section InitialForms

/-! ## Initial forms for a weight `ω : σ → ℕ`

`omegaLift ω` sends `z_m` to `s^{ω m} z_m`, so the coefficient of `s^k` in `omegaLift ω f` is the
`ω`-degree-`k` component of `f` (`coeff_omegaLift`). The initial form `initForm ω f` is the
trailing coefficient, the nonzero component of least `ω`-degree. It is multiplicative. -/

variable {σ G : Type*}

/-- `z_m ↦ s^{ω m} z_m`: the coefficient of `s^k` is the `ω`-degree-`k` component. -/
noncomputable def omegaLift (ω : σ → ℕ) :
    MvPolynomial σ ℂ →ₐ[ℂ] Polynomial (MvPolynomial σ ℂ) :=
  aeval fun m => Polynomial.monomial (ω m) (X m)

lemma weight_single_eq {M : Type*} [AddCommMonoid M] (v : σ → M) (i : σ) (e : ℕ) :
    Finsupp.weight v (Finsupp.single i e) = e • v i := by
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (zero_smul ℕ (v i))]

lemma omegaLift_monomial (ω : σ → ℕ) (d : σ →₀ ℕ) (a : ℂ) :
    omegaLift ω (monomial d a) = Polynomial.monomial (Finsupp.weight ω d) (monomial d a) := by
  induction d using Finsupp.induction with
  | zero =>
    rw [monomial_zero', map_zero, omegaLift, aeval_C]
    rfl
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, map_mul, ih, map_pow, omegaLift, aeval_X, Polynomial.monomial_pow,
      Polynomial.monomial_mul_monomial, map_add, weight_single_eq, smul_eq_mul, mul_comm e]

/-- The coefficient of `s^k` in `omegaLift ω f` is the `ω`-degree-`k` component of `f`. -/
lemma coeff_omegaLift (ω : σ → ℕ) (f : MvPolynomial σ ℂ) (k : ℕ) :
    (omegaLift ω f).coeff k = weightedHomogeneousComponent ω k f := by
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [omegaLift_monomial, Polynomial.coeff_monomial,
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial ω d a rfl)]
    simp only [eq_comm]
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add]

/-- The initial form `in_ω f`: the nonzero `ω`-component of `f` of least degree. -/
noncomputable def initForm (ω : σ → ℕ) (f : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  (omegaLift ω f).trailingCoeff

lemma initForm_eq_component (ω : σ → ℕ) (f : MvPolynomial σ ℂ) :
    initForm ω f = weightedHomogeneousComponent ω (omegaLift ω f).natTrailingDegree f :=
  coeff_omegaLift ω f _

/-- The initial form of `0` is `0`. -/
lemma initForm_zero (ω : σ → ℕ) : initForm ω (0 : MvPolynomial σ ℂ) = 0 := by
  simp [initForm]

/-- If the `ω`-components of `f` of degree less than `k` vanish and the one of degree `k` does
not, then `in_ω f` is the component of degree `k`. -/
lemma initForm_eq_of (ω : σ → ℕ) (f : MvPolynomial σ ℂ) (k : ℕ)
    (hk : weightedHomogeneousComponent ω k f ≠ 0)
    (hlt : ∀ j < k, weightedHomogeneousComponent ω j f = 0) :
    initForm ω f = weightedHomogeneousComponent ω k f := by
  have hne : omegaLift ω f ≠ 0 := by
    intro h; apply hk; rw [← coeff_omegaLift, h, Polynomial.coeff_zero]
  have h1 : (omegaLift ω f).natTrailingDegree ≤ k :=
    Polynomial.natTrailingDegree_le_of_ne_zero (by rwa [coeff_omegaLift])
  have h2 : k ≤ (omegaLift ω f).natTrailingDegree := by
    by_contra h
    push_neg at h
    have h3 := hlt _ h
    rw [← coeff_omegaLift] at h3
    exact hne (Polynomial.trailingCoeff_eq_zero.mp h3)
  rw [initForm_eq_component, le_antisymm h1 h2]

lemma initForm_mul (ω : σ → ℕ) (f g : MvPolynomial σ ℂ) :
    initForm ω (f * g) = initForm ω f * initForm ω g := by
  rw [initForm, map_mul, Polynomial.trailingCoeff_mul]; rfl

lemma initForm_monomial (ω : σ → ℕ) (d : σ →₀ ℕ) (a : ℂ) :
    initForm ω (monomial d a) = monomial d a := by
  rw [initForm, omegaLift_monomial]
  by_cases ha : a = 0
  · simp [ha]
  · rw [Polynomial.trailingCoeff, Polynomial.natTrailingDegree_monomial
      ((monomial_eq_zero).not.mpr ha), Polynomial.coeff_monomial, if_pos rfl]

lemma eq_zero_of_components (ω : σ → ℕ) (f : MvPolynomial σ ℂ)
    (h : ∀ k, weightedHomogeneousComponent ω k f = 0) : f = 0 := by
  ext d
  have := congrArg (coeff d) (h (Finsupp.weight ω d))
  rw [coeff_weightedHomogeneousComponent, if_pos rfl] at this
  simpa using this

/-- For a subspace `W` of a finite-dimensional space `V₀` stable under the `ω`-components, the
span of the initial forms of the elements of `W` has the dimension of `W`. -/
lemma finrank_span_initForm (ω : σ → ℕ) (V₀ : Submodule ℂ (MvPolynomial σ ℂ))
    [FiniteDimensional ℂ V₀]
    (hV : ∀ k, ∀ f ∈ V₀, weightedHomogeneousComponent ω k f ∈ V₀)
    (W : Submodule ℂ (MvPolynomial σ ℂ)) (hW : W ≤ V₀) :
    Module.finrank ℂ (Submodule.span ℂ (initForm ω '' W)) = Module.finrank ℂ W := by
  have hin : ∀ f ∈ V₀, initForm ω f ∈ V₀ := fun f hf => by
    rw [initForm_eq_component]; exact hV _ _ hf
  have hspanV : ∀ W' : Submodule ℂ (MvPolynomial σ ℂ), W' ≤ V₀ →
      Submodule.span ℂ (initForm ω '' W') ≤ V₀ := fun W' hW' => by
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact hin f (hW' hf)
  suffices hsuff : ∀ n, ∀ W : Submodule ℂ (MvPolynomial σ ℂ), W ≤ V₀ →
      Module.finrank ℂ W = n →
      Module.finrank ℂ (Submodule.span ℂ (initForm ω '' W)) = Module.finrank ℂ W from
    hsuff _ W hW rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hW hn
  by_cases hz : ∃ k, ∃ f ∈ W, weightedHomogeneousComponent ω k f ≠ 0
  swap
  · push_neg at hz
    have hW0 : ∀ f ∈ W, f = 0 := fun f hf => eq_zero_of_components ω f (fun k => hz k f hf)
    have h1 : Submodule.span ℂ (initForm ω '' W) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨f, hf, rfl⟩
      rw [hW0 f hf, initForm_zero]
    have h2 : W = ⊥ := (Submodule.eq_bot_iff W).mpr hW0
    rw [h1, h2]
  · -- `k₀` is the least `ω`-degree occurring in `W`, and `c` the component of degree `k₀`.
    classical
    set k₀ := Nat.find hz with hk₀
    obtain ⟨f₀, hf₀W, hf₀⟩ := Nat.find_spec hz
    have hmin : ∀ j < k₀, ∀ f ∈ W, weightedHomogeneousComponent ω j f = 0 := by
      intro j hj f hf
      by_contra hne
      exact Nat.find_min hz hj ⟨f, hf, hne⟩
    set c : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ := weightedHomogeneousComponent ω k₀ with hc
    set A : Submodule ℂ (MvPolynomial σ ℂ) := W.map c with hA
    set W' : Submodule ℂ (MvPolynomial σ ℂ) := W ⊓ LinearMap.ker c with hW'
    have hW'W : W' ≤ W := inf_le_left
    have hW'V : W' ≤ V₀ := hW'W.trans hW
    have hAV : A ≤ V₀ := by
      rintro _ ⟨f, hf, rfl⟩
      exact hV _ _ (hW hf)
    haveI : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hW
    haveI : FiniteDimensional ℂ A := Submodule.finiteDimensional_of_le hAV
    haveI : FiniteDimensional ℂ (Submodule.span ℂ (initForm ω '' W')) :=
      Submodule.finiteDimensional_of_le (hspanV W' hW'V)
    have key : ∀ f ∈ W, c f ≠ 0 → initForm ω f = c f := fun f hf hcf =>
      initForm_eq_of ω f k₀ hcf (fun j hj => hmin j hj f hf)
    have hspan : Submodule.span ℂ (initForm ω '' W) =
        A ⊔ Submodule.span ℂ (initForm ω '' W') := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨f, hf, rfl⟩
        by_cases hcf : c f = 0
        · exact Submodule.mem_sup_right (Submodule.subset_span ⟨f, ⟨hf, hcf⟩, rfl⟩)
        · rw [key f hf hcf]
          exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hf)
      · apply sup_le
        · rintro _ ⟨f, hf, rfl⟩
          by_cases hcf : c f = 0
          · rw [hcf]; exact zero_mem _
          · rw [← key f hf hcf]; exact Submodule.subset_span ⟨f, hf, rfl⟩
        · exact Submodule.span_mono (Set.image_mono hW'W)
    have hzero : ∀ y ∈ Submodule.span ℂ (initForm ω '' W'), c y = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨f, ⟨_, hfk⟩, rfl⟩ := hy
        rw [initForm_eq_component, hc,
          weightedHomogeneousComponent_of_mem (weightedHomogeneousComponent_mem ω f _)]
        split_ifs with h
        · rw [← h]; exact hfk
        · rfl
      | zero => exact map_zero c
      | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
      | smul a y _ hy => rw [map_smul, hy, smul_zero]
    have hdisj : A ⊓ Submodule.span ℂ (initForm ω '' W') = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro x ⟨hxA, hxB⟩
      have h1 : c x = x := by
        obtain ⟨f, _, rfl⟩ := hxA
        rw [hc, weightedHomogeneousComponent_of_mem (weightedHomogeneousComponent_mem ω f k₀),
          if_pos rfl]
      rw [← h1, hzero x hxB]
    have hrn : Module.finrank ℂ A + Module.finrank ℂ W' = n := by
      have h := LinearMap.finrank_range_add_finrank_ker (c.domRestrict W)
      rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
        ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, hn] at h
      exact h
    have hApos : 0 < Module.finrank ℂ A := by
      rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
      push_neg
      exact ⟨c f₀, Submodule.mem_map_of_mem hf₀W, hf₀⟩
    have hIH := ih _ (by omega) W' hW'V rfl
    have h := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span ℂ (initForm ω '' W'))
    rw [hdisj, finrank_bot, add_zero, ← hspan, hIH] at h
    omega

/-- For an additive map `χ` on the weights, `χ` of the weight of the monomial `d` is
`Σ_m d_m χ(w m)`. -/
lemma chi_weight [Fintype σ] (w : σ → G →₀ ℤ) (χ : (G →₀ ℤ) →+ ℤ) (d : σ →₀ ℕ) :
    χ (Finsupp.weight w d) = ∑ m, (d m : ℤ) * χ (w m) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => zero_smul ℕ (w i)), map_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [map_nsmul, nsmul_eq_mul]

lemma cast_weight_nat [Fintype σ] (v : σ → ℕ) (d : σ →₀ ℕ) :
    ((Finsupp.weight v d : ℕ) : ℤ) = ∑ m, (d m : ℤ) * (v m : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => zero_smul ℕ (v i)), Nat.cast_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [smul_eq_mul, Nat.cast_mul]

/-- For a positive grading every graded piece of `ℂ[z]` is finite-dimensional. -/
lemma finiteDimensional_gradedPiece [Fintype σ] (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (γ : G →₀ ℤ) : FiniteDimensional ℂ (gradedPiece w γ) := by
  obtain ⟨χ, hχ⟩ := hw
  set v : σ → ℕ := fun m => (χ (w m)).toNat with hv
  have hv0 : ∀ m, v m ≠ 0 := fun m => by
    simp only [hv]; have := hχ m; omega
  have hcast : ∀ d : σ →₀ ℕ, ((Finsupp.weight v d : ℕ) : ℤ) = χ (Finsupp.weight w d) := by
    intro d
    rw [cast_weight_nat, chi_weight]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [hv, Int.toNat_of_nonneg (hχ m).le]
  have hfin : {d : σ →₀ ℕ | Finsupp.weight w d = γ}.Finite := by
    apply (Finsupp.finite_of_nat_weight_le v hv0 (χ γ).toNat).subset
    intro d hd
    simp only [Set.mem_setOf_eq] at hd ⊢
    have := hcast d
    rw [hd] at this
    omega
  show FiniteDimensional ℂ (weightedHomogeneousSubmodule ℂ w γ)
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  haveI : Finite {d : σ →₀ ℕ | Finsupp.weight w d = γ} := hfin.to_subtype
  exact LinearEquiv.finiteDimensional (AddMonoidAlgebra.supportedEquivFinsupp _).symm

/-- Every `ω`-component of an element of the graded piece of degree `γ` for `w` lies in that graded
piece. -/
lemma comp_mem_gradedPiece (ω : σ → ℕ) (w : σ → G →₀ ℤ) (γ : G →₀ ℤ) (k : ℕ)
    {f : MvPolynomial σ ℂ} (hf : f ∈ gradedPiece w γ) :
    weightedHomogeneousComponent ω k f ∈ gradedPiece w γ := by
  simp only [gradedPiece, mem_weightedHomogeneousSubmodule] at hf ⊢
  intro d hd
  apply hf
  rw [coeff_weightedHomogeneousComponent] at hd
  split_ifs at hd with h
  · exact hd
  · exact absurd rfl hd

/-- The initial form `in_ω f` of an element of the graded piece of degree `γ` for `w` lies in that
graded piece. -/
lemma initForm_mem_gradedPiece (ω : σ → ℕ) (w : σ → G →₀ ℤ) (γ : G →₀ ℤ)
    {f : MvPolynomial σ ℂ} (hf : f ∈ gradedPiece w γ) : initForm ω f ∈ gradedPiece w γ := by
  rw [initForm_eq_component]; exact comp_mem_gradedPiece ω w γ _ hf

/-- Setting the variables outside `Q` to zero keeps exactly the monomials in the variables of
`Q`. -/
lemma coeff_aeval_kill (Q : σ → Prop) [DecidablePred Q] (f : MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    coeff d (aeval (fun m => if Q m then (X m : MvPolynomial σ ℂ) else 0) f) =
      if ∀ m ∈ d.support, Q m then coeff d f else 0 := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [aeval_monomial]
    by_cases he : ∀ m ∈ e.support, Q m
    · have hprod : (e.prod fun i k => (if Q i then (X i : MvPolynomial σ ℂ) else 0) ^ k) =
          e.prod fun i k => X i ^ k := by
        apply Finset.prod_congr rfl
        intro i hi
        dsimp only
        rw [if_pos (he i hi)]
      rw [hprod, algebraMap_eq, ← monomial_eq]
      by_cases hde : e = d
      · subst hde; rw [if_pos he]
      · rw [coeff_monomial, if_neg hde]; split_ifs <;> simp [coeff_monomial, hde]
    · push_neg at he
      obtain ⟨i, hi, hQ⟩ := he
      have hprod : (e.prod fun i k => (if Q i then (X i : MvPolynomial σ ℂ) else 0) ^ k) = 0 := by
        apply Finset.prod_eq_zero hi
        dsimp only
        rw [if_neg hQ, zero_pow (Finsupp.mem_support_iff.mp hi)]
      rw [hprod, mul_zero, coeff_zero]
      by_cases hde : e = d
      · subst hde
        rw [if_neg (fun h => hQ (h i hi))]
      · split_ifs <;> simp [coeff_monomial, hde]
  | add p q hp hq =>
    rw [map_add, coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp

lemma inclPlus_restrictPlus (pos : σ → Bool) (f : MvPolynomial σ ℂ) :
    inclPlus pos (restrictPlus pos f) =
      aeval (fun m => if pos m = true then (X m : MvPolynomial σ ℂ) else 0) f := by
  rw [← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro m
  rw [AlgHom.comp_apply, restrictPlus, aeval_X, aeval_X]
  split_ifs with h
  · rw [inclPlus, rename_X]
  · rw [map_zero]

lemma inclMinus_restrictMinus (pos : σ → Bool) (f : MvPolynomial σ ℂ) :
    inclMinus pos (restrictMinus pos f) =
      aeval (fun m => if pos m = false then (X m : MvPolynomial σ ℂ) else 0) f := by
  rw [← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro m
  rw [AlgHom.comp_apply, restrictMinus, aeval_X, aeval_X]
  split_ifs with h
  · rw [inclMinus, rename_X]
  · rw [map_zero]

/-- The initial forms of the homogeneous elements of `I`. -/
def initSet (w : σ → G →₀ ℤ) (ω : σ → ℕ) (I : Ideal (MvPolynomial σ ℂ)) :
    Set (MvPolynomial σ ℂ) :=
  {g | ∃ f ∈ I, ∃ γ, f ∈ gradedPiece w γ ∧ g = initForm ω f}

lemma mul_mem_span_initSet (w : σ → G →₀ ℤ) (ω : σ → ℕ) (I : Ideal (MvPolynomial σ ℂ))
    (c x : MvPolynomial σ ℂ) (hx : x ∈ Submodule.span ℂ (initSet w ω I)) :
    c * x ∈ Submodule.span ℂ (initSet w ω I) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, hfI, γ, hfγ, rfl⟩ := hy
    induction c using MvPolynomial.induction_on' with
    | monomial d a =>
      rw [← initForm_monomial ω d a, ← initForm_mul]
      apply Submodule.subset_span
      exact ⟨monomial d a * f, I.mul_mem_left _ hfI, Finsupp.weight w d + γ,
        (isWeightedHomogeneous_monomial w d a rfl).mul hfγ, rfl⟩
    | add p q hp hq => rw [add_mul]; exact add_mem hp hq
  | zero => rw [mul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul a y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hy

/-- The initial ideal `in_ω(I)`, the `ℂ`-span of the initial forms of the homogeneous elements
of `I`. -/
noncomputable def initIdeal (w : σ → G →₀ ℤ) (ω : σ → ℕ) (I : Ideal (MvPolynomial σ ℂ)) :
    Ideal (MvPolynomial σ ℂ) where
  carrier := Submodule.span ℂ (initSet w ω I)
  add_mem' ha hb := add_mem ha hb
  zero_mem' := zero_mem _
  smul_mem' c x hx := mul_mem_span_initSet w ω I c x hx

/-- The degree-`γ` component of an element of the span of the initial forms is a combination of
initial forms of elements of `I` of degree `γ`. -/
lemma comp_mem_span_initForm (w : σ → G →₀ ℤ) (ω : σ → ℕ) (I : Ideal (MvPolynomial σ ℂ))
    (γ : G →₀ ℤ) (x : MvPolynomial σ ℂ) (hx : x ∈ Submodule.span ℂ (initSet w ω I)) :
    weightedHomogeneousComponent w γ x ∈
      Submodule.span ℂ (initForm ω '' (I.restrictScalars ℂ ⊓ gradedPiece w γ :
        Submodule ℂ (MvPolynomial σ ℂ))) := by
  classical
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, hfI, δ, hfδ, rfl⟩ := hy
    rw [weightedHomogeneousComponent_of_mem (initForm_mem_gradedPiece ω w δ hfδ)]
    split_ifs with h
    · subst h; exact Submodule.subset_span ⟨f, ⟨hfI, hfδ⟩, rfl⟩
    · exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul a y _ hy => rw [map_smul]; exact Submodule.smul_mem _ a hy

end InitialForms

variable {σ G : Type*} [Fintype σ] [DecidableEq σ]

/-- There is a homogeneous ideal `J` with the Hilbert function of `I` that contains
`extSum (idealPlus I) (idealMinus I)`. Here `J = in_ω(I)`. -/
theorem exists_degeneration (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w) (pos : σ → Bool)
    (χ : (G →₀ ℤ) →+ ℤ) (hχ : IsChamber w pos χ) (I : Ideal (MvPolynomial σ ℂ))
    (hI : IsHomogeneousIdeal w I) :
    ∃ J : Ideal (MvPolynomial σ ℂ), IsHomogeneousIdeal w J ∧ hilb w J = hilb w I ∧
      extSum pos (idealPlus pos I) (idealMinus pos I) ≤ J := by
  classical
  set ω : σ → ℕ := fun m => if pos m = true then 0 else (χ (w m)).natAbs with hω
  refine ⟨initIdeal w ω I, ?_, ?_, ?_⟩
  · -- `in_ω(I)` is homogeneous.
    intro f hf γ
    refine Submodule.span_mono ?_ (comp_mem_span_initForm w ω I γ f hf)
    rintro _ ⟨g, ⟨hgI, hgγ⟩, rfl⟩
    exact ⟨g, hgI, γ, hgγ, rfl⟩
  · -- `in_ω(I)` has the Hilbert function of `I`.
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
  · -- `in_ω(I)` contains `extSum (idealPlus I) (idealMinus I)`.
    have hdecomp : ∀ f : MvPolynomial σ ℂ, f = ∑ γ ∈ (weightedHomogeneousComponent_finsupp
        (w := w) f).toFinset, weightedHomogeneousComponent w γ f := fun f => by
      rw [← finsum_eq_sum _ (weightedHomogeneousComponent_finsupp f),
        sum_weightedHomogeneousComponent]
    have hωpos : ∀ m, ω m = 0 ↔ pos m = true := by
      intro m
      simp only [hω]
      split_ifs with h
      · simp [h]
      · have := (hχ m).2 (by simpa using h)
        constructor
        · intro h'; omega
        · intro h'; exact absurd h' h
    have hw0 : ∀ d : σ →₀ ℕ, Finsupp.weight ω d = 0 ↔ ∀ m ∈ d.support, pos m = true := by
      intro d
      rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff]
      apply forall₂_congr
      intro m hm
      rw [smul_eq_mul, mul_eq_zero, hωpos m]
      simp [Finsupp.mem_support_iff.mp hm]
    -- `f(z⁺, 0)` is the `ω`-degree-`0` part of `f`.
    have hplus : ∀ g ∈ I, ∀ γ, g ∈ gradedPiece w γ →
        inclPlus pos (restrictPlus pos g) ∈ initIdeal w ω I := by
      intro g hgI γ hgγ
      have heq : inclPlus pos (restrictPlus pos g) = weightedHomogeneousComponent ω 0 g := by
        rw [inclPlus_restrictPlus]
        ext d
        rw [coeff_aeval_kill, coeff_weightedHomogeneousComponent]
        by_cases hA : ∀ m ∈ d.support, pos m = true
        · rw [if_pos hA, if_pos ((hw0 d).mpr hA)]
        · rw [if_neg hA, if_neg (fun h => hA ((hw0 d).mp h))]
      rw [heq]
      by_cases h0 : weightedHomogeneousComponent ω 0 g = 0
      · rw [h0]; exact zero_mem _
      · rw [← initForm_eq_of ω g 0 h0 (fun j hj => absurd hj (Nat.not_lt_zero j))]
        exact Submodule.subset_span ⟨g, hgI, γ, hgγ, rfl⟩
    -- For homogeneous `g` of degree `γ`, `ω(d) = -χ(γ) + ∑_{m positive} χ(w m) d_m` on the
    -- monomials `d` of `g`, so `g(0, z⁻)` is the `ω`-minimal part of `g` when it is nonzero.
    have hP : ∀ d : σ →₀ ℕ, χ (Finsupp.weight w d) =
        (∑ m, (d m : ℤ) * (if pos m = true then χ (w m) else 0)) -
          ((Finsupp.weight ω d : ℕ) : ℤ) := by
      intro d
      rw [chi_weight, cast_weight_nat, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      simp only [hω]
      split_ifs with h
      · simp
      · have := (hχ m).2 (by simpa using h)
        rw [Int.natCast_natAbs, abs_of_neg this]; ring
    have hPnn : ∀ (d : σ →₀ ℕ) (m : σ),
        0 ≤ (d m : ℤ) * (if pos m = true then χ (w m) else 0) := by
      intro d m
      split_ifs with h
      · exact mul_nonneg (Nat.cast_nonneg _) ((hχ m).1 h).le
      · rw [mul_zero]
    have hminus : ∀ g ∈ I, ∀ γ, g ∈ gradedPiece w γ →
        inclMinus pos (restrictMinus pos g) ∈ initIdeal w ω I := by
      intro g hgI γ hgγ
      rw [inclMinus_restrictMinus]
      set ψg := aeval (fun m => if pos m = false then (X m : MvPolynomial σ ℂ) else 0) g with hψ
      by_cases hψ0 : ψg = 0
      · rw [hψ0]; exact zero_mem _
      obtain ⟨d₀, hd₀⟩ : ∃ d₀, coeff d₀ ψg ≠ 0 := by
        by_contra h
        push_neg at h
        exact hψ0 (MvPolynomial.ext _ _ (fun d => by rw [h d, coeff_zero]))
      rw [hψ, coeff_aeval_kill] at hd₀
      split_ifs at hd₀ with hneg₀
      swap
      · exact absurd rfl hd₀
      set N := Finsupp.weight ω d₀ with hN
      have hP0 : (∑ m, (d₀ m : ℤ) * (if pos m = true then χ (w m) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro m _
        split_ifs with h
        · have : d₀ m = 0 := by
            by_contra hm
            have := hneg₀ m (Finsupp.mem_support_iff.mpr hm)
            rw [h] at this; exact Bool.noConfusion this
          rw [this, Nat.cast_zero, zero_mul]
        · rw [mul_zero]
      have hkey : ∀ d, coeff d g ≠ 0 → N ≤ Finsupp.weight ω d ∧
          (Finsupp.weight ω d = N ↔ ∀ m ∈ d.support, pos m = false) := by
        intro d hd
        have hwd : Finsupp.weight w d = Finsupp.weight w d₀ := (hgγ hd).trans (hgγ hd₀).symm
        have h1 := hP d
        rw [hwd, hP d₀, hP0] at h1
        have hsum_nn := Finset.sum_nonneg (fun m (_ : m ∈ Finset.univ) => hPnn d m)
        refine ⟨by omega, ?_⟩
        have hiff : Finsupp.weight ω d = N ↔
            (∑ m, (d m : ℤ) * (if pos m = true then χ (w m) else 0)) = 0 := by omega
        rw [hiff, Finset.sum_eq_zero_iff_of_nonneg (fun m _ => hPnn d m)]
        constructor
        · intro h m hm
          by_contra hpm
          have hpm' : pos m = true := by simpa using hpm
          have := h m (Finset.mem_univ m)
          rw [if_pos hpm'] at this
          rcases mul_eq_zero.mp this with h' | h'
          · exact Finsupp.mem_support_iff.mp hm (by exact_mod_cast h')
          · exact absurd h' ((hχ m).1 hpm').ne'
        · intro h m _
          split_ifs with hpm
          · have : d m = 0 := by
              by_contra hm
              have := h m (Finsupp.mem_support_iff.mpr hm)
              rw [hpm] at this; exact Bool.noConfusion this
            rw [this, Nat.cast_zero, zero_mul]
          · rw [mul_zero]
      have hcompN : weightedHomogeneousComponent ω N g = ψg := by
        ext d
        rw [coeff_weightedHomogeneousComponent, hψ, coeff_aeval_kill]
        by_cases hd : coeff d g = 0
        · simp [hd]
        · by_cases hA : ∀ m ∈ d.support, pos m = false
          · rw [if_pos ((hkey d hd).2.mpr hA), if_pos hA]
          · rw [if_neg (fun h => hA ((hkey d hd).2.mp h)), if_neg hA]
      have hlow : ∀ j < N, weightedHomogeneousComponent ω j g = 0 := by
        intro j hj
        ext d
        rw [coeff_weightedHomogeneousComponent, coeff_zero]
        by_cases hd : coeff d g = 0
        · simp [hd]
        · rw [if_neg]
          have := (hkey d hd).1
          omega
      rw [← hcompN, ← initForm_eq_of ω g N (by rw [hcompN]; exact hψ0) hlow]
      exact Submodule.subset_span ⟨g, hgI, γ, hgγ, rfl⟩
    -- General elements of `I`: use the homogeneous components.
    apply sup_le
    · rw [idealPlus, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro f hf
      rw [Ideal.mem_comap, Ideal.mem_comap, hdecomp f, map_sum, map_sum]
      exact Ideal.sum_mem _
        (fun γ _ => hplus _ (hI f hf γ) γ (weightedHomogeneousComponent_mem w f γ))
    · rw [idealMinus, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro f hf
      rw [Ideal.mem_comap, Ideal.mem_comap, hdecomp f, map_sum, map_sum]
      exact Ideal.sum_mem _
        (fun γ _ => hminus _ (hI f hf γ) γ (weightedHomogeneousComponent_mem w f γ))

end Geo
