import StanleyConj.GenStanleySums
import StanleyConj.GenMonSymmClass

/-!
# The action of the geometric Weyl group of a frame on the limits and the Stanley sums: proofs

This file proves the four statements `LimitMap` (A3), `GenericComp` (A3'), `ExpansionComp` (A4) and
`ExpansionUnique` of `GenStanleySums.lean`, and (A4') `StanleySumsStable` from (A3') and (A4) with
`stanleySumsStable_of`. They say that the geometric Weyl group of a frame acts on the limits of an
ideal, on the generic weights and on the Stanley sums, and that Stanley expansions are unique. The
frame, the limits, the frame grading `frameWt`, the generic weights, the Stanley expansions, the
geometric Weyl group `frameSymm` and its action `act` are those of `GenStanleySums.lean`. `monHom e
c` is the substitution `X m ↦ c m · X (e m)` of `GenMonSymm.lean`.

**Sources.** The statements are those of `stanley_sums_weyl_action_lean_brief.md`
(9 December 2026), Part 1, (A3), (A4) and definition 6, called the brief in this file. They are ours
and unpublished.

**The substitution `monHom e c` and the gradings** (namespace `ActionAux`).
* `component_monHom`: for every grading `w`, the `w`-component of degree `γ` of `monHom e c f` is
  `monHom e c` of the `(w ∘ e)`-component of degree `γ` of `f`.
* `initForm_monHom`: `in_ω (monHom e c f) = monHom e c (in_{ω ∘ e} f)` for nonzero scalars `c`.
* `image_initSet`, `initIdeal_eq_span`, `limit_map_monHom`: if `monHom e c` maps `I` into `I`, it
  maps the initial forms for `ω ∘ e` of the elements of `I` homogeneous for the total degree onto
  those for `ω`, and so the limit of `ω ∘ e` onto the limit of `ω`. No homogeneity of `I` is used.
* `frameWt_add_δ`: `frameWt F k + frameWt F (δ k) = c`.
* `latticeMap F e`, `latticeEquiv F e hδ`: the automorphism `φ_e` of the lattice `Option σ →₀ ℤ`
  (our name), with `φ_e(c) = c`, `φ_e(t_k) = frameWt F (e k)` for `k ∈ upper` and `φ_e(t_k) = t_k`
  for the other `k`. For `e` commuting with `δ`, `φ_e (frameWt F k) = frameWt F (e k)` for every `k`
  (`latticeMap_frameWt`), and `φ_{e⁻¹}` is the inverse of `φ_e` (`latticeMap_inv_comp`).
* `isHomogeneousIdeal_map_iff`: for `e` commuting with `δ`, an ideal `J` is homogeneous for the
  frame grading exactly when its image under `monHom e c` is.
* `hilb_eq_of_maps₂`, `hilb_map_monHom`, `kPoly_map_monHom`, `kMoment_map_monHom`,
  `mdeg_map_monHom`: if `w (e m) = ρ (w m)` for an automorphism `ρ` of the lattice of weights, then
  `mdeg w (J.map (monHom e c)) = linMap ρ (mdeg w J)` for every ideal `J`.
* `evalPt`, `eval_lin_frameWt`, `eval_expansion`: at the point `c = 1`, `t_k = 1` for `k ∈ T` and
  `t_k = 0` otherwise, with `T` a transversal, the linear form of `frameWt F k` has the value `1`
  when `k ∈ T` and `0` otherwise, so the polynomial of a Stanley expansion `s` has the value `s(T)`.

**Statements proved** (in the namespace `FrameSums`).
* `limitMap_holds`: (A3) `LimitMap I` for every ideal `I`.
* `genericComp_holds`: (A3') `GenericComp F I` for every frame and every ideal.
* `expansionComp_holds`: (A4) `ExpansionComp F I` for every frame and every ideal.
* `expansionUnique_holds`: `ExpansionUnique F` for every frame.
* `stanleySumsStable`: (A4') `StanleySumsStable F I` for every frame and every ideal.

Status: every declaration of this file is proved here, from the library and Mathlib, with no
`sorry`.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace FrameSums

noncomputable section

namespace ActionAux

open MonSymm

/-! ### The substitution `monHom e c` and the components for a grading -/

section Components

variable {σ : Type*}

/-- `monHom e c (X m) = c m · X (e m)` is homogeneous of degree `w (e m)` for every grading `w`
(`monHom_X`, `isWeightedHomogeneous_C`, `isWeightedHomogeneous_X`). -/
theorem monHom_X_isWeightedHomogeneous {M : Type*} [AddCommMonoid M] (w : σ → M)
    (e : Equiv.Perm σ) (c : σ → ℂ) (m : σ) :
    IsWeightedHomogeneous w (monHom e c (X m)) (w (e m)) := by
  rw [monHom_X]
  have h := (isWeightedHomogeneous_C w (c m)).mul (isWeightedHomogeneous_X ℂ w (e m))
  rwa [zero_add] at h

/-- If `f` is homogeneous of degree `γ` for `w ∘ e`, then `monHom e c f` is homogeneous of degree
`γ` for `w` (`StairTC.isWeightedHomogeneous_algHom` with `monHom_X_isWeightedHomogeneous`). -/
theorem monHom_isWeightedHomogeneous {M : Type*} [AddCommMonoid M] (w : σ → M)
    (e : Equiv.Perm σ) (c : σ → ℂ) {f : MvPolynomial σ ℂ} {γ : M}
    (hf : IsWeightedHomogeneous (w ∘ e) f γ) : IsWeightedHomogeneous w (monHom e c f) γ :=
  StairTC.isWeightedHomogeneous_algHom (wσ := w ∘ e) (monHom e c)
    (fun v => monHom_X_isWeightedHomogeneous w e c v) hf

/-- **The components of `monHom e c f`**: for every grading `w` and degree `γ`, the `w`-component
of degree `γ` of `monHom e c f` is `monHom e c` of the `(w ∘ e)`-component of degree `γ` of `f`.
On a monomial of `(w ∘ e)`-degree `δ`, both sides are `monHom e c` of the monomial when `δ = γ`
and `0` otherwise (`monHom_isWeightedHomogeneous`, `weightedHomogeneousComponent_of_mem`). -/
theorem component_monHom {M : Type*} [AddCommMonoid M] (w : σ → M) (e : Equiv.Perm σ)
    (c : σ → ℂ) (γ : M) (f : MvPolynomial σ ℂ) :
    weightedHomogeneousComponent w γ (monHom e c f) =
      monHom e c (weightedHomogeneousComponent (w ∘ e) γ f) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    have h0 := isWeightedHomogeneous_monomial (w ∘ e) d a rfl
    rw [weightedHomogeneousComponent_of_mem (monHom_isWeightedHomogeneous w e c h0),
      weightedHomogeneousComponent_of_mem h0]
    split_ifs <;> simp
  | add p q hp hq => simp only [map_add, hp, hq]

/-- `monHom e c` is injective when every `c m` is nonzero (`monInv_monHom`). -/
theorem monHom_injective (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0) :
    Function.Injective (monHom e c) :=
  Function.LeftInverse.injective (monInv_monHom e c hc)

/-- **The initial form of `monHom e c f`**: for nonzero scalars `c` and every weight `ω`,
`in_ω (monHom e c f) = monHom e c (in_{ω ∘ e} f)`. Let `k` be the least `ω ∘ e`-degree of a
monomial of `f`. By `component_monHom` and the injectivity of `monHom e c`, `k` is also the least
`ω`-degree of a monomial of `monHom e c f`, and the components of degree `k` correspond
(`initForm_eq_of`, `initForm_eq_component`). -/
theorem initForm_monHom (ω : σ → ℕ) (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0)
    (f : MvPolynomial σ ℂ) : initForm ω (monHom e c f) = monHom e c (initForm (ω ∘ e) f) := by
  by_cases hf : f = 0
  · rw [hf, map_zero, initForm_zero, initForm_zero, map_zero]
  have hne : omegaLift (ω ∘ e) f ≠ 0 := fun h =>
    hf (eq_zero_of_components (ω ∘ e) f fun j => by
      rw [← coeff_omegaLift, h, Polynomial.coeff_zero])
  set k := (omegaLift (ω ∘ e) f).natTrailingDegree with hk
  have hk0 : weightedHomogeneousComponent (ω ∘ e) k f ≠ 0 := by
    rw [← coeff_omegaLift]
    exact fun h => hne (Polynomial.trailingCoeff_eq_zero.mp h)
  have hlt : ∀ j < k, weightedHomogeneousComponent (ω ∘ e) j f = 0 := fun j hj => by
    rw [← coeff_omegaLift]
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj
  rw [initForm_eq_component (ω ∘ e) f, ← hk, initForm_eq_of ω _ k, component_monHom]
  · rw [component_monHom]
    exact (map_ne_zero_iff _ (monHom_injective e c hc)).2 hk0
  · intro j hj
    rw [component_monHom, hlt j hj, map_zero]

end Components

/-! ### The limits -/

section Limits

variable {σ : Type*} [Fintype σ]

omit [Fintype σ] in
/-- `monHom e c` maps the polynomials homogeneous of degree `γ` for the total degree into the
same graded piece (`monHom_isWeightedHomogeneous`; the total degree satisfies
`totDeg σ ∘ e = totDeg σ`). -/
theorem monHom_mem_gradedPiece_totDeg (e : Equiv.Perm σ) (c : σ → ℂ) {f : MvPolynomial σ ℂ}
    {γ : Unit →₀ ℤ} (hf : f ∈ gradedPiece (totDeg σ) γ) :
    monHom e c f ∈ gradedPiece (totDeg σ) γ :=
  monHom_isWeightedHomogeneous (totDeg σ) e c hf

/-- **The initial forms under `monHom e c`**: for nonzero scalars `c` with `I.map (monHom e c) ≤ I`,
the image under `monHom e c` of the set of the initial forms for `ω ∘ e` of the elements of `I`
homogeneous for the total degree is the set of the initial forms for `ω` of these elements
(`initForm_monHom`, `monHom_mem_gradedPiece_totDeg`; the inverse `monInv e c` maps `I` into `I` by
`map_monInv_le`). -/
theorem image_initSet (ω : σ → ℕ) (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : I.map (monHom e c) ≤ I) :
    monHom e c '' initSet (totDeg σ) (ω ∘ e) I = initSet (totDeg σ) ω I := by
  ext g
  constructor
  · rintro ⟨_, ⟨f, hfI, γ, hfγ, rfl⟩, rfl⟩
    exact ⟨monHom e c f, map_le_iff.1 hI f hfI, γ, monHom_mem_gradedPiece_totDeg e c hfγ,
      (initForm_monHom ω e c hc f).symm⟩
  · rintro ⟨f', hf'I, γ, hf'γ, rfl⟩
    refine ⟨initForm (ω ∘ e) (monInv e c f'),
      ⟨monInv e c f', map_le_iff.1 (map_monInv_le e c hc I hI) f' hf'I, γ,
        monHom_mem_gradedPiece_totDeg e⁻¹ _ hf'γ, rfl⟩, ?_⟩
    rw [← initForm_monHom ω e c hc, monHom_monInv e c hc]

omit [Fintype σ] in
/-- The initial ideal `initIdeal w ω I`, defined as the `ℂ`-span of `initSet w ω I`, is the ideal
generated by `initSet w ω I`. -/
theorem initIdeal_eq_span {G : Type*} (w : σ → G →₀ ℤ) (ω : σ → ℕ)
    (I : Ideal (MvPolynomial σ ℂ)) : initIdeal w ω I = Ideal.span (initSet w ω I) := by
  apply le_antisymm
  · intro x hx
    have hle : Submodule.span ℂ (initSet w ω I) ≤
        (Ideal.span (initSet w ω I)).restrictScalars ℂ :=
      Submodule.span_le.2 Ideal.subset_span
    exact hle hx
  · exact Ideal.span_le.2 fun x hx => Submodule.subset_span hx

/-- **(A3) without the homogeneity of `I`**: for nonzero scalars `c` with
`I.map (monHom e c) ≤ I` and every weight `ω`, `monHom e c` maps the limit of `ω ∘ e` onto the
limit of `ω` (`initIdeal_eq_span`, `Ideal.map_span`, `image_initSet`). -/
theorem limit_map_monHom (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : I.map (monHom e c) ≤ I) (ω : σ → ℕ) :
    (limit (ω ∘ e) I).map (monHom e c) = limit ω I := by
  rw [limit, limit, initIdeal_eq_span, initIdeal_eq_span, Ideal.map_span,
    image_initSet ω e c hc I hI]

end Limits

/-! ### The frame grading and the automorphism `φ_e` of the lattice -/

section Frame

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `frameWt F k = t_k` for `k ∈ upper`. -/
theorem frameWt_of_mem {F : Frame σ} {k : σ} (hk : k ∈ F.upper) :
    frameWt F k = Finsupp.single (some k) 1 :=
  if_pos hk

/-- `frameWt F k = c - t_{δ k}` for `k ∉ upper`. -/
theorem frameWt_of_not_mem {F : Frame σ} {k : σ} (hk : k ∉ F.upper) :
    frameWt F k = Finsupp.single none 1 - Finsupp.single (some (F.δ k)) 1 :=
  if_neg hk

/-- For `k ∉ upper`, the other coordinate `δ k` of its box lies in `upper` (`Frame.mem_upper`). -/
theorem δ_mem_of_not_mem (F : Frame σ) {k : σ} (hk : k ∉ F.upper) : F.δ k ∈ F.upper := by
  by_contra h
  exact hk ((F.mem_upper k).2 h)

/-- **The characters of the two coordinates of a box have the sum `c`**:
`frameWt F k + frameWt F (δ k) = c` (`frameWt_of_mem`, `frameWt_of_not_mem`, `Frame.δ_δ`). -/
theorem frameWt_add_δ (F : Frame σ) (k : σ) :
    frameWt F k + frameWt F (F.δ k) = Finsupp.single none 1 := by
  by_cases hk : k ∈ F.upper
  · rw [frameWt_of_mem hk, frameWt_of_not_mem ((F.mem_upper k).1 hk), F.δ_δ]
    abel
  · rw [frameWt_of_not_mem hk, frameWt_of_mem (δ_mem_of_not_mem F hk)]
    abel

/-- If `e` commutes with `δ`, so does `e⁻¹`. -/
theorem inv_comm (F : Frame σ) {e : Equiv.Perm σ} (he : ∀ k, F.δ (e k) = e (F.δ k)) :
    ∀ k, F.δ (e⁻¹ k) = e⁻¹ (F.δ k) := by
  intro k
  apply e.injective
  rw [← he]
  simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]

/-- An element of the geometric Weyl group of the frame commutes with `δ`
(`Subgroup.mem_centralizer_iff`). -/
theorem comm_of_mem {F : Frame σ} {I : Ideal (MvPolynomial σ ℂ)} {e : Equiv.Perm σ}
    (he : e ∈ frameSymm F I) : ∀ k, F.δ (e k) = e (F.δ k) := by
  have h := Subgroup.mem_centralizer_iff.1 (Subgroup.mem_inf.1 he).2 F.δ (Set.mem_singleton _)
  intro k
  exact congrArg (fun f : Equiv.Perm σ => f k) h

/-- A permutation that commutes with `δ` maps transversals to transversals. -/
theorem isTransversal_map (F : Frame σ) {e : Equiv.Perm σ} (he : ∀ k, F.δ (e k) = e (F.δ k))
    {A : Finset σ} (hA : IsTransversal F A) : IsTransversal F (A.map e.toEmbedding) := by
  intro k
  have h : F.δ (e.symm k) = e.symm (F.δ k) := inv_comm F he k
  simp only [Finset.mem_map_equiv]
  rw [← h]
  exact hA _

/-- **A frame weight composed with `e`**: for `e` commuting with `δ`, `ω ∘ e` is a frame weight
exactly when `ω` is, with the same constant `κ`. -/
theorem isFrameWeight_comp_iff (F : Frame σ) {e : Equiv.Perm σ}
    (he : ∀ k, F.δ (e k) = e (F.δ k)) (ω : σ → ℕ) :
    IsFrameWeight F (ω ∘ e) ↔ IsFrameWeight F ω := by
  constructor
  · rintro ⟨κ, h⟩
    refine ⟨κ, fun k => ?_⟩
    have h1 := h (e⁻¹ k)
    simp only [Function.comp_apply, ← he, Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h1
    exact h1
  · rintro ⟨κ, h⟩
    refine ⟨κ, fun k => ?_⟩
    simp only [Function.comp_apply, ← he]
    exact h (e k)

/-- The images of the basis vectors under `φ_e` (`latticeMap`): `c ↦ c`,
`t_k ↦ frameWt F (e k)` for `k ∈ upper` and `t_k ↦ t_k` for the other `k`. -/
def latticeImg (F : Frame σ) (e : Equiv.Perm σ) : Option σ → Option σ →₀ ℤ
  | none => Finsupp.single none 1
  | some k => if k ∈ F.upper then frameWt F (e k) else Finsupp.single (some k) 1

/-- **The homomorphism `φ_e` of the lattice `Option σ →₀ ℤ`** (`φ_e` and `latticeMap` are our
names): the `ℤ`-linear map with the values `latticeImg F e` on the basis vectors. -/
def latticeMap (F : Frame σ) (e : Equiv.Perm σ) : (Option σ →₀ ℤ) →ₗ[ℤ] (Option σ →₀ ℤ) :=
  Finsupp.linearCombination ℤ (latticeImg F e)

/-- `φ_e (n • e_b) = n • latticeImg F e b` (`Finsupp.linearCombination_single`). -/
theorem latticeMap_single (F : Frame σ) (e : Equiv.Perm σ) (b : Option σ) (n : ℤ) :
    latticeMap F e (Finsupp.single b n) = n • latticeImg F e b :=
  Finsupp.linearCombination_single ℤ n b

/-- **`φ_e` on the frame grading**: for `e` commuting with `δ`,
`φ_e (frameWt F k) = frameWt F (e k)` for every coordinate `k`. For `k ∉ upper` this is
`c - frameWt F (e (δ k)) = c - frameWt F (δ (e k)) = frameWt F (e k)` (`frameWt_add_δ`). -/
theorem latticeMap_frameWt (F : Frame σ) {e : Equiv.Perm σ} (he : ∀ k, F.δ (e k) = e (F.δ k))
    (k : σ) : latticeMap F e (frameWt F k) = frameWt F (e k) := by
  by_cases hk : k ∈ F.upper
  · rw [frameWt_of_mem hk, latticeMap_single, one_smul]
    simp only [latticeImg, if_pos hk]
  · rw [frameWt_of_not_mem hk, map_sub, latticeMap_single, latticeMap_single, one_smul, one_smul]
    simp only [latticeImg, if_pos (δ_mem_of_not_mem F hk)]
    rw [← he, ← frameWt_add_δ F (e k)]
    abel

/-- **`φ_{e⁻¹}` is a left inverse of `φ_e`** for `e` commuting with `δ`. On the basis vectors:
`φ_{e⁻¹}(c) = c`, `φ_{e⁻¹}(frameWt F (e k)) = frameWt F k = t_k` for `k ∈ upper`
(`latticeMap_frameWt` for `e⁻¹`), and `φ_{e⁻¹}(t_k) = t_k` for the other `k`. -/
theorem latticeMap_inv_comp (F : Frame σ) {e : Equiv.Perm σ}
    (he : ∀ k, F.δ (e k) = e (F.δ k)) :
    (latticeMap F e⁻¹).comp (latticeMap F e) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro b n
  rw [LinearMap.comp_apply, latticeMap_single, map_zsmul, LinearMap.id_apply,
    ← Finsupp.smul_single_one b n]
  congr 1
  cases b with
  | none =>
    simp only [latticeImg]
    rw [latticeMap_single, one_smul]
    simp only [latticeImg]
  | some k =>
    by_cases hk : k ∈ F.upper
    · simp only [latticeImg, if_pos hk]
      rw [latticeMap_frameWt F (inv_comm F he)]
      simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
      exact frameWt_of_mem hk
    · simp only [latticeImg, if_neg hk]
      rw [latticeMap_single, one_smul]
      simp only [latticeImg, if_neg hk]

/-- **The automorphism `φ_e` of the lattice** for `e` commuting with `δ`: `latticeMap F e`, with
inverse `latticeMap F e⁻¹` (`latticeMap_inv_comp` for `e` and for `e⁻¹`). -/
def latticeEquiv (F : Frame σ) (e : Equiv.Perm σ) (hδ : ∀ k, F.δ (e k) = e (F.δ k)) :
    (Option σ →₀ ℤ) ≃+ (Option σ →₀ ℤ) :=
  (LinearEquiv.ofLinearMap (latticeMap F e) (latticeMap F e⁻¹)
    (by
      have h := latticeMap_inv_comp F (inv_comm F hδ)
      rwa [inv_inv] at h)
    (latticeMap_inv_comp F hδ)).toAddEquiv

/-- `latticeEquiv F e hδ (frameWt F k) = frameWt F (e k)` (`latticeMap_frameWt`). -/
theorem latticeEquiv_frameWt (F : Frame σ) {e : Equiv.Perm σ}
    (hδ : ∀ k, F.δ (e k) = e (F.δ k)) (k : σ) :
    latticeEquiv F e hδ (frameWt F k) = frameWt F (e k) :=
  latticeMap_frameWt F hδ k

omit [Fintype σ] [DecidableEq σ] in
/-- The weight of a monomial for `ρ ∘ w` is `ρ` of its weight for `w`, for an additive
automorphism `ρ` (`Finsupp.weight_apply`, `map_finsuppSum`, `map_nsmul`). -/
theorem weight_comp_addEquiv {G : Type*} (w : σ → G →₀ ℤ) (ρ : (G →₀ ℤ) ≃+ (G →₀ ℤ))
    (d : σ →₀ ℕ) : Finsupp.weight (fun m => ρ (w m)) d = ρ (Finsupp.weight w d) := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, map_finsuppSum]
  simp only [map_nsmul]

omit [Fintype σ] [DecidableEq σ] in
/-- The component of degree `γ` for `ρ ∘ w` is the component of degree `ρ⁻¹ γ` for `w`, for an
additive automorphism `ρ` (`weight_comp_addEquiv`). -/
theorem component_comp_addEquiv {G : Type*} (w : σ → G →₀ ℤ) (ρ : (G →₀ ℤ) ≃+ (G →₀ ℤ))
    (γ : G →₀ ℤ) (f : MvPolynomial σ ℂ) :
    weightedHomogeneousComponent (fun m => ρ (w m)) γ f =
      weightedHomogeneousComponent w (ρ.symm γ) f := by
  classical
  ext d
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent,
    weight_comp_addEquiv]
  have h : ρ (Finsupp.weight w d) = γ ↔ Finsupp.weight w d = ρ.symm γ :=
    ⟨fun h => by rw [← h, ρ.symm_apply_apply], fun h => by rw [h, ρ.apply_symm_apply]⟩
  by_cases h1 : Finsupp.weight w d = ρ.symm γ
  · rw [if_pos (h.2 h1), if_pos h1]
  · rw [if_neg (fun h2 => h1 (h.1 h2)), if_neg h1]

/-- **Homogeneity for the frame grading under `monHom e c`**: for `e` commuting with `δ` and
nonzero scalars `c`, an ideal `J` is homogeneous for `frameWt F` exactly when `J.map (monHom e c)`
is. The `frameWt F`-component of degree `γ` of `monHom e c f` is `monHom e c` of the
`frameWt F`-component of degree `φ_e⁻¹ γ` of `f` (`component_monHom`, `latticeEquiv_frameWt`,
`component_comp_addEquiv`), and `monHom e c` is bijective (`monHom_surjective`,
`monHom_injective`). -/
theorem isHomogeneousIdeal_map_iff (F : Frame σ) {e : Equiv.Perm σ}
    (he : ∀ k, F.δ (e k) = e (F.δ k)) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0)
    (J : Ideal (MvPolynomial σ ℂ)) :
    IsHomogeneousIdeal (frameWt F) (J.map (monHom e c)) ↔ IsHomogeneousIdeal (frameWt F) J := by
  have hfun : frameWt F ∘ e = fun m => latticeEquiv F e he (frameWt F m) :=
    funext fun m => (latticeEquiv_frameWt F he m).symm
  have key : ∀ γ f, weightedHomogeneousComponent (frameWt F) γ (monHom e c f) =
      monHom e c (weightedHomogeneousComponent (frameWt F) ((latticeEquiv F e he).symm γ) f) := by
    intro γ f
    rw [component_monHom, hfun, component_comp_addEquiv]
  have hsurj := monHom_surjective e c hc
  constructor
  · intro hJ' f hf γ
    have h := hJ' _ (Ideal.mem_map_of_mem _ hf) (latticeEquiv F e he γ)
    rw [key, AddEquiv.symm_apply_apply] at h
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1 h
    rwa [monHom_injective e c hc hyx] at hy
  · intro hJ g hg γ
    obtain ⟨f, hf, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1 hg
    rw [key]
    exact Ideal.mem_map_of_mem _ (hJ f hf _)

end Frame

/-! ### The multidegree under `monHom e c` -/

section Multidegree

variable {σ G : Type*} [Fintype σ]

omit [Fintype σ] in
/-- **Two mutually inverse algebra maps between two ideals that exchange two gradings give equal
Hilbert functions**: `hilb_eq_of_maps` (`GenMonSymmLemmas.lean`) for two ideals, with the same
proof (`Window.ToolsAux.gradedMap`). -/
theorem hilb_eq_of_maps₂ (w₁ w₂ : σ → G →₀ ℤ) (I J : Ideal (MvPolynomial σ ℂ))
    (Φ Ψ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ)
    (hΦ : ∀ v, IsWeightedHomogeneous w₂ (Φ (X v)) (w₁ v))
    (hΨ : ∀ v, IsWeightedHomogeneous w₁ (Ψ (X v)) (w₂ v))
    (hΦI : ∀ f ∈ I, Φ f ∈ J) (hΨJ : ∀ f ∈ J, Ψ f ∈ I)
    (hΨΦ : ∀ f, Ψ (Φ f) = f) (hΦΨ : ∀ f, Φ (Ψ f) = f) :
    hilb w₁ I = hilb w₂ J := by
  funext γ
  unfold hilb
  refine (LinearEquiv.ofLinearMap (Window.ToolsAux.gradedMap w₁ w₂ I J Φ hΦ hΦI γ)
    (Window.ToolsAux.gradedMap w₂ w₁ J I Ψ hΨ hΨJ γ) ?_ ?_).finrank_eq
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun g => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply,
      Window.ToolsAux.gradedMap_mk]
    congr 1
    exact Subtype.ext (hΦΨ g)
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun f => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply,
      Window.ToolsAux.gradedMap_mk]
    congr 1
    exact Subtype.ext (hΨΦ f)

omit [Fintype σ] in
/-- **The Hilbert function of `J.map (monHom e c)`**: for nonzero scalars `c` and an additive
automorphism `ρ` of the lattice of weights with `w (e m) = ρ (w m)`,
`hilb w (J.map (monHom e c)) (ρ γ) = hilb w J γ`. By `hilb_eq_of_maps₂` with `monHom e c` and
`monInv e c`, `hilb w (J.map (monHom e c)) = hilb (w ∘ e) J`, and the graded piece of degree `ρ γ`
for `w ∘ e` is the graded piece of degree `γ` for `w` (`gradedPiece_eq`,
`weight_comp_addEquiv`). -/
theorem hilb_map_monHom (w : σ → G →₀ ℤ) (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0)
    (J : Ideal (MvPolynomial σ ℂ)) (ρ : (G →₀ ℤ) ≃+ (G →₀ ℤ)) (hw : ∀ m, w (e m) = ρ (w m))
    (γ : G →₀ ℤ) : hilb w (J.map (monHom e c)) (ρ γ) = hilb w J γ := by
  have h1 : hilb (fun m => w (e m)) J = hilb w (J.map (monHom e c)) := by
    refine hilb_eq_of_maps₂ _ _ _ _ (monHom e c) (monInv e c) (fun v => ?_) (fun v => ?_)
      (fun f hf => Ideal.mem_map_of_mem _ hf) (fun f hf => ?_) (monInv_monHom e c hc)
      (monHom_monInv e c hc)
    · exact monHom_X_isWeightedHomogeneous w e c v
    · rw [monInv, monHom_X]
      have h := (isWeightedHomogeneous_C (fun m => w (e m)) (c (e⁻¹ v))⁻¹).mul
        (isWeightedHomogeneous_X ℂ (fun m => w (e m)) (e⁻¹ v))
      rwa [zero_add, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
    · obtain ⟨g, hg, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (monHom_surjective e c hc)).1 hf
      rwa [monInv_monHom e c hc]
  rw [← congrFun h1 (ρ γ)]
  unfold hilb
  refine StairTC.finrank_quot_comap_congr (gradedPiece_eq _ _ _ _ fun d => ?_) _
  simp only [hw, weight_comp_addEquiv]
  exact ρ.injective.eq_iff

/-- **The `K`-polynomial of `J.map (monHom e c)`**: under the hypotheses of `hilb_map_monHom`,
`kPoly w (J.map (monHom e c)) (ρ γ) = kPoly w J γ`. The sum over the subsets `T` of the
coordinates is reindexed by `T ↦ e(T)`, and `ρ γ - Σ_{m ∈ T} w (e m) = ρ (γ - Σ_{m ∈ T} w m)`. -/
theorem kPoly_map_monHom (w : σ → G →₀ ℤ) (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0)
    (J : Ideal (MvPolynomial σ ℂ)) (ρ : (G →₀ ℤ) ≃+ (G →₀ ℤ)) (hw : ∀ m, w (e m) = ρ (w m))
    (γ : G →₀ ℤ) : kPoly w (J.map (monHom e c)) (ρ γ) = kPoly w J γ := by
  unfold kPoly
  rw [Finset.powerset_univ]
  refine (Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun T => ?_).symm
  rw [Equiv.finsetCongr_apply, Finset.card_map, Finset.sum_map, Equiv.coe_toEmbedding]
  have h : ρ γ - ∑ m ∈ T, w (e m) = ρ (γ - ∑ m ∈ T, w m) := by
    rw [map_sub, map_sum]
    simp only [hw]
  rw [h, hilb_map_monHom w e c hc J ρ hw]

/-- **The moments of `J.map (monHom e c)`**: under the hypotheses of `hilb_map_monHom`,
`kMoment w (J.map (monHom e c)) k = linMap ρ (kMoment w J k)` (`kPoly_map_monHom`, `linMap_lin`,
`AddMonoidHom.map_finsum_of_injective`, `finsum_eq_of_bijective`). -/
theorem kMoment_map_monHom (w : σ → G →₀ ℤ) (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0)
    (J : Ideal (MvPolynomial σ ℂ)) (ρ : (G →₀ ℤ) ≃+ (G →₀ ℤ)) (hw : ∀ m, w (e m) = ρ (w m))
    (k : ℕ) : kMoment w (J.map (monHom e c)) k = linMap ρ.toAddMonoidHom (kMoment w J k) := by
  unfold kMoment
  have hF := linMap_injective_of_bijective ρ.toAddMonoidHom ρ.bijective
  have h1 := AddMonoidHom.map_finsum_of_injective
    (linMap ρ.toAddMonoidHom : MvPolynomial G ℚ →+ MvPolynomial G ℚ) hF
    (fun γ => (kPoly w J γ : ℚ) • lin γ ^ k)
  refine Eq.trans ?_ h1.symm
  refine (finsum_eq_of_bijective ρ ρ.bijective fun γ => ?_).symm
  show linMap ρ.toAddMonoidHom ((kPoly w J γ : ℚ) • lin γ ^ k) =
    (kPoly w (J.map (monHom e c)) (ρ γ) : ℚ) • lin (ρ γ) ^ k
  rw [map_smul, map_pow, linMap_lin, kPoly_map_monHom w e c hc J ρ hw]
  rfl

variable [DecidableEq σ]

/-- **The multidegree of `J.map (monHom e c)`**: for nonzero scalars `c` and an additive
automorphism `ρ` of the lattice of weights with `w (e m) = ρ (w m)` for every coordinate `m`,
`mdeg w (J.map (monHom e c)) = linMap ρ (mdeg w J)` for every ideal `J`. The moments correspond by
the injective map `linMap ρ` (`kMoment_map_monHom`, `linMap_injective_of_bijective`), so the least
index of a nonzero moment is the same (`mdeg_eq_of_moments`). -/
theorem mdeg_map_monHom (w : σ → G →₀ ℤ) (e : Equiv.Perm σ) (c : σ → ℂ) (hc : ∀ m, c m ≠ 0)
    (J : Ideal (MvPolynomial σ ℂ)) (ρ : (G →₀ ℤ) ≃+ (G →₀ ℤ)) (hw : ∀ m, w (e m) = ρ (w m)) :
    mdeg w (J.map (monHom e c)) = linMap ρ.toAddMonoidHom (mdeg w J) := by
  classical
  have hF := linMap_injective_of_bijective ρ.toAddMonoidHom ρ.bijective
  have hmom := kMoment_map_monHom w e c hc J ρ hw
  by_cases h : ∃ k, kMoment w J k ≠ 0
  · have hc0 := Nat.find_spec h
    have hlt : ∀ k < Nat.find h, kMoment w J k = 0 := fun k hk => not_not.mp (Nat.find_min h hk)
    rw [mdeg_eq_of_moments w J (Nat.find h) hlt hc0,
      mdeg_eq_of_moments w (J.map (monHom e c)) (Nat.find h), map_smul, hmom]
    · intro k hk
      rw [hmom, hlt k hk, map_zero]
    · rw [hmom]
      exact (map_ne_zero_iff _ hF).2 hc0
  · have h' : ¬ ∃ k, kMoment w (J.map (monHom e c)) k ≠ 0 := by
      rintro ⟨k, hk⟩
      apply hk
      rw [hmom]
      simp only [ne_eq, not_exists, not_not] at h
      rw [h k, map_zero]
    rw [mdeg, dif_neg h', mdeg, dif_neg h, map_zero]

end Multidegree

/-! ### Evaluation of the products of a Stanley expansion -/

section Evaluation

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The point `c = 1`, `t_k = 1` for `k ∈ T`, `t_k = 0` for `k ∉ T` of `ℚ^{Option σ}`. -/
def evalPt (T : Finset σ) : Option σ → ℚ
  | none => 1
  | some k => if k ∈ T then 1 else 0

/-- **The linear forms of the frame grading at `evalPt T`**: for a transversal `T`, the linear form
of `frameWt F k` has the value `1` at `evalPt T` when `k ∈ T`, and `0` otherwise. For `k ∉ upper`
the value is `1 - [δ k ∈ T]`, and `δ k ∈ T` exactly when `k ∉ T`. -/
theorem eval_lin_frameWt (F : Frame σ) {T : Finset σ} (hT : IsTransversal F T) (k : σ) :
    eval (evalPt T) (lin (frameWt F k)) = if k ∈ T then 1 else 0 := by
  by_cases hk : k ∈ F.upper
  · rw [frameWt_of_mem hk, JackPoly.lin_single_one, eval_X]
    rfl
  · rw [frameWt_of_not_mem hk, JackPoly.lin_sub, JackPoly.lin_single_one, JackPoly.lin_single_one,
      map_sub, eval_X, eval_X]
    simp only [evalPt]
    by_cases hkT : k ∈ T
    · have h : F.δ k ∉ T := (hT k).1 hkT
      simp [hkT, h]
    · have h : F.δ k ∈ T := by
        by_contra h
        exact hkT ((hT k).2 h)
      simp [hkT, h]

/-- The product of the linear forms of the frame grading over `A` has the value `1` at `evalPt T`
when `A ⊆ T`, and `0` otherwise (`eval_lin_frameWt`, `Finset.prod_boole`). -/
theorem eval_prod_lin_frameWt (F : Frame σ) {T : Finset σ} (hT : IsTransversal F T)
    (A : Finset σ) :
    eval (evalPt T) (∏ k ∈ A, lin (frameWt F k)) = if ∀ k ∈ A, k ∈ T then 1 else 0 := by
  rw [map_prod]
  simp only [eval_lin_frameWt F hT]
  rw [Finset.prod_boole]
  congr 1

/-- Two transversals `A ⊆ T` are equal: for `k ∈ T \ A`, `δ k ∈ A ⊆ T`, which contradicts
`k ∈ T`. -/
theorem eq_of_subset (F : Frame σ) {A T : Finset σ} (hA : IsTransversal F A)
    (hT : IsTransversal F T) (h : ∀ k ∈ A, k ∈ T) : A = T := by
  ext k
  refine ⟨h k, fun hkT => ?_⟩
  by_contra hkA
  have h1 : F.δ k ∈ A := by
    by_contra h2
    exact hkA ((hA k).2 h2)
  exact (hT k).1 hkT (h _ h1)

/-- **The polynomial of an expansion at `evalPt T`**: if `s` is supported on the transversals and
`T` is a transversal, then `Σ_A s(A) ∏_{k ∈ A} lin(frameWt F k)` has the value `s(T)` at
`evalPt T` (`eval_prod_lin_frameWt`, `eq_of_subset`). -/
theorem eval_expansion (F : Frame σ) (s : Finset σ →₀ ℤ)
    (hs : ∀ A ∈ s.support, IsTransversal F A) {T : Finset σ} (hT : IsTransversal F T) :
    eval (evalPt T) (s.sum fun A n => (n : ℚ) • ∏ k ∈ A, lin (frameWt F k)) = s T := by
  rw [Finsupp.sum, map_sum]
  simp only [smul_eq_C_mul, map_mul, eval_C, eval_prod_lin_frameWt F hT]
  rw [Finset.sum_eq_single T]
  · rw [if_pos (fun k hk => hk), mul_one]
  · intro A hA hAT
    rw [if_neg (fun h => hAT (eq_of_subset F (hs A hA) hT h)), mul_zero]
  · intro hT'
    rw [Finsupp.notMem_support_iff.1 hT', Int.cast_zero, zero_mul]

end Evaluation

end ActionAux

open MonSymm ActionAux

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
/-- **(A3) holds** for every ideal `I`: for nonzero scalars `c` with `I.map (monHom e c) ≤ I` and
every weight `ω`, `(limit (ω ∘ e) I).map (monHom e c) = limit ω I` (`limit_map_monHom`, which does
not use the hypothesis that `I` is homogeneous for the total degree). -/
theorem limitMap_holds (I : Ideal (MvPolynomial σ ℂ)) : LimitMap I :=
  fun _ e c hc hI ω => limit_map_monHom e c hc I hI ω

/-- **(A3') holds** for every frame `F` and every ideal `I`: for `e` in the geometric Weyl group of
the frame, `ω ∘ e` is generic exactly when `ω` is. The frame weights correspond by
`isFrameWeight_comp_iff`. The limit of `ω` is the image of the limit of `ω ∘ e` under `monHom e c`
(`limit_map_monHom`), and homogeneity for the frame grading is preserved in both directions
(`isHomogeneousIdeal_map_iff`). -/
theorem genericComp_holds (F : Frame σ) (I : Ideal (MvPolynomial σ ℂ)) : GenericComp F I := by
  intro e he ω
  obtain ⟨c, hc, hI⟩ := (Subgroup.mem_inf.1 he).1
  have hδ := comm_of_mem he
  unfold IsGeneric
  rw [isFrameWeight_comp_iff F hδ ω, ← limit_map_monHom e c hc I hI ω,
    isHomogeneousIdeal_map_iff F hδ c hc]

/-- **(A4) holds** for every frame `F` and every ideal `I`: for `e` in the geometric Weyl group of
the frame, if `s` is a Stanley expansion of the limit of `ω ∘ e`, then `act e s` is a Stanley
expansion of the limit of `ω`. The genericity of `ω` is not used. The support of `act e s` consists
of the sets `e(A)`, `A` a transversal, which are transversals (`isTransversal_map`). The limit of
`ω` is the image of the limit of `ω ∘ e` under `monHom e c` (`limit_map_monHom`), so its multidegree
is `φ_e` applied to the multidegree of the limit of `ω ∘ e` (`mdeg_map_monHom` with
`latticeEquiv_frameWt`), and `φ_e (frameWt F k) = frameWt F (e k)` reindexes the sum
(`Finsupp.sum_mapDomain_index`, `Finset.prod_map`). -/
theorem expansionComp_holds (F : Frame σ) (I : Ideal (MvPolynomial σ ℂ)) : ExpansionComp F I := by
  intro e he ω s _ hs
  obtain ⟨c, hc, hI⟩ := (Subgroup.mem_inf.1 he).1
  have hδ := comm_of_mem he
  refine ⟨fun B hB => ?_, ?_⟩
  · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hB)
    exact isTransversal_map F hδ (hs.1 A hA)
  · rw [← limit_map_monHom e c hc I hI ω,
      mdeg_map_monHom (frameWt F) e c hc _ (latticeEquiv F e hδ)
        (fun m => (latticeEquiv_frameWt F hδ m).symm),
      hs.2, act, Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_smul])]
    simp only [map_finsuppSum, map_smul, map_prod, linMap_lin, AddEquiv.coe_toAddMonoidHom,
      latticeEquiv_frameWt F hδ]
    refine Finsupp.sum_congr fun A _ => ?_
    rw [Finset.prod_map]
    rfl

/-- **The Stanley expansion is unique** (`ExpansionUnique` holds for every frame `F`): two Stanley
expansions `s`, `s'` of the same ideal are equal. At a transversal `T`, evaluating the two equal
polynomials at `evalPt T` gives `s(T) = s'(T)` (`eval_expansion`). Outside the transversals both
vanish, since both are supported on the transversals. -/
theorem expansionUnique_holds (F : Frame σ) : ExpansionUnique F := by
  intro J s s' hs hs'
  ext T
  by_cases hT : IsTransversal F T
  · have h := congrArg (eval (evalPt T)) (hs.2.symm.trans hs'.2)
    rw [eval_expansion F s hs.1 hT, eval_expansion F s' hs'.1 hT] at h
    exact_mod_cast h
  · have h1 : s T = 0 := Finsupp.notMem_support_iff.1 fun h => hT (hs.1 T h)
    have h2 : s' T = 0 := Finsupp.notMem_support_iff.1 fun h => hT (hs'.1 T h)
    rw [h1, h2]

/-- **(A4') holds** for every frame `F` and every ideal `I`: the set of Stanley sums of the frame is
stable under the geometric Weyl group of the frame (`stanleySumsStable_of` with
`genericComp_holds` and `expansionComp_holds`). -/
theorem stanleySumsStable (F : Frame σ) (I : Ideal (MvPolynomial σ ℂ)) : StanleySumsStable F I :=
  stanleySumsStable_of F I (genericComp_holds F I) (expansionComp_holds F I)

end

end FrameSums

end UnionCorr
