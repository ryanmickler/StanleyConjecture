import StanleyConj.WindowDefs

/-!
# Lemma 4.1 of `window_germ_note.tex`, for subschemes: the vertex space of a cone.

This file proves `VertexLemma` (`WindowDefs.lean`): for a cone `C`, the set `Vert(C)` of the
translations that preserve its ideal is a linear subspace, and a linear isomorphism that maps
`C × B` onto `C' × B'` induces an isomorphism `A/Vert(C) ≅ A'/Vert(C')`. The proof is elementary.

**Sources.** `stanley/hidden_structure_2/window_germ_note.tex` (ours, note of 8 December 2026),
Lemma 4.1.

All identities between substitutions are checked by evaluation at points (`MvPolynomial.funext`,
since `ℂ` is infinite): `transl v` evaluates at `x + v`, `pullLin Θ` at `Θ x`, and the scaling
`scale c` (`X m ↦ c X m`) at `c • x`.
-/

open MvPolynomial Geo

/- `Mathlib.Algebra.MvPolynomial.Monad` (imported through `JackLimitMain.lean`) makes
`aeval_eq_bind₁` a `simp` lemma; the proofs below keep `aeval`. -/
attribute [-simp] MvPolynomial.aeval_eq_bind₁ MvPolynomial.eval₂Hom_C_eq_bind₁
  MvPolynomial.eval₂Hom_eq_bind₂ MvPolynomial.aeval_id_eq_join₁ MvPolynomial.eval₂Hom_id_X_eq_join₂

namespace UnionCorr

noncomputable section

namespace Window

namespace VertexAux

/-- Evaluating `aeval g f` at `x` evaluates `f` at the values of the `g m` at `x`. -/
lemma eval_aeval {σ τ : Type*} (x : σ → ℂ) (g : τ → MvPolynomial σ ℂ) (f : MvPolynomial τ ℂ) :
    eval x (aeval g f) = eval (fun m => eval x (g m)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

/-- Translation by `v` evaluates at `x + v`. -/
lemma eval_transl {σ : Type*} (v x : σ → ℂ) (f : MvPolynomial σ ℂ) :
    eval x (transl v f) = eval (x + v) f := by
  have h : (fun m => eval x (X m + C (v m))) = x + v := by
    funext m
    simp
  rw [transl, eval_aeval, h]

/-- The substitution `X m ↦ c X m`, that is `f ↦ f(c ·)`. -/
def scale {σ : Type*} (c : ℂ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun m => C c * X m

/-- The substitution `scale c` evaluates at `c • x`. -/
lemma eval_scale {σ : Type*} (c : ℂ) (x : σ → ℂ) (f : MvPolynomial σ ℂ) :
    eval x (scale c f) = eval (c • x) f := by
  have h : (fun m => eval x (C c * X m)) = c • x := by
    funext m
    simp
  rw [scale, eval_aeval, h]

/-- `scale c` multiplies a monomial of degree `n` by `c ^ n`. -/
lemma scale_monomial {σ : Type*} (c : ℂ) (u : σ →₀ ℕ) (a : ℂ) :
    scale c (monomial u a) = c ^ u.degree • monomial u a := by
  apply MvPolynomial.funext
  intro x
  rw [eval_scale, smul_eval, eval_monomial, eval_monomial]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finsupp.prod_mul, Finsupp.degree_apply]
  simp only [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  ring

/-- `scale c` multiplies the homogeneous component of degree `k` by `c ^ k`. -/
lemma homogeneousComponent_scale {σ : Type*} (c : ℂ) (k : ℕ) (f : MvPolynomial σ ℂ) :
    homogeneousComponent k (scale c f) = c ^ k • homogeneousComponent k f := by
  induction f using MvPolynomial.induction_on' with
  | monomial u a =>
    have hmem : monomial u a ∈ homogeneousSubmodule σ ℂ u.degree :=
      (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial _ rfl)
    rw [scale_monomial, map_smul, homogeneousComponent_of_mem hmem]
    split_ifs with h
    · rw [h]
    · simp
  | add p q hp hq => simp only [map_add, hp, hq, smul_add]

/-- A cone ideal is stable under `scale c`. -/
lemma scale_mem {σ : Type*} {J : Ideal (MvPolynomial σ ℂ)} (hJ : IsConeIdeal J) (c : ℂ)
    {f : MvPolynomial σ ℂ} (hf : f ∈ J) : scale c f ∈ J := by
  rw [← sum_homogeneousComponent (scale c f)]
  refine J.sum_mem fun k _ => ?_
  rw [homogeneousComponent_scale, smul_eq_C_mul]
  exact J.mul_mem_left _ (hJ f hf k)

/-- Translation by `0` is the identity. -/
lemma transl_zero {σ : Type*} (f : MvPolynomial σ ℂ) : transl 0 f = f :=
  MvPolynomial.funext fun x => by rw [eval_transl, add_zero]

/-- Translation by `v + w` is translation by `w` followed by translation by `v`. -/
lemma transl_add {σ : Type*} (v w : σ → ℂ) (f : MvPolynomial σ ℂ) :
    transl (v + w) f = transl v (transl w f) :=
  MvPolynomial.funext fun x => by rw [eval_transl, eval_transl, eval_transl, add_assoc]

/-- For `t ≠ 0`, translation by `t • v` is `scale t⁻¹ ∘ transl v ∘ scale t`. -/
lemma transl_smul {σ : Type*} {t : ℂ} (ht : t ≠ 0) (v : σ → ℂ) (f : MvPolynomial σ ℂ) :
    transl (t • v) f = scale t⁻¹ (transl v (scale t f)) :=
  MvPolynomial.funext fun x => by
    rw [eval_transl, eval_scale, eval_transl, eval_scale, smul_add, smul_inv_smul₀ ht]

/-- If `Q ∘ P = id`, then `Q` maps the extension of `I` along `P` into `I`. -/
lemma mem_of_mem_map {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (P : A →ₐ[ℂ] B) (Q : B →ₐ[ℂ] A) (hQP : ∀ a, Q (P a) = a) (I : Ideal A) {b : B}
    (hb : b ∈ I.map P) : Q b ∈ I := by
  have hle : I.map P ≤ I.comap Q :=
    Ideal.map_le_iff_le_comap.mpr fun a ha => by
      show Q (P a) ∈ I
      rw [hQP]
      exact ha
  exact hle hb

/-- `rename Sum.inl` has the left inverse sending the variables of `β` to `0`. -/
lemma elim_rename_inl {σ β : Type*} (f : MvPolynomial σ ℂ) :
    aeval (Sum.elim X 0 : σ ⊕ β → MvPolynomial σ ℂ) (rename Sum.inl f) = f := by
  rw [aeval_rename]
  exact aeval_X_left_apply f

/-- Translation by `v` of a polynomial `f` in the coordinates `σ`, viewed in `σ ⊕ β`, is the
translation of `f` by the restriction `v ∘ Sum.inl`, viewed in `σ ⊕ β`. -/
lemma transl_rename_inl {σ β : Type*} (v : σ ⊕ β → ℂ) (f : MvPolynomial σ ℂ) :
    transl v (rename Sum.inl f) = rename Sum.inl (transl (v ∘ Sum.inl) f) :=
  MvPolynomial.funext fun x => by
    rw [eval_transl, eval_rename, eval_rename, eval_transl]
    rfl

/-- The vertex set of an extension along `rename Sum.inl`. -/
lemma vertSet_map_inl {σ β : Type*} (J : Ideal (MvPolynomial σ ℂ)) :
    vertSet (J.map (rename (Sum.inl : σ → σ ⊕ β))) = {v | v ∘ Sum.inl ∈ vertSet J} := by
  ext v
  simp only [vertSet, Set.mem_setOf_eq]
  constructor
  · intro hv f hf
    have h1 : rename (Sum.inl : σ → σ ⊕ β) (transl (v ∘ Sum.inl) f) ∈
        J.map (rename (Sum.inl : σ → σ ⊕ β)) := by
      rw [← transl_rename_inl]
      exact hv _ (Ideal.mem_map_of_mem _ hf)
    have h2 := mem_of_mem_map (rename (Sum.inl : σ → σ ⊕ β))
      (aeval (Sum.elim X 0 : σ ⊕ β → MvPolynomial σ ℂ)) elim_rename_inl J h1
    rwa [elim_rename_inl] at h2
  · intro hv f hf
    have hle : J.map (rename (Sum.inl : σ → σ ⊕ β)) ≤
        (J.map (rename (Sum.inl : σ → σ ⊕ β))).comap (transl v) :=
      Ideal.map_le_iff_le_comap.mpr fun g hg => by
        rw [Ideal.mem_comap, Ideal.mem_comap, transl_rename_inl]
        exact Ideal.mem_map_of_mem _ (hv g hg)
    exact hle hf

/-- The coordinate form of a linear map on `τ → ℂ`. -/
lemma linear_apply_eq_sum {τ τ' : Type*} [Fintype τ] [DecidableEq τ]
    (A : (τ → ℂ) →ₗ[ℂ] (τ' → ℂ)) (x : τ → ℂ) (j : τ') :
    A x j = ∑ i, A (Pi.single i 1) j * x i := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : τ → ℂ) := by
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  simp [map_sum, Finset.sum_apply, mul_comm]

/-- `pullLin A` evaluates at `A x`. -/
lemma eval_pullLin {τ τ' : Type*} [Fintype τ] [DecidableEq τ]
    (A : (τ → ℂ) →ₗ[ℂ] (τ' → ℂ)) (x : τ → ℂ) (f : MvPolynomial τ' ℂ) :
    eval x (pullLin A f) = eval (A x) f := by
  have h : (fun j => eval x (∑ i, C (A (Pi.single i 1) j) * X i)) = A x := by
    funext j
    simp [linear_apply_eq_sum A x j]
  rw [pullLin, eval_aeval, h]

/-- `pullLin Θ.symm (pullLin Θ f) = f` for a linear isomorphism `Θ`. -/
lemma pullLin_symm_pullLin {τ τ' : Type*} [Fintype τ] [DecidableEq τ] [Fintype τ']
    [DecidableEq τ'] (Θ : (τ → ℂ) ≃ₗ[ℂ] (τ' → ℂ)) (f : MvPolynomial τ' ℂ) :
    pullLin Θ.symm.toLinearMap (pullLin Θ.toLinearMap f) = f :=
  MvPolynomial.funext fun x => by
    rw [eval_pullLin, eval_pullLin]
    simp

/-- `pullLin Θ (pullLin Θ.symm g) = g` for a linear isomorphism `Θ`. -/
lemma pullLin_pullLin_symm {τ τ' : Type*} [Fintype τ] [DecidableEq τ] [Fintype τ']
    [DecidableEq τ'] (Θ : (τ → ℂ) ≃ₗ[ℂ] (τ' → ℂ)) (g : MvPolynomial τ ℂ) :
    pullLin Θ.toLinearMap (pullLin Θ.symm.toLinearMap g) = g :=
  MvPolynomial.funext fun x => by
    rw [eval_pullLin, eval_pullLin]
    simp

/-- `pullLin Θ ∘ transl (Θ v) = transl v ∘ pullLin Θ`. -/
lemma pullLin_transl {τ τ' : Type*} [Fintype τ] [DecidableEq τ]
    (A : (τ → ℂ) →ₗ[ℂ] (τ' → ℂ)) (v : τ → ℂ) (f : MvPolynomial τ' ℂ) :
    pullLin A (transl (A v) f) = transl v (pullLin A f) :=
  MvPolynomial.funext fun x => by
    rw [eval_pullLin, eval_transl, eval_transl, eval_pullLin, map_add]

/-- Part (iii) of the vertex lemma (Lemma 4.1 of `window_germ_note.tex`): a linear isomorphism
`Θ` with `Θ^* K' = K` maps the vertex set of `K` onto the vertex set of `K'`. -/
lemma image_vertSet {τ τ' : Type*} [Fintype τ] [DecidableEq τ] [Fintype τ'] [DecidableEq τ']
    (K : Ideal (MvPolynomial τ ℂ)) (K' : Ideal (MvPolynomial τ' ℂ))
    (Θ : (τ → ℂ) ≃ₗ[ℂ] (τ' → ℂ)) (hK : K'.map (pullLin Θ.toLinearMap) = K) :
    Θ '' vertSet K = vertSet K' := by
  subst hK
  have hfwd : ∀ v, v ∈ vertSet (K'.map (pullLin Θ.toLinearMap)) → Θ v ∈ vertSet K' := by
    intro v hv f hf
    have h1 : pullLin Θ.toLinearMap (transl (Θ v) f) ∈ K'.map (pullLin Θ.toLinearMap) := by
      have := pullLin_transl Θ.toLinearMap v f
      rw [LinearEquiv.coe_coe] at this
      rw [this]
      exact hv _ (Ideal.mem_map_of_mem _ hf)
    have h2 := mem_of_mem_map _ _ (pullLin_symm_pullLin Θ) K' h1
    rwa [pullLin_symm_pullLin] at h2
  have hbwd : ∀ v, Θ v ∈ vertSet K' → v ∈ vertSet (K'.map (pullLin Θ.toLinearMap)) := by
    intro v hv g hg
    have hg' := mem_of_mem_map _ _ (pullLin_symm_pullLin Θ) K' hg
    rw [← pullLin_pullLin_symm Θ g]
    have := pullLin_transl Θ.toLinearMap v (pullLin Θ.symm.toLinearMap g)
    rw [LinearEquiv.coe_coe] at this
    rw [← this]
    exact Ideal.mem_map_of_mem _ (hv _ hg')
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hfwd v hv
  · intro hw
    refine ⟨Θ.symm w, hbwd _ ?_, Θ.apply_symm_apply w⟩
    rwa [Θ.apply_symm_apply]

/-- Part (i) of the vertex lemma: the vertex set of a cone ideal is a subspace. -/
def vertSubmodule {σ : Type*} (J : Ideal (MvPolynomial σ ℂ)) (hJ : IsConeIdeal J) :
    Submodule ℂ (σ → ℂ) where
  carrier := vertSet J
  zero_mem' := fun f hf => by rw [transl_zero]; exact hf
  add_mem' := fun {v w} hv hw f hf => by rw [transl_add]; exact hv _ (hw _ hf)
  smul_mem' := fun t v hv f hf => by
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, transl_zero]
      exact hf
    · rw [transl_smul ht]
      exact scale_mem hJ _ (hv _ (scale_mem hJ _ hf))

/-- The quotient by the pre-image of `V` under a surjection `r` is the quotient by `V`. -/
def quotComapEquiv {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (r : M →ₗ[ℂ] N) (hr : Function.Surjective r) (V : Submodule ℂ N) :
    (M ⧸ V.comap r) ≃ₗ[ℂ] (N ⧸ V) :=
  (Submodule.quotEquivOfEq _ _ (by rw [LinearMap.ker_comp, Submodule.ker_mkQ])).trans
    ((V.mkQ ∘ₗ r).quotKerEquivOfSurjective
      ((Submodule.mkQ_surjective V).comp hr))

end VertexAux

open VertexAux in
/-- Proof of `VertexLemma` (Lemma 4.1 of `window_germ_note.tex`, for subschemes), from
`vertSubmodule`, `vertSet_map_inl` and `image_vertSet`. -/
theorem vertexLemma : VertexLemma := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ _ _ J hJ
    exact ⟨vertSubmodule J hJ, rfl⟩
  · intro σ β _ _ _ _ J
    exact vertSet_map_inl J
  · intro τ τ' _ _ _ _ K K' Θ hK
    exact image_vertSet K K' Θ hK
  · intro σ β σ' β' _ _ _ _ _ _ _ _ J J' Θ hJ hJ' hmap
    refine ⟨vertSubmodule J hJ, vertSubmodule J' hJ', rfl, rfl, ⟨?_⟩⟩
    let r : (σ ⊕ β → ℂ) →ₗ[ℂ] (σ → ℂ) := LinearMap.funLeft ℂ ℂ Sum.inl
    let r' : (σ' ⊕ β' → ℂ) →ₗ[ℂ] (σ' → ℂ) := LinearMap.funLeft ℂ ℂ Sum.inl
    have hr : Function.Surjective r :=
      LinearMap.funLeft_surjective_of_injective _ _ _ Sum.inl_injective
    have hr' : Function.Surjective r' :=
      LinearMap.funLeft_surjective_of_injective _ _ _ Sum.inl_injective
    have hV : ((vertSubmodule J hJ).comap r : Set (σ ⊕ β → ℂ)) =
        vertSet (J.map (rename (Sum.inl : σ → σ ⊕ β))) := by
      rw [vertSet_map_inl]
      rfl
    have hV' : ((vertSubmodule J' hJ').comap r' : Set (σ' ⊕ β' → ℂ)) =
        vertSet (J'.map (rename (Sum.inl : σ' → σ' ⊕ β'))) := by
      rw [vertSet_map_inl]
      rfl
    have hΘ : ((vertSubmodule J hJ).comap r).map Θ.toLinearMap =
        (vertSubmodule J' hJ').comap r' := by
      apply SetLike.coe_injective
      rw [Submodule.map_coe, hV, hV']
      exact image_vertSet _ _ Θ hmap
    exact (quotComapEquiv r hr _).symm.trans
      ((Submodule.Quotient.equiv _ _ Θ hΘ).trans (quotComapEquiv r' hr' _))

end Window

end

end UnionCorr
