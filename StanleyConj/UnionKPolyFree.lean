import StanleyConj.GenTangentConeDefs

/-!
# Extension of an ideal by free coordinates

This file proves that the extension of an ideal by free coordinates has the product of the tangent
cone, and the same `K`-polynomial. The statements are elementary and no source is used. For an
ideal `J` of `ℂ[α]` and its extension `J ℂ[α ⊕ β]` (the ideal of `Z × ℂ^β` for the zero set `Z` of
`J`):

* `tangentConeIdeal_map_rename_inl`: the tangent cone of `Z × ℂ^β` at the origin is
  `TC_0 Z × ℂ^β`.
* `isHomogeneousIdeal_map_rename_inl`: homogeneity is kept.
* `kPoly_map_rename_inl`: the `K`-polynomial is unchanged (for a positive grading).
* `constantCoeff_map_rename_inl`: if the elements of `J` vanish at the origin, so do the elements
  of the extension.

Proofs (namespace `FreeAux`). Write the coordinates of `α` as `x` and those of `β` as `y`. For a
polynomial `G` in `α ⊕ β` and an exponent `b` of `y`, `sl b G` is the coefficient of `y^b` in `G`,
a polynomial in `x`. Then `G ∈ J ℂ[α ⊕ β]` if and only if `sl b G ∈ J` for every `b`
(`sl_mem_of_mem`, `mem_of_sl_mem`). The coefficient of `y^b` in the degree-`n` part of `G` is the
degree-`(n - |b|)` part of `sl b G` for `|b| ≤ n` and `0` otherwise (`sl_homogeneousComponent`),
and similarly for weighted components (`sl_weightedHomogeneousComponent`). The degree-`k` part of
an element of an ideal `I` all of whose monomials have degree at least `k` is `0` or its form of
lowest degree, so it lies in the tangent cone ideal of `I`
(`homogeneousComponent_mem_tangentConeIdeal`). For the `K`-polynomial, the extension is the ideal
`extSum` of `J` and the zero ideal for the splitting of `α ⊕ β` by `Sum.isLeft`, so its
`K`-polynomial is the product of `𝒦(J)` and `𝒦(0) = 1` (`Geo.ProductAux.kPoly_conv_of_hilb`).
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

namespace StairTC

namespace FreeAux

section Slices

variable {α β : Type*}

/-- The map `a ↦ (a, b)` on exponents is injective. -/
theorem sumElim_left_injective (b : β →₀ ℕ) :
    Function.Injective (fun a : α →₀ ℕ => Finsupp.sumElim a b) := by
  intro a a' h
  ext x
  exact DFunLike.congr_fun h (Sum.inl x)

/-- The exponent `(a, b)` is the sum of the images of `a` and `b`. -/
theorem sumElim_eq_add (a : α →₀ ℕ) (b : β →₀ ℕ) :
    Finsupp.sumElim a b = a.mapDomain Sum.inl + b.mapDomain Sum.inr := by
  ext x
  rcases x with x | x
  · rw [Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective,
      Finsupp.mapDomain_notin_range _ _ (by simp)]
    rfl
  · rw [Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inr_injective,
      Finsupp.mapDomain_notin_range _ _ (by simp), zero_add]
    rfl

/-- The image of the exponent `a` under `Sum.inl` is the exponent `(a, 0)`. -/
theorem mapDomain_inl_eq (a : α →₀ ℕ) :
    a.mapDomain Sum.inl = Finsupp.sumElim a (0 : β →₀ ℕ) := by
  rw [sumElim_eq_add, Finsupp.mapDomain_zero, add_zero]

/-- The weight of a renamed exponent is its weight for the composed weights. -/
theorem weight_mapDomain {τ υ M : Type*} [AddCommMonoid M] (f : τ → υ) (w : υ → M)
    (d : τ →₀ ℕ) : Finsupp.weight w (d.mapDomain f) = Finsupp.weight (fun m => w (f m)) d := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i (c : ℕ) => c • w i) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _)]

/-- The weight of the exponent `(a, b)` is the sum of the weights of `a` and `b`. -/
theorem weight_sumElim {M : Type*} [AddCommMonoid M] (wa : α → M) (wb : β → M)
    (a : α →₀ ℕ) (b : β →₀ ℕ) :
    Finsupp.weight (Sum.elim wa wb) (Finsupp.sumElim a b) =
      Finsupp.weight wa a + Finsupp.weight wb b := by
  rw [sumElim_eq_add, map_add, weight_mapDomain, weight_mapDomain]
  rfl

/-- The total degree of the exponent `(a, b)` is the sum of the degrees of `a` and `b`. -/
theorem degree_sumElim (a : α →₀ ℕ) (b : β →₀ ℕ) :
    (Finsupp.sumElim a b).degree = a.degree + b.degree := by
  have h : (fun _ => 1 : α ⊕ β → ℕ) = Sum.elim (fun _ => 1 : α → ℕ) (fun _ => 1 : β → ℕ) := by
    funext x; rcases x with x | x <;> rfl
  rw [Finsupp.degree_eq_weight_one, Finsupp.degree_eq_weight_one, Finsupp.degree_eq_weight_one,
    h, weight_sumElim]

/-- Every exponent on `α ⊕ β` is the exponent `(a, b)` of its two restrictions `a` and `b`. -/
theorem sumElim_fst_snd (d : α ⊕ β →₀ ℕ) :
    Finsupp.sumElim (Finsupp.sumFinsuppEquivProdFinsupp d).1
      (Finsupp.sumFinsuppEquivProdFinsupp d).2 = d :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply d

/-- The coefficient of `y^b` in `G`, a polynomial in `x` (see `coeff_sl`). -/
def sl (b : β →₀ ℕ) (G : MvPolynomial (α ⊕ β) ℂ) : MvPolynomial α ℂ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.comapDomain (fun a : α →₀ ℕ => Finsupp.sumElim a b)
    (AddMonoidAlgebra.coeff G) (sumElim_left_injective b).injOn)

/-- The coefficient of `x^a` in `sl b G` is the coefficient of `x^a y^b` in `G`. -/
theorem coeff_sl (b : β →₀ ℕ) (G : MvPolynomial (α ⊕ β) ℂ) (a : α →₀ ℕ) :
    coeff a (sl b G) = coeff (Finsupp.sumElim a b) G :=
  rfl

/-- Two polynomials with the same coefficient of every `y^b` are equal. -/
theorem sl_ext {F G : MvPolynomial (α ⊕ β) ℂ} (h : ∀ b, sl b F = sl b G) : F = G := by
  ext d
  have := congrArg (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1)
    (h (Finsupp.sumFinsuppEquivProdFinsupp d).2)
  rwa [coeff_sl, coeff_sl, sumElim_fst_snd] at this

/-- The coefficient of `y^b` is additive. -/
theorem sl_add (b : β →₀ ℕ) (F G : MvPolynomial (α ⊕ β) ℂ) :
    sl b (F + G) = sl b F + sl b G := by
  ext a; simp only [coeff_sl, coeff_add]

/-- The coefficient of `y^b` in `0` is `0`. -/
theorem sl_zero (b : β →₀ ℕ) : sl b (0 : MvPolynomial (α ⊕ β) ℂ) = 0 := by
  ext a; simp only [coeff_sl, coeff_zero]

open Classical in
/-- A polynomial in `x` is its own coefficient of `y^0`, and its other coefficients vanish. -/
theorem sl_rename (b : β →₀ ℕ) (f : MvPolynomial α ℂ) :
    sl b (rename Sum.inl f) = if b = 0 then f else 0 := by
  ext a
  rw [coeff_sl]
  split_ifs with hb
  · subst hb
    rw [← mapDomain_inl_eq, coeff_rename_mapDomain _ Sum.inl_injective]
  · rw [coeff_zero]
    apply coeff_rename_eq_zero
    intro u hu
    exfalso
    obtain ⟨y, hy⟩ : ∃ y, b y ≠ 0 := by
      by_contra h
      push_neg at h
      exact hb (Finsupp.ext h)
    have := DFunLike.congr_fun hu (Sum.inr y)
    rw [Finsupp.mapDomain_notin_range _ _ (by simp)] at this
    exact hy this.symm

/-- The coefficient of `y^b` in `r G`, for a constant `r`, is `r` times that of `G`. -/
theorem sl_C_mul (b : β →₀ ℕ) (G : MvPolynomial (α ⊕ β) ℂ) (r : ℂ) :
    sl b (C r * G) = C r * sl b G := by
  ext a; simp only [coeff_sl, coeff_C_mul]

/-- The coefficient of `y^b` in `G x_i` is that of `G` times `x_i`. -/
theorem sl_mul_X_inl (b : β →₀ ℕ) (G : MvPolynomial (α ⊕ β) ℂ) (i : α) :
    sl b (G * X (Sum.inl i)) = sl b G * X i := by
  classical
  ext a
  rw [coeff_sl, coeff_mul_X', coeff_mul_X', coeff_sl]
  have h1 : (Sum.inl i ∈ (Finsupp.sumElim a b).support) ↔ i ∈ a.support := by
    simp only [Finsupp.mem_support_iff, Finsupp.sumElim_inl]
  have h2 : Finsupp.sumElim a b - Finsupp.single (Sum.inl i) 1 =
      Finsupp.sumElim (a - Finsupp.single i 1) b := by
    ext x
    rcases x with x | x
    · simp only [Finsupp.tsub_apply, Finsupp.sumElim_inl, Finsupp.single_apply, Sum.inl.injEq]
    · simp only [Finsupp.tsub_apply, Finsupp.sumElim_inr, Finsupp.single_apply,
        reduceCtorEq, if_false, tsub_zero]
  by_cases h : i ∈ a.support
  · rw [if_pos (h1.mpr h), if_pos h, h2]
  · rw [if_neg (fun h' => h (h1.mp h')), if_neg h]

/-- The coefficient of `y^b` in `c f`, for a polynomial `f` in `x`, is that of `c` times `f`. -/
theorem sl_mul_rename (b : β →₀ ℕ) (c : MvPolynomial (α ⊕ β) ℂ) (f : MvPolynomial α ℂ) :
    sl b (c * rename Sum.inl f) = sl b c * f := by
  induction f using MvPolynomial.induction_on generalizing c with
  | C r => rw [rename_C, mul_comm, sl_C_mul, mul_comm]
  | add f g hf hg => rw [map_add, mul_add, mul_add, sl_add, hf, hg]
  | mul_X f i hf => rw [map_mul, rename_X, ← mul_assoc, sl_mul_X_inl, hf, mul_assoc]

/-- The coefficients in `y` of an element of the extension of `J` lie in `J`. -/
theorem sl_mem_of_mem (J : Ideal (MvPolynomial α ℂ)) {G : MvPolynomial (α ⊕ β) ℂ}
    (hG : G ∈ J.map (rename Sum.inl)) (b : β →₀ ℕ) : sl b G ∈ J := by
  have key : ∀ c : MvPolynomial (α ⊕ β) ℂ, ∀ b, sl b (c * G) ∈ J := by
    induction hG using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      intro c b
      rw [sl_mul_rename]
      exact J.mul_mem_left _ hf
    | zero => intro c b; rw [mul_zero, sl_zero]; exact zero_mem _
    | add x y _ _ hx hy => intro c b; rw [mul_add, sl_add]; exact add_mem (hx c b) (hy c b)
    | smul r x _ hx => intro c b; rw [smul_eq_mul, ← mul_assoc]; exact hx _ b
  simpa using key 1 b

open Classical in
/-- The coefficient of `x^a y^{b'}` in `y^b P` is the coefficient of `x^a` in `P` if `b' = b`. -/
theorem coeff_monomial_mul_rename (b : β →₀ ℕ) (P : MvPolynomial α ℂ) (a : α →₀ ℕ)
    (b' : β →₀ ℕ) :
    coeff (Finsupp.sumElim a b') (monomial (Finsupp.sumElim 0 b) 1 * rename Sum.inl P) =
      if b' = b then coeff a P else 0 := by
  rw [coeff_monomial_mul']
  by_cases hb : b' = b
  · subst hb
    have : Finsupp.sumElim a b' - Finsupp.sumElim 0 b' = a.mapDomain Sum.inl := by
      rw [mapDomain_inl_eq]
      ext x; rcases x with x | x <;> simp
    have hle : Finsupp.sumElim 0 b' ≤ Finsupp.sumElim a b' := fun x => by
      rcases x with x | x <;> simp
    rw [if_pos hle, if_pos rfl, this,
      coeff_rename_mapDomain _ Sum.inl_injective, one_mul]
  rw [if_neg hb]
  split_ifs with hle
  · rw [one_mul]
    apply coeff_rename_eq_zero
    intro u hu
    exfalso
    obtain ⟨y, hy⟩ : ∃ y, b' y ≠ b y := by
      by_contra h
      push_neg at h
      exact hb (Finsupp.ext h)
    have h1 := DFunLike.congr_fun hu (Sum.inr y)
    have h2 := hle (Sum.inr y)
    rw [Finsupp.mapDomain_notin_range _ _ (by simp)] at h1
    simp only [Finsupp.tsub_apply, Finsupp.sumElim_inr] at h1 h2
    omega
  · rfl

/-- A polynomial all of whose coefficients in `y` lie in `J` lies in the extension of `J`. -/
theorem mem_of_sl_mem (J : Ideal (MvPolynomial α ℂ)) {G : MvPolynomial (α ⊕ β) ℂ}
    (hG : ∀ b, sl b G ∈ J) : G ∈ J.map (rename Sum.inl) := by
  classical
  set B := G.support.image fun d => (Finsupp.sumFinsuppEquivProdFinsupp d).2
  have hdec : G = ∑ b ∈ B, monomial (Finsupp.sumElim 0 b) 1 * rename Sum.inl (sl b G) := by
    ext d
    rw [coeff_sum, ← sumElim_fst_snd d]
    simp_rw [coeff_monomial_mul_rename]
    rw [Finset.sum_ite_eq]
    split_ifs with hd
    · rw [coeff_sl]
    · rw [sumElim_fst_snd]
      by_contra h
      exact hd (Finset.mem_image_of_mem _ (mem_support_iff.mpr h))
  rw [hdec]
  exact sum_mem fun b _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hG b))

/-- The coefficient of `y^b` in the degree-`n` part of `F`, in terms of that in `F`. -/
theorem sl_homogeneousComponent (b : β →₀ ℕ) (n : ℕ) (F : MvPolynomial (α ⊕ β) ℂ) :
    sl b (homogeneousComponent n F) =
      if b.degree ≤ n then homogeneousComponent (n - b.degree) (sl b F) else 0 := by
  ext a
  rw [coeff_sl, coeff_homogeneousComponent, degree_sumElim]
  by_cases hb : b.degree ≤ n
  · rw [if_pos hb, coeff_homogeneousComponent, coeff_sl]
    by_cases h : a.degree + b.degree = n
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  · rw [if_neg hb, coeff_zero, if_neg (by omega)]

/-- The coefficient of `y^b` in the weight-`δ` part of `F`, in terms of that in `F`. -/
theorem sl_weightedHomogeneousComponent {G : Type*} (wa : α → G →₀ ℤ) (wb : β → G →₀ ℤ)
    (b : β →₀ ℕ) (δ : G →₀ ℤ) (F : MvPolynomial (α ⊕ β) ℂ) :
    sl b (weightedHomogeneousComponent (Sum.elim wa wb) δ F) =
      weightedHomogeneousComponent wa (δ - Finsupp.weight wb b) (sl b F) := by
  classical
  ext a
  rw [coeff_sl, coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent,
    weight_sumElim, coeff_sl]
  by_cases h : Finsupp.weight wa a + Finsupp.weight wb b = δ
  · rw [if_pos h, if_pos (eq_sub_of_add_eq h)]
  · rw [if_neg h, if_neg (fun h' => h (eq_sub_iff_add_eq.mp h'))]

end Slices

section LowForm

variable {σ : Type*}

/-- Every monomial of `f` has total degree at least `lowDeg f`. -/
theorem lowDeg_le {f : MvPolynomial σ ℂ} {d : σ →₀ ℕ} (hd : d ∈ f.support) :
    lowDeg f ≤ d.degree := by
  unfold lowDeg
  rw [dif_pos ⟨d, hd⟩]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hd)

/-- A nonzero `f` has a monomial of total degree `lowDeg f`. -/
theorem exists_degree_eq_lowDeg {f : MvPolynomial σ ℂ} (hf : f ≠ 0) :
    ∃ d ∈ f.support, d.degree = lowDeg f := by
  have h : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  unfold lowDeg
  rw [dif_pos h]
  exact Finset.mem_image.mp (Finset.min'_mem _ _)

/-- If all monomials of `f ∈ I` have degree `≥ k`, the degree-`k` part of `f` lies in `TC(I)`. -/
theorem homogeneousComponent_mem_tangentConeIdeal (I : Ideal (MvPolynomial σ ℂ))
    {f : MvPolynomial σ ℂ} (hf : f ∈ I) {k : ℕ} (hk : ∀ d ∈ f.support, k ≤ d.degree) :
    homogeneousComponent k f ∈ tangentConeIdeal I := by
  by_cases h : homogeneousComponent k f = 0
  · rw [h]; exact zero_mem _
  obtain ⟨d, hd⟩ := ne_zero_iff.mp h
  rw [coeff_homogeneousComponent] at hd
  by_cases hdk : d.degree = k
  swap
  · rw [if_neg hdk] at hd; exact absurd rfl hd
  rw [if_pos hdk] at hd
  have hf0 : f ≠ 0 := by rintro rfl; exact hd (coeff_zero d)
  obtain ⟨d0, hd0, hd0eq⟩ := exists_degree_eq_lowDeg hf0
  have hk' : lowDeg f = k :=
    le_antisymm (hdk ▸ lowDeg_le (mem_support_iff.mpr hd)) (hd0eq ▸ hk d0 hd0)
  rw [← hk']
  exact Ideal.subset_span ⟨f, hf, rfl⟩

end LowForm

section Product

variable {α β G : Type*}

/-- The coordinates `α` as the positive coordinates of `α ⊕ β` for the splitting by `Sum.isLeft`. -/
def inlEquiv : α ≃ PlusC (Sum.isLeft : α ⊕ β → Bool) where
  toFun a := ⟨Sum.inl a, rfl⟩
  invFun x := Sum.getLeft x.1 x.2
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨x | x, hx⟩ := x
    · rfl
    · simp at hx

open Classical in
/-- The `K`-polynomial of the zero ideal is `1`. -/
theorem kPoly_bot {τ : Type*} [Fintype τ] [DecidableEq τ] (w : τ → G →₀ ℤ)
    (hw : IsPositiveGrading w) (γ : G →₀ ℤ) :
    kPoly w (⊥ : Ideal (MvPolynomial τ ℂ)) γ = if γ = 0 then 1 else 0 := by
  classical
  have h := kPoly_ker_graph w hw (fun _ => true) (fun _ => 0) (fun x hx => absurd hx (by simp))
  have hker : RingHom.ker (aeval (R := ℂ) fun x : τ =>
      if h : (fun _ => true) x = true then
        (X ⟨x, h⟩ : MvPolynomial {x : τ // (fun _ => true) x = true} ℂ) else 0) = ⊥ := by
    have he : (aeval (R := ℂ) fun x : τ =>
        if h : (fun _ => true) x = true then
          (X ⟨x, h⟩ : MvPolynomial {x : τ // (fun _ => true) x = true} ℂ) else 0) =
        rename (fun x : τ => (⟨x, rfl⟩ : {x : τ // (fun _ => true) x = true})) := by
      apply MvPolynomial.algHom_ext
      intro x
      simp
    rw [he]
    exact (RingHom.injective_iff_ker_eq_bot _).mp
      (rename_injective _ (fun x y hxy => congrArg Subtype.val hxy))
  rw [hker] at h
  rw [h]
  simp [oneSubProdF, eq_comm]

/-- The extension of `J` is `extSum` of `J`, moved to the positive coordinates, and `0`. -/
theorem map_rename_inl_eq_extSum (J : Ideal (MvPolynomial α ℂ)) :
    J.map (rename (Sum.inl : α → α ⊕ β)) =
      extSum Sum.isLeft (J.map (renameEquiv ℂ (inlEquiv (β := β)))) ⊥ := by
  rw [extSum, Ideal.map_bot, sup_bot_eq]
  have h : (inclPlus (Sum.isLeft : α ⊕ β → Bool)).comp
      (renameEquiv ℂ (inlEquiv (β := β))).toAlgHom = rename Sum.inl := by
    apply MvPolynomial.algHom_ext
    intro a
    simp [inclPlus, inlEquiv]
    rfl
  have h2 := Ideal.map_mapₐ (I := J) (renameEquiv ℂ (inlEquiv (β := β))).toAlgHom
    (inclPlus (Sum.isLeft : α ⊕ β → Bool))
  rw [h] at h2
  rw [← h2]
  rfl

end Product

end FreeAux

open FreeAux

variable {α β G : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- For an ideal `J` of `ℂ[α]`, the tangent cone ideal of the extension `J ℂ[α ⊕ β]` is the
extension of the tangent cone ideal of `J`: the tangent cone of `Z × ℂ^β` at the origin is
`TC_0 Z × ℂ^β`. -/
theorem tangentConeIdeal_map_rename_inl (J : Ideal (MvPolynomial α ℂ)) :
    tangentConeIdeal (J.map (rename (Sum.inl : α → α ⊕ β))) =
      (tangentConeIdeal J).map (rename Sum.inl) := by
  apply le_antisymm
  · rw [tangentConeIdeal, Ideal.span_le]
    rintro _ ⟨F, hF, rfl⟩
    apply mem_of_sl_mem
    intro b
    rw [lowForm, sl_homogeneousComponent]
    split_ifs with hb
    · apply homogeneousComponent_mem_tangentConeIdeal J (sl_mem_of_mem J hF b)
      intro a ha
      rw [mem_support_iff, coeff_sl] at ha
      have := lowDeg_le (mem_support_iff.mpr ha)
      rw [degree_sumElim] at this
      omega
    · exact zero_mem _
  · rw [Ideal.map_le_iff_le_comap, tangentConeIdeal, Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    have heq : rename (Sum.inl : α → α ⊕ β) (lowForm f) =
        homogeneousComponent (lowDeg f) (rename Sum.inl f) := by
      apply sl_ext
      intro b
      rw [sl_homogeneousComponent, sl_rename, sl_rename]
      by_cases hb : b = 0
      · subst hb
        rw [if_pos rfl, if_pos (by simp), if_pos rfl, map_zero Finsupp.degree, Nat.sub_zero]
        rfl
      · rw [if_neg hb, if_neg hb, map_zero, ite_self]
    rw [heq]
    apply homogeneousComponent_mem_tangentConeIdeal _ (Ideal.mem_map_of_mem _ hf)
    intro d hd
    classical
    rw [support_rename_of_injective Sum.inl_injective] at hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    rw [mapDomain_inl_eq, degree_sumElim, map_zero Finsupp.degree, add_zero]
    exact lowDeg_le ha

/-- If `J` is homogeneous for the weights `wa` of `α`, then `J ℂ[α ⊕ β]` is homogeneous for the
weights `wa` on `α` and `wb` on `β`. -/
theorem isHomogeneousIdeal_map_rename_inl (wa : α → G →₀ ℤ) (wb : β → G →₀ ℤ)
    (J : Ideal (MvPolynomial α ℂ)) (hJ : IsHomogeneousIdeal wa J) :
    IsHomogeneousIdeal (Sum.elim wa wb) (J.map (rename (Sum.inl : α → α ⊕ β))) := by
  intro F hF δ
  apply mem_of_sl_mem
  intro b
  rw [sl_weightedHomogeneousComponent]
  exact hJ _ (sl_mem_of_mem J hF b) _

/-- If the weights `wa` on `α` and `wb` on `β` form a positive grading and `J` is homogeneous for
`wa`, then the `K`-polynomial of `J ℂ[α ⊕ β]` is the `K`-polynomial of `J`. -/
theorem kPoly_map_rename_inl (wa : α → G →₀ ℤ) (wb : β → G →₀ ℤ)
    (hw : IsPositiveGrading (Sum.elim wa wb)) (J : Ideal (MvPolynomial α ℂ))
    (hJ : IsHomogeneousIdeal wa J) :
    kPoly (Sum.elim wa wb) (J.map (rename (Sum.inl : α → α ⊕ β))) = kPoly wa J := by
  classical
  funext γ
  set w := Sum.elim wa wb
  set pos : α ⊕ β → Bool := Sum.isLeft
  set Ip := J.map (renameEquiv ℂ (inlEquiv (β := β)))
  obtain ⟨χ, hχ⟩ := hw
  have hIp : IsHomogeneousIdeal (fun m : PlusC pos => w m.1) Ip :=
    KWReverse.isHomogeneous_map_equiv wa _ (renameEquiv ℂ inlEquiv)
      (KWReverse.isWH_rename_equiv inlEquiv (fun m : PlusC pos => w m.1)) J hJ
  have hIm : IsHomogeneousIdeal (fun m : MinusC pos => w m.1) ⊥ := by
    intro f hf γ
    rw [Ideal.mem_bot] at hf
    rw [hf, map_zero]
    exact zero_mem _
  have hc := fun δ => ProductAux.hilb_extSum_conv w ⟨χ, hχ⟩ pos Ip ⊥ hIp hIm δ
  rw [map_rename_inl_eq_extSum, ProductAux.kPoly_conv_of_hilb w pos _ Ip ⊥
    (fun δ => (hc δ).1) (fun δ => (hc δ).2) γ]
  simp_rw [kPoly_bot (fun m : MinusC pos => w m.1) ⟨χ, fun m => hχ m.1⟩, sub_eq_zero]
  rw [finsum_eq_single _ γ (fun a ha => by simp [Ne.symm ha]), if_pos rfl, mul_one]
  show kPoly (fun m : PlusC pos => w m.1) (J.map (renameEquiv ℂ inlEquiv)) γ = _
  rw [KWReverse.kPoly_map_rename]
  rfl

/-- If every element of `J` vanishes at the origin, so does every element of `J ℂ[α ⊕ β]`. -/
theorem constantCoeff_map_rename_inl (J : Ideal (MvPolynomial α ℂ))
    (hJ : ∀ f ∈ J, constantCoeff f = 0) :
    ∀ f ∈ J.map (rename (Sum.inl : α → α ⊕ β)), constantCoeff f = 0 := by
  intro f hf
  have hle : J.map (rename (Sum.inl : α → α ⊕ β)) ≤ RingHom.ker constantCoeff := by
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, RingHom.mem_ker, constantCoeff_rename]
    exact hJ g hg
  exact hle hf

end StairTC

end

end UnionCorr
