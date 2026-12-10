import StanleyConj.GenTangentCone

/-!
# Tangent cones under polynomial maps: general lemmas

General commutative algebra used in the proof of `UnionCorr.Zeta.SchurTCw`
(`KTTSchurTC.lean`) and in the window germ files (`WGA*.lean`). The statements are elementary and
no source is used. None of it is a step of `ktt_tangent_cones_note.tex`, which uses that an
isomorphism of germs induces an isomorphism of tangent cones without a statement.

* `algHom_sub_mem_degGe`: two algebra maps that agree on the coordinates modulo terms of degree
  at least `2` agree on `degGe k` modulo `degGe (k + 1)`.
* `tangentCone_map_mem`: let `Φ` be an algebra map with linear part `Φ₁` and `u Φ(I') ⊆ I` for a
  `u` with `u(0) ≠ 0`. Then `Φ₁` maps the tangent cone ideal of `I'` into that of `I`.
* `mem_map_rename_inl_vanishing`: the ideal of `S × ℂ^β` is the extension of the ideal of `S`.
* `eq_comap_of_maps`: two such maps whose linear parts are inverse to each other modulo
  coordinates that lie in the tangent cone ideal identify the two tangent cone ideals.
* `exists_quotEquiv`: the isomorphism of the quotients defined by a surjective algebra map.
-/

open MvPolynomial Geo

namespace UnionCorr

open StairTC StairTC.FreeAux

noncomputable section

section General

variable {σ τ : Type*}

/-- The component of degree `k` of an element of `degGe (k + 1)` is `0`. -/
theorem homogeneousComponent_eq_zero_of_mem_degGe {k : ℕ} {f : MvPolynomial σ ℂ}
    (hf : f ∈ (degGe (k + 1) : Ideal (MvPolynomial σ ℂ))) : homogeneousComponent k f = 0 := by
  ext e
  rw [coeff_homogeneousComponent, coeff_zero]
  split_ifs with he
  · exact (mem_degGe_iff_coeff _ _).1 hf e (by omega)
  · rfl

/-- A coordinate lies in `degGe 1`. -/
theorem X_mem_degGe_one (v : σ) : (X v : MvPolynomial σ ℂ) ∈ (degGe 1 : Ideal _) :=
  mem_degGe_one (by simp)

/-- The constant coefficient of an element of `degGe 1` is `0`. -/
theorem constantCoeff_of_mem_degGe_one {f : MvPolynomial σ ℂ}
    (hf : f ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ))) : constantCoeff f = 0 := by
  rw [constantCoeff_eq]
  exact (mem_degGe_iff_coeff _ _).1 hf 0 (by simp)

/-- `x y - x₁ y₁ ∈ degGe (a + b + 1)` when `x ≡ x₁` modulo `degGe (a + 1)` and `y ≡ y₁` modulo
`degGe (b + 1)`, for `x ∈ degGe a`, `y₁ ∈ degGe b`. -/
theorem mul_sub_mul_mem_degGe {a b : ℕ} {x x₁ y y₁ : MvPolynomial σ ℂ}
    (hx : x ∈ (degGe a : Ideal (MvPolynomial σ ℂ))) (hy₁ : y₁ ∈ (degGe b : Ideal _))
    (hxx : x - x₁ ∈ (degGe (a + 1) : Ideal _)) (hyy : y - y₁ ∈ (degGe (b + 1) : Ideal _)) :
    x * y - x₁ * y₁ ∈ (degGe (a + b + 1) : Ideal (MvPolynomial σ ℂ)) := by
  have h : x * y - x₁ * y₁ = x * (y - y₁) + (x - x₁) * y₁ := by ring
  rw [h]
  refine add_mem ?_ ?_
  · have := mul_mem_degGe hx hyy
    rwa [← add_assoc] at this
  · have := mul_mem_degGe hxx hy₁
    rwa [add_right_comm] at this

variable (Φ Φ₁ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ)

/-- Two algebra maps that agree on the coordinates modulo `degGe 2`, with values in `degGe 1`,
agree on a monomial of degree `k` modulo `degGe (k + 1)`. -/
theorem algHom_monomial_sub_mem_degGe (h1 : ∀ v, Φ₁ (X v) ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ)))
    (h2 : ∀ v, Φ (X v) - Φ₁ (X v) ∈ (degGe 2 : Ideal (MvPolynomial σ ℂ))) (d : τ →₀ ℕ) :
    Φ (monomial d 1) - Φ₁ (monomial d 1) ∈ (degGe (d.degree + 1) : Ideal (MvPolynomial σ ℂ)) := by
  classical
  have hΦ1 : ∀ v, Φ (X v) ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ)) := fun v => by
    have := add_mem (degGe_mono (by norm_num : 1 ≤ 2) (h2 v)) (h1 v)
    rwa [sub_add_cancel] at this
  have hc : ∀ v, constantCoeff (Φ (X v)) = 0 := fun v => constantCoeff_of_mem_degGe_one (hΦ1 v)
  have hc1 : ∀ v, constantCoeff (Φ₁ (X v)) = 0 := fun v => constantCoeff_of_mem_degGe_one (h1 v)
  have hmon : ∀ e : τ →₀ ℕ, (monomial e (1 : ℂ)) ∈ (degGe e.degree : Ideal (MvPolynomial τ ℂ)) := by
    intro e
    rw [mem_degGe_iff_coeff]
    intro e' he'
    rw [coeff_monomial, if_neg]
    rintro rfl
    exact lt_irrefl _ he'
  have hpow : ∀ (v : τ) (n : ℕ),
      Φ (X v) ^ n - Φ₁ (X v) ^ n ∈ (degGe (n + 1) : Ideal (MvPolynomial σ ℂ)) := by
    intro v n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, sub_self]
      exact zero_mem _
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact mul_sub_mul_mem_degGe (pow_mem_degGe (hΦ1 v) n) (h1 v) ih (h2 v)
  induction d using Finsupp.induction_linear with
  | zero =>
    have : (monomial (0 : τ →₀ ℕ) (1 : ℂ)) = 1 := rfl
    rw [this, map_one, map_one, sub_self]
    exact zero_mem _
  | add f g hf hg =>
    have hm : (monomial (f + g) (1 : ℂ)) = monomial f 1 * monomial g 1 := by
      rw [monomial_mul, one_mul]
    rw [hm, map_mul, map_mul, map_add Finsupp.degree]
    exact mul_sub_mul_mem_degGe (algHom_mem_degGe Φ hc (hmon f))
      (algHom_mem_degGe Φ₁ hc1 (hmon g)) hf hg
  | single v n =>
    have hdeg : (Finsupp.single v n).degree = n := by
      show ((Finsupp.single v n).sum fun _ e => e) = n
      rw [Finsupp.sum_single_index rfl]
    rw [hdeg]
    have hm : (monomial (Finsupp.single v n) (1 : ℂ)) = X v ^ n := by
      rw [X_pow_eq_monomial]
    rw [hm, map_pow, map_pow]
    exact hpow v n

/-- Two algebra maps that agree on the coordinates modulo `degGe 2`, with values in `degGe 1`,
agree on `degGe k` modulo `degGe (k + 1)`. -/
theorem algHom_sub_mem_degGe (h1 : ∀ v, Φ₁ (X v) ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ)))
    (h2 : ∀ v, Φ (X v) - Φ₁ (X v) ∈ (degGe 2 : Ideal (MvPolynomial σ ℂ))) {k : ℕ}
    {f : MvPolynomial τ ℂ} (hf : f ∈ (degGe k : Ideal (MvPolynomial τ ℂ))) :
    Φ f - Φ₁ f ∈ (degGe (k + 1) : Ideal (MvPolynomial σ ℂ)) := by
  classical
  have hsum : Φ f - Φ₁ f =
      ∑ d ∈ f.support, C (coeff d f) * (Φ (monomial d 1) - Φ₁ (monomial d 1)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    have hm : (monomial d (coeff d f)) = C (coeff d f) * monomial d 1 := by
      rw [C_mul_monomial, mul_one]
    rw [hm, map_mul, map_mul, algHom_C, algHom_C, ← mul_sub]
    rfl
  rw [hsum]
  refine Ideal.sum_mem _ fun d hd => Ideal.mul_mem_left _ _ ?_
  exact degGe_mono (Nat.succ_le_succ (hf d hd)) (algHom_monomial_sub_mem_degGe Φ Φ₁ h1 h2 d)

/- Proof (source). Not a step of the note. In TeX:

Let $g \in I'$ with lowest form $g_0$ of degree $k$. Then $\Phi(g) \equiv \Phi_1(g_0)$ modulo
terms of degree $> k$: $\Phi(g) - \Phi_1(g) $ has degree $> k$ because $\Phi \equiv \Phi_1$ modulo
degree $2$ on the coordinates, and $\Phi_1(g - g_0)$ has degree $> k$. So $u\,\Phi(g) \in I$ has
no term of degree $< k$, and its component of degree $k$ is $u(0)\,\Phi_1(g_0)$, which therefore
lies in the tangent cone ideal of $I$. -/
/-- **The linear part of a map of germs maps tangent cone to tangent cone.** Let `Φ₁` send the
coordinates to linear forms, `Φ ≡ Φ₁` modulo `degGe 2` on the coordinates, and `u Φ(g) ∈ I` for
`g ∈ I'`, with `u(0) ≠ 0`. Then `Φ₁` maps the tangent cone ideal of `I'` into that of `I`. -/
theorem tangentCone_map_mem (I : Ideal (MvPolynomial σ ℂ)) (I' : Ideal (MvPolynomial τ ℂ))
    (h1 : ∀ v, (Φ₁ (X v)).IsHomogeneous 1)
    (h2 : ∀ v, Φ (X v) - Φ₁ (X v) ∈ (degGe 2 : Ideal (MvPolynomial σ ℂ)))
    (u : MvPolynomial σ ℂ) (hu : constantCoeff u ≠ 0) (hI : ∀ g ∈ I', u * Φ g ∈ I) :
    ∀ g ∈ tangentConeIdeal I', Φ₁ g ∈ tangentConeIdeal I := by
  have h1' : ∀ v, Φ₁ (X v) ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ)) := fun v =>
    mem_degGe_of_isHomogeneous (h1 v)
  have hΦ1 : ∀ v, Φ (X v) ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ)) := fun v => by
    have := add_mem (degGe_mono (by norm_num : 1 ≤ 2) (h2 v)) (h1' v)
    rwa [sub_add_cancel] at this
  have hc : ∀ v, constantCoeff (Φ (X v)) = 0 := fun v => constantCoeff_of_mem_degGe_one (hΦ1 v)
  have hc1 : ∀ v, constantCoeff (Φ₁ (X v)) = 0 := fun v => constantCoeff_of_mem_degGe_one (h1' v)
  have hle : tangentConeIdeal I' ≤ (tangentConeIdeal I).comap Φ₁ := by
    rw [tangentConeIdeal, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    set k := lowDeg g with hk
    have hgk : g ∈ (degGe k : Ideal (MvPolynomial τ ℂ)) := mem_degGe_lowDeg g
    have hΦg : Φ g ∈ (degGe k : Ideal (MvPolynomial σ ℂ)) := algHom_mem_degGe Φ hc hgk
    -- `Φ₁ (lowForm g)` is homogeneous of degree `k`
    have hhom : (Φ₁ (lowForm g)).IsHomogeneous k := by
      have hl : (lowForm g).IsHomogeneous k := homogeneousComponent_isHomogeneous k g
      exact isWeightedHomogeneous_algHom (wσ := (1 : τ → ℕ)) (wτ := (1 : σ → ℕ)) Φ₁ h1 hl
    -- the remainder
    have hr1 : Φ g - Φ₁ (lowForm g) ∈ (degGe (k + 1) : Ideal (MvPolynomial σ ℂ)) := by
      have ha := algHom_sub_mem_degGe Φ Φ₁ h1' h2 hgk
      have hb : Φ₁ (g - lowForm g) ∈ (degGe (k + 1) : Ideal (MvPolynomial σ ℂ)) :=
        algHom_mem_degGe Φ₁ hc1 (sub_homogeneousComponent_mem hgk)
      have := add_mem ha hb
      rwa [map_sub, sub_add_sub_cancel] at this
    have hu' : u - C (constantCoeff u) ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ)) :=
      mem_degGe_one (by simp)
    have hr2 : u * Φ g - C (constantCoeff u) * Φ₁ (lowForm g) ∈
        (degGe (k + 1) : Ideal (MvPolynomial σ ℂ)) := by
      have ha := mul_mem_degGe hu' hΦg
      rw [add_comm] at ha
      have hb := Ideal.mul_mem_left _ (C (constantCoeff u)) hr1
      have := add_mem ha hb
      have he : (u - C (constantCoeff u)) * Φ g + C (constantCoeff u) * (Φ g - Φ₁ (lowForm g)) =
          u * Φ g - C (constantCoeff u) * Φ₁ (lowForm g) := by ring
      rwa [he] at this
    have hcomp : homogeneousComponent k (u * Φ g) = C (constantCoeff u) * Φ₁ (lowForm g) := by
      have h0 := homogeneousComponent_eq_zero_of_mem_degGe hr2
      rw [map_sub, sub_eq_zero] at h0
      rw [h0, homogeneousComponent_C_mul]
      congr 1
      rw [homogeneousComponent_of_mem hhom, if_pos rfl]
    have hmem : u * Φ g ∈ (degGe k : Ideal (MvPolynomial σ ℂ)) := Ideal.mul_mem_left _ _ hΦg
    have h4 := homogeneousComponent_mem_tangentConeIdeal I (hI g hg) (k := k) hmem
    rw [hcomp] at h4
    have h5 := (tangentConeIdeal I).mul_mem_left (C (constantCoeff u)⁻¹) h4
    rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hu, C_1, one_mul] at h5
  exact fun g hg => hle hg

/-- A polynomial `f ∈ I` congruent to the coordinate `X v` modulo `degGe 2` puts `X v` into the
tangent cone ideal. -/
theorem X_mem_tangentConeIdeal (I : Ideal (MvPolynomial σ ℂ)) (v : σ) (f : MvPolynomial σ ℂ)
    (hf : f ∈ I) (h : f - X v ∈ (degGe 2 : Ideal (MvPolynomial σ ℂ))) :
    X v ∈ tangentConeIdeal I := by
  have hf1 : f ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ)) := by
    have := add_mem (degGe_mono (by norm_num : 1 ≤ 2) h) (X_mem_degGe_one v)
    rwa [sub_add_cancel] at this
  have h4 := homogeneousComponent_mem_tangentConeIdeal I hf (k := 1) hf1
  have h0 := homogeneousComponent_eq_zero_of_mem_degGe h
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, homogeneousComponent_of_mem (isHomogeneous_X ℂ v), if_pos rfl] at h4
  exact h4

end General

/-! ## The ideal of `S × ℂ^β` -/

section Product

variable {α β : Type*}

/-- Substitute the point `z` for the first set of variables. -/
def partialEval (z : α → ℂ) : MvPolynomial (α ⊕ β) ℂ →ₐ[ℂ] MvPolynomial β ℂ :=
  aeval (Sum.elim (fun a => C (z a)) X)

theorem eval_partialEval (z : α → ℂ) (w : β → ℂ) (G : MvPolynomial (α ⊕ β) ℂ) :
    eval w (partialEval z G) = eval (Sum.elim z w) G := by
  have h : (eval w).comp (partialEval (β := β) z).toRingHom = eval (Sum.elim z w) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [partialEval]
    · rintro (a | b) <;> simp [partialEval]
  exact RingHom.congr_fun h G

open Classical in
/-- The coefficient of `y^b` in `G y_j`. -/
theorem sl_mul_X_inr (b : β →₀ ℕ) (G : MvPolynomial (α ⊕ β) ℂ) (j : β) :
    sl b (G * X (Sum.inr j)) = if j ∈ b.support then sl (b - Finsupp.single j 1) G else 0 := by
  ext a
  rw [coeff_sl, coeff_mul_X']
  have h1 : (Sum.inr j ∈ (Finsupp.sumElim a b).support) ↔ j ∈ b.support := by
    simp only [Finsupp.mem_support_iff, Finsupp.sumElim_inr]
  have h2 : Finsupp.sumElim a b - Finsupp.single (Sum.inr j) 1 =
      Finsupp.sumElim a (b - Finsupp.single j 1) := by
    ext x
    rcases x with x | x
    · simp only [Finsupp.tsub_apply, Finsupp.sumElim_inl, Finsupp.single_apply,
        reduceCtorEq, if_false, tsub_zero]
    · simp only [Finsupp.tsub_apply, Finsupp.sumElim_inr, Finsupp.single_apply, Sum.inr.injEq]
  by_cases h : j ∈ b.support
  · rw [if_pos (h1.mpr h), if_pos h, h2, coeff_sl]
  · rw [if_neg (fun h' => h (h1.mp h')), if_neg h, coeff_zero]

/-- The coefficient of `y^b` in `G(z, y)` is the value at `z` of the coefficient of `y^b` in
`G`. -/
theorem coeff_partialEval (z : α → ℂ) (G : MvPolynomial (α ⊕ β) ℂ) (b : β →₀ ℕ) :
    coeff b (partialEval z G) = eval z (sl b G) := by
  classical
  induction G using MvPolynomial.induction_on generalizing b with
  | C r =>
    have h : (C r : MvPolynomial (α ⊕ β) ℂ) = rename Sum.inl (C r) := by rw [rename_C]
    rw [h, sl_rename, partialEval, aeval_rename, aeval_C, algebraMap_eq, coeff_C]
    by_cases hb : b = 0
    · rw [if_pos hb, if_pos hb.symm, eval_C]
    · rw [if_neg hb, if_neg (Ne.symm hb), map_zero]
  | add f g hf hg => rw [map_add, coeff_add, sl_add, map_add, hf, hg]
  | mul_X f v hf =>
    rcases v with i | j
    · rw [sl_mul_X_inl, map_mul, map_mul, eval_X, ← hf]
      have : partialEval (β := β) z (X (Sum.inl i)) = C (z i) := by simp [partialEval]
      rw [this, mul_comm, coeff_C_mul, mul_comm]
    · rw [sl_mul_X_inr, map_mul]
      have : partialEval (α := α) z (X (Sum.inr j)) = X j := by simp [partialEval]
      rw [this, coeff_mul_X']
      by_cases h : j ∈ b.support
      · rw [if_pos h, if_pos h, hf]
      · rw [if_neg h, if_neg h, map_zero]

/-- **The ideal of `S × ℂ^β`** is the extension of the ideal of `S`: a polynomial that vanishes
on `S × ℂ^β` lies in the extension. -/
theorem mem_map_rename_inl_vanishing (S : Set (α → ℂ)) (G : MvPolynomial (α ⊕ β) ℂ)
    (h : ∀ z ∈ S, ∀ w : β → ℂ, eval (Sum.elim z w) G = 0) :
    G ∈ (vanishingIdeal ℂ S).map (rename (Sum.inl : α → α ⊕ β)) := by
  apply mem_of_sl_mem
  intro b
  rw [mem_vanishingIdeal_iff]
  intro z hz
  have h0 : partialEval z G = 0 := by
    apply MvPolynomial.funext
    intro w
    rw [eval_partialEval, h z hz w, map_zero]
  rw [aeval_eq_eval, ← coeff_partialEval, h0, coeff_zero]

/-- An element of the extension of the ideal of `S` vanishes on `S × ℂ^β`. -/
theorem eval_eq_zero_of_mem_map_rename_inl (S : Set (α → ℂ)) (G : MvPolynomial (α ⊕ β) ℂ)
    (hG : G ∈ (vanishingIdeal ℂ S).map (rename (Sum.inl : α → α ⊕ β))) {z : α → ℂ} (hz : z ∈ S)
    (w : β → ℂ) : eval (Sum.elim z w) G = 0 := by
  have hle : (vanishingIdeal ℂ S).map (rename (Sum.inl : α → α ⊕ β)) ≤
      RingHom.ker (eval (Sum.elim z w)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have : eval (Sum.elim z w) (rename Sum.inl f) = eval z f := by
      rw [eval_rename]
      rfl
    rw [this]
    exact (mem_vanishingIdeal_iff.1 hf) z hz
  exact hle hG

end Product

/-! ## Identification of two tangent cones -/

section Compare

variable {σ τ : Type*}

/-- An algebra endomorphism that fixes the coordinates modulo `I` fixes every polynomial modulo
`I`. -/
theorem sub_algHom_mem (I : Ideal (MvPolynomial σ ℂ))
    (η : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) (h : ∀ v, X v - η (X v) ∈ I)
    (f : MvPolynomial σ ℂ) : f - η f ∈ I := by
  have h1 : (Ideal.Quotient.mkₐ ℂ I).comp η = Ideal.Quotient.mkₐ ℂ I := by
    apply MvPolynomial.algHom_ext
    intro v
    exact (Ideal.Quotient.eq.2 (h v)).symm
  have h2 := congrArg (fun φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⧸ I => φ f) h1
  exact Ideal.Quotient.eq.1 h2.symm

/-- If `ψ` maps `T` into `T'`, `φ` maps `T'` into `T`, `ψ φ = 1` and `1 - φ ψ` maps the
coordinates into `T`, then `T = ψ⁻¹(T')` and `ψ` is surjective. -/
theorem eq_comap_of_maps (T : Ideal (MvPolynomial σ ℂ)) (T' : Ideal (MvPolynomial τ ℂ))
    (ψ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ) (φ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ)
    (h21 : ∀ f ∈ T, ψ f ∈ T') (h12 : ∀ g ∈ T', φ g ∈ T) (hψφ : ∀ v, ψ (φ (X v)) = X v)
    (hbad : ∀ v, X v - φ (ψ (X v)) ∈ T) :
    T = T'.comap ψ ∧ Function.Surjective ψ := by
  have hid : ψ.comp φ = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro v
    exact hψφ v
  refine ⟨le_antisymm (fun f hf => Ideal.mem_comap.2 (h21 f hf)) ?_, fun g => ⟨φ g, ?_⟩⟩
  · intro f hf
    rw [Ideal.mem_comap] at hf
    have h1 := sub_algHom_mem T (φ.comp ψ) hbad f
    have h2 := h12 _ hf
    have := add_mem h1 h2
    rwa [AlgHom.comp_apply, sub_add_cancel] at this
  · exact congrArg (fun χ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial τ ℂ => χ g) hid

/-- The isomorphism `ℂ[σ]/ψ⁻¹(T') ≅ ℂ[τ]/T'` defined by a surjective `ψ`. -/
theorem exists_quotEquiv (T : Ideal (MvPolynomial σ ℂ)) (T' : Ideal (MvPolynomial τ ℂ))
    (ψ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ) (hT : T = T'.comap ψ)
    (hs : Function.Surjective ψ) :
    ∃ e : (MvPolynomial σ ℂ ⧸ T) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ T'),
      ∀ f, e (Ideal.Quotient.mk T f) = Ideal.Quotient.mk T' (ψ f) := by
  have hker : ∀ a ∈ T, ((Ideal.Quotient.mkₐ ℂ T').comp ψ) a = 0 := by
    intro a ha
    rw [hT, Ideal.mem_comap] at ha
    exact Ideal.Quotient.eq_zero_iff_mem.2 ha
  let L := Ideal.Quotient.liftₐ T ((Ideal.Quotient.mkₐ ℂ T').comp ψ) hker
  have hL : ∀ f, L (Ideal.Quotient.mk T f) = Ideal.Quotient.mk T' (ψ f) := fun f => rfl
  have hbij : Function.Bijective L := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [hL, Ideal.Quotient.eq_zero_iff_mem] at hx
      rw [Ideal.Quotient.eq_zero_iff_mem, hT, Ideal.mem_comap]
      exact hx
    · intro y
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨f, rfl⟩ := hs g
      exact ⟨Ideal.Quotient.mk T f, hL f⟩
  exact ⟨AlgEquiv.ofBijective L hbij, hL⟩

end Compare

end

end UnionCorr
