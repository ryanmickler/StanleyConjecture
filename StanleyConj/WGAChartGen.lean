import StanleyConj.GenTCMaps

/-!
# Tangent cones under maps with a denominator

General commutative algebra for `ChartTC` (Proposition 2.4) of the algebraic window germ theorem.
Prop. 2.4 of `window_germ_algebraic.tex` (`stanley/hidden_structure_2/`, version of 8 December
2026, ours and unpublished) gives an isomorphism of varieties by maps whose coordinates are
fractions with the denominators `det g`, `det G`. This file proves that two such maps, mutually
inverse near the origins, induce an isomorphism of the quotients by the tangent cone ideals
(`tcEquiv_of_fracMaps`). It is the analogue of `tangentCone_map_mem` and `eq_comap_of_maps` for
maps with a denominator.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace WGA

open StairTC StairTC.FreeAux

noncomputable section

variable {σ τ : Type*}

/-- `D^k g(N/D)`: the numerator of the composite of `g` with the map whose coordinates are the
fractions `N v / D`. -/
def homFrac (N : τ → MvPolynomial σ ℂ) (D : MvPolynomial σ ℂ) (k : ℕ) (g : MvPolynomial τ ℂ) :
    MvPolynomial σ ℂ :=
  ∑ j ∈ Finset.range (k + 1), D ^ (k - j) * aeval N (homogeneousComponent j g)

/-- The value at `z` of `g(N)` is the value of `g` at the point with coordinates `N v (z)`. -/
theorem eval_aeval_eq (N : τ → MvPolynomial σ ℂ) (z : σ → ℂ) (h : MvPolynomial τ ℂ) :
    eval z (aeval N h) = eval (fun v => eval z (N v)) h := by
  have h' : (eval z).comp (aeval N : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom =
      eval (fun v => eval z (N v)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro v
      simp
  exact RingHom.congr_fun h' h

/-- A polynomial `h` homogeneous of degree `j` satisfies `h(c x) = c^j h(x)`. -/
theorem eval_mul_of_isHomogeneous {j : ℕ} {h : MvPolynomial τ ℂ} (hh : h.IsHomogeneous j)
    (c : ℂ) (x : τ → ℂ) : eval (fun v => c * x v) h = c ^ j * eval x h := by
  classical
  have hterm : ∀ d ∈ h.support, eval (fun v => c * x v) (monomial d (coeff d h)) =
      c ^ j * eval x (monomial d (coeff d h)) := by
    intro d hd
    rw [eval_monomial, eval_monomial]
    have hdeg : d.degree = j := degree_eq_of_isHomogeneous hh (mem_support_iff.mp hd)
    have hp : (d.prod fun n e => (c * x n) ^ e) = c ^ j * d.prod fun n e => x n ^ e := by
      simp only [mul_pow, Finsupp.prod_mul]
      congr 1
      rw [← hdeg]
      show ∏ i ∈ d.support, c ^ d i = c ^ d.degree
      rw [Finset.prod_pow_eq_pow_sum]
      rfl
    rw [hp]
    ring
  conv_lhs => rw [h.as_sum]
  conv_rhs => rw [h.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl hterm

/-- Where `D(z) ≠ 0`, the value of `homFrac N D k g` at `z` is `D(z)^k g(N(z)/D(z))`, for
`k` at least the total degree of `g`. -/
theorem eval_homFrac (N : τ → MvPolynomial σ ℂ) (D : MvPolynomial σ ℂ) (k : ℕ)
    (g : MvPolynomial τ ℂ) (hk : g.totalDegree ≤ k) (z : σ → ℂ) (hz : eval z D ≠ 0) :
    eval z (homFrac N D k g) = eval z D ^ k * eval (fun v => eval z (N v) / eval z D) g := by
  unfold homFrac
  rw [map_sum]
  have hx : (fun v => eval z (N v)) = fun v => eval z D * (eval z (N v) / eval z D) := by
    funext v
    field_simp
  have hterm : ∀ j ∈ Finset.range (k + 1),
      eval z (D ^ (k - j) * aeval N (homogeneousComponent j g)) =
        eval z D ^ k * eval (fun v => eval z (N v) / eval z D) (homogeneousComponent j g) := by
    intro j hj
    have hjk : j ≤ k := Finset.mem_range_succ_iff.1 hj
    rw [map_mul, map_pow, eval_aeval_eq, hx,
      eval_mul_of_isHomogeneous (homogeneousComponent_isHomogeneous j g), ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel hjk]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum]
  congr 2
  have hsub : Finset.range (g.totalDegree + 1) ⊆ Finset.range (k + 1) :=
    Finset.range_mono (Nat.succ_le_succ hk)
  rw [← Finset.sum_subset hsub fun j _ hj => homogeneousComponent_eq_zero _ _
    (by simpa using hj)]
  exact sum_homogeneousComponent g

/-- Let `Φ₁` send coordinates to linear forms, `N v ≡ Φ₁ (X v)` modulo `degGe 2`, `D(0) = 1`.
For `g ∈ degGe m` and `m ≤ k`, `homFrac N D k g ≡ Φ₁ (homogeneousComponent m g)` modulo
`degGe (m + 1)`. -/
theorem homFrac_sub_mem_degGe (N : τ → MvPolynomial σ ℂ) (D : MvPolynomial σ ℂ)
    (Φ₁ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) (h1 : ∀ v, (Φ₁ (X v)).IsHomogeneous 1)
    (hD : constantCoeff D = 1)
    (h2 : ∀ v, N v - Φ₁ (X v) ∈ (degGe 2 : Ideal (MvPolynomial σ ℂ)))
    {m k : ℕ} (hmk : m ≤ k) {g : MvPolynomial τ ℂ}
    (hg : g ∈ (degGe m : Ideal (MvPolynomial τ ℂ))) :
    homFrac N D k g - Φ₁ (homogeneousComponent m g) ∈
      (degGe (m + 1) : Ideal (MvPolynomial σ ℂ)) := by
  classical
  have h1' : ∀ v, Φ₁ (X v) ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ)) := fun v =>
    mem_degGe_of_isHomogeneous (h1 v)
  have h2' : ∀ v, (aeval N : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) (X v) - Φ₁ (X v) ∈
      (degGe 2 : Ideal (MvPolynomial σ ℂ)) := fun v => by
    rw [aeval_X]
    exact h2 v
  have hN1 : ∀ v, N v ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ)) := fun v => by
    have := add_mem (degGe_mono (by norm_num : 1 ≤ 2) (h2 v)) (h1' v)
    rwa [sub_add_cancel] at this
  have hc : ∀ v, constantCoeff ((aeval N : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) (X v)) = 0 :=
    fun v => by
      rw [aeval_X]
      exact constantCoeff_of_mem_degGe_one (hN1 v)
  have hcomp : ∀ j, aeval N (homogeneousComponent j g) ∈
      (degGe j : Ideal (MvPolynomial σ ℂ)) := fun j =>
    algHom_mem_degGe (aeval N) hc
      (mem_degGe_of_isHomogeneous (homogeneousComponent_isHomogeneous j g))
  have hmem : m ∈ Finset.range (k + 1) := Finset.mem_range_succ_iff.2 hmk
  unfold homFrac
  rw [← Finset.add_sum_erase _ _ hmem, add_sub_right_comm]
  refine add_mem ?_ (Ideal.sum_mem _ fun j hj => ?_)
  · have hDk : D ^ (k - m) - 1 ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ)) :=
      mem_degGe_one (by simp [hD])
    have ha := mul_mem_degGe hDk (hcomp m)
    rw [add_comm] at ha
    have hb := algHom_sub_mem_degGe (aeval N) Φ₁ h1' h2'
      (mem_degGe_of_isHomogeneous (homogeneousComponent_isHomogeneous m g))
    have := add_mem ha hb
    have he : (D ^ (k - m) - 1) * aeval N (homogeneousComponent m g) +
        (aeval N (homogeneousComponent m g) - Φ₁ (homogeneousComponent m g)) =
        D ^ (k - m) * aeval N (homogeneousComponent m g) - Φ₁ (homogeneousComponent m g) := by
      ring
    rwa [he] at this
  · have hjm : j ≠ m := (Finset.mem_erase.1 hj).1
    rcases lt_or_gt_of_ne hjm with hlt | hgt
    · rw [homogeneousComponent_eq_zero_of_mem_degGe (degGe_mono (Nat.succ_le_of_lt hlt) hg),
        map_zero, mul_zero]
      exact zero_mem _
    · exact Ideal.mul_mem_left _ _ (degGe_mono (Nat.succ_le_of_lt hgt) (hcomp j))

/-- If `F ≡ ℓ` modulo `degGe (m + 1)` with `ℓ` homogeneous of degree `m`, and `u F ∈ I` with
`u(0) ≠ 0`, then `ℓ ∈ tangentConeIdeal I`. -/
theorem form_mem_tangentConeIdeal (I : Ideal (MvPolynomial σ ℂ)) {m : ℕ}
    (F ℓ u : MvPolynomial σ ℂ) (hℓ : ℓ.IsHomogeneous m)
    (h : F - ℓ ∈ (degGe (m + 1) : Ideal (MvPolynomial σ ℂ)))
    (hu : constantCoeff u ≠ 0) (huF : u * F ∈ I) : ℓ ∈ tangentConeIdeal I := by
  have hF : F ∈ (degGe m : Ideal (MvPolynomial σ ℂ)) := by
    have := add_mem (degGe_mono (Nat.le_succ m) h) (mem_degGe_of_isHomogeneous hℓ)
    rwa [sub_add_cancel] at this
  have hu' : u - C (constantCoeff u) ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ)) :=
    mem_degGe_one (by simp)
  have hr2 : u * F - C (constantCoeff u) * ℓ ∈ (degGe (m + 1) : Ideal (MvPolynomial σ ℂ)) := by
    have ha := mul_mem_degGe hu' hF
    rw [add_comm] at ha
    have hb := Ideal.mul_mem_left _ (C (constantCoeff u)) h
    have := add_mem ha hb
    have he : (u - C (constantCoeff u)) * F + C (constantCoeff u) * (F - ℓ) =
        u * F - C (constantCoeff u) * ℓ := by ring
    rwa [he] at this
  have hcomp : homogeneousComponent m (u * F) = C (constantCoeff u) * ℓ := by
    have h0 := homogeneousComponent_eq_zero_of_mem_degGe hr2
    rw [map_sub, sub_eq_zero] at h0
    rw [h0, homogeneousComponent_C_mul]
    congr 1
    rw [homogeneousComponent_of_mem hℓ, if_pos rfl]
  have hmem : u * F ∈ (degGe m : Ideal (MvPolynomial σ ℂ)) := Ideal.mul_mem_left _ _ hF
  have h4 := homogeneousComponent_mem_tangentConeIdeal I huF (k := m) hmem
  rw [hcomp] at h4
  have h5 := (tangentConeIdeal I).mul_mem_left (C (constantCoeff u)⁻¹) h4
  rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hu, C_1, one_mul] at h5

/-- If `f ≡ ℓ` modulo `degGe 2` with `ℓ` a linear form, and `u f ∈ I` with `u(0) ≠ 0`, then
`ℓ ∈ tangentConeIdeal I`. -/
theorem linear_mem_tangentConeIdeal (I : Ideal (MvPolynomial σ ℂ)) (f ℓ u : MvPolynomial σ ℂ)
    (hℓ : ℓ.IsHomogeneous 1) (h : f - ℓ ∈ (degGe 2 : Ideal (MvPolynomial σ ℂ)))
    (hu : constantCoeff u ≠ 0) (huf : u * f ∈ I) : ℓ ∈ tangentConeIdeal I :=
  form_mem_tangentConeIdeal I f ℓ u hℓ h hu huf

/-- The least degree of a monomial of `g` is at most the total degree of `g`. -/
theorem lowDeg_le_totalDegree (g : MvPolynomial τ ℂ) : lowDeg g ≤ g.totalDegree := by
  by_cases hg : g = 0
  · subst hg
    simp [lowDeg]
  · obtain ⟨d, hd, hdeg⟩ := exists_degree_eq_lowDeg hg
    rw [← hdeg]
    exact le_totalDegree hd

/- Proof (source). Not a step of the note. In TeX:

Let $g \in I'$ with lowest form $g_0$ of degree $m$, and let $k$ be the total degree of $g$, so
that $m \le k$. Write $g = \sum_j g_j$ with $g_j$ homogeneous of degree $j$, and
$F := D^k g(N/D) = \sum_{j \le k} D^{k-j} g_j(N)$. The terms with $j < m$ vanish. Since each
$N_v$ has no constant term, $g_j(N)$ has no term of degree $< j$, so the terms with $j > m$ have
no term of degree $\le m$. For $j = m$,
$D^{k-m} g_m(N) - \Phi_1(g_m) = (D^{k-m} - 1)\, g_m(N) + (g_m(N) - \Phi_1(g_m))$, and both
summands have no term of degree $\le m$: the first because $D(0) = 1$, the second because
$N_v \equiv \Phi_1(x_v)$ modulo degree $2$. Hence $F \equiv \Phi_1(g_0)$ modulo terms of degree
$> m$. By hypothesis $u F \in I$ with $u(0) \ne 0$. So $uF$ has no term of degree $< m$ and its
component of degree $m$ is $u(0)\,\Phi_1(g_0)$, which therefore lies in the tangent cone ideal
of $I$. The lowest forms $g_0$ generate the tangent cone ideal of $I'$. -/
/-- **Tangent cones under a map with a denominator.** Let `Φ₁` send the coordinates to linear
forms, `N v ≡ Φ₁ (X v)` modulo `degGe 2`, `D(0) = 1`, and suppose that for each `g ∈ I'` there
is a `u` with `u(0) ≠ 0` and `u D^k g(N/D) ∈ I`, where `k` is the total degree of `g`. Then
`Φ₁` maps the tangent cone ideal of `I'` into that of `I`. -/
theorem tangentCone_frac_mem (I : Ideal (MvPolynomial σ ℂ)) (I' : Ideal (MvPolynomial τ ℂ))
    (N : τ → MvPolynomial σ ℂ) (D : MvPolynomial σ ℂ)
    (Φ₁ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) (h1 : ∀ v, (Φ₁ (X v)).IsHomogeneous 1)
    (hD : constantCoeff D = 1)
    (h2 : ∀ v, N v - Φ₁ (X v) ∈ (degGe 2 : Ideal (MvPolynomial σ ℂ)))
    (hI : ∀ g ∈ I', ∃ u : MvPolynomial σ ℂ, constantCoeff u ≠ 0 ∧
      u * homFrac N D g.totalDegree g ∈ I) :
    ∀ g ∈ tangentConeIdeal I', Φ₁ g ∈ tangentConeIdeal I := by
  have hle : tangentConeIdeal I' ≤ (tangentConeIdeal I).comap Φ₁ := by
    rw [tangentConeIdeal, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    obtain ⟨u, hu, huF⟩ := hI g hg
    have hhom : (Φ₁ (lowForm g)).IsHomogeneous (lowDeg g) := by
      have hl : (lowForm g).IsHomogeneous (lowDeg g) :=
        homogeneousComponent_isHomogeneous (lowDeg g) g
      exact isWeightedHomogeneous_algHom (wσ := (1 : τ → ℕ)) (wτ := (1 : σ → ℕ)) Φ₁ h1 hl
    exact form_mem_tangentConeIdeal I _ _ u hhom
      (homFrac_sub_mem_degGe N D Φ₁ h1 hD h2 (lowDeg_le_totalDegree g) (mem_degGe_lowDeg g))
      hu huF
  exact fun g hg => hle hg

/-- For `N' v` with constant coefficient `0` and total degree at most `k`,
`homFrac N D k (N' v)` is congruent modulo `degGe 2` to the image under `Φ₁` of the linear part
of `N' v`. -/
theorem homFrac_sub_linear_mem (N : τ → MvPolynomial σ ℂ) (D : MvPolynomial σ ℂ)
    (Φ₁ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) (h1 : ∀ v, (Φ₁ (X v)).IsHomogeneous 1)
    (hD : constantCoeff D = 1)
    (h2 : ∀ v, N v - Φ₁ (X v) ∈ (degGe 2 : Ideal (MvPolynomial σ ℂ)))
    (k : ℕ) (p : MvPolynomial τ ℂ) (hp : constantCoeff p = 0) (hk : p.totalDegree ≤ k) :
    homFrac N D k p - Φ₁ (homogeneousComponent 1 p) ∈
      (degGe 2 : Ideal (MvPolynomial σ ℂ)) := by
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · have hp0 : p = 0 := by
      have htd : p.totalDegree = 0 := Nat.le_zero.1 (h0 ▸ hk)
      rw [totalDegree_eq_zero_iff_eq_C] at htd
      rw [htd, ← constantCoeff_eq, hp, C_0]
    subst hp0
    have : homFrac N D k (0 : MvPolynomial τ ℂ) = 0 := by simp [homFrac]
    rw [this, map_zero, map_zero, sub_zero]
    exact zero_mem _
  · exact homFrac_sub_mem_degGe N D Φ₁ h1 hD h2 hpos (mem_degGe_one hp)

/-- For `D'` with constant coefficient `1`, `homFrac N D k D' ≡ 1` modulo `degGe 1`. -/
theorem homFrac_sub_one_mem (N : τ → MvPolynomial σ ℂ) (D : MvPolynomial σ ℂ)
    (Φ₁ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) (h1 : ∀ v, (Φ₁ (X v)).IsHomogeneous 1)
    (hD : constantCoeff D = 1)
    (h2 : ∀ v, N v - Φ₁ (X v) ∈ (degGe 2 : Ideal (MvPolynomial σ ℂ)))
    (k : ℕ) (p : MvPolynomial τ ℂ) (hp : constantCoeff p = 1) :
    homFrac N D k p - 1 ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ)) := by
  have h := homFrac_sub_mem_degGe N D Φ₁ h1 hD h2 (Nat.zero_le k) (mem_degGe_zero p)
  rwa [homogeneousComponent_zero, ← constantCoeff_eq, hp, C_1, map_one] at h

/-- Under the hypotheses of `tcEquiv_of_fracMaps` for one direction, the composite of the two
linear parts fixes each coordinate `X v` modulo the tangent cone ideal of `I`. -/
theorem comp_linear_sub_X_mem (I : Ideal (MvPolynomial σ ℂ))
    (N : τ → MvPolynomial σ ℂ) (D : MvPolynomial σ ℂ)
    (N' : σ → MvPolynomial τ ℂ) (D' : MvPolynomial τ ℂ)
    (hD : constantCoeff D = 1) (hD' : constantCoeff D' = 1)
    (hN : ∀ v, constantCoeff (N v) = 0) (hN' : ∀ v, constantCoeff (N' v) = 0)
    (v : σ) (k : ℕ) (hk : (N' v).totalDegree ≤ k) (u : MvPolynomial σ ℂ)
    (hu : constantCoeff u ≠ 0)
    (huf : u * (homFrac N D k (N' v) - X v * homFrac N D k D') ∈ I) :
    X v - aeval (fun w => homogeneousComponent 1 (N w))
      (aeval (fun v => homogeneousComponent 1 (N' v)) (X v : MvPolynomial σ ℂ)) ∈
      tangentConeIdeal I := by
  set ψ₁ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
    aeval (fun w => homogeneousComponent 1 (N w)) with hψ
  have h1 : ∀ w, (ψ₁ (X w)).IsHomogeneous 1 := fun w => by
    rw [hψ, aeval_X]
    exact homogeneousComponent_isHomogeneous 1 (N w)
  have h2 : ∀ w, N w - ψ₁ (X w) ∈ (degGe 2 : Ideal (MvPolynomial σ ℂ)) := fun w => by
    rw [hψ, aeval_X]
    exact sub_homogeneousComponent_mem (mem_degGe_one (hN w))
  rw [aeval_X]
  have hA := homFrac_sub_linear_mem N D ψ₁ h1 hD h2 k (N' v) (hN' v) hk
  have hB := mul_mem_degGe (X_mem_degGe_one v) (homFrac_sub_one_mem N D ψ₁ h1 hD h2 k D' hD')
  have hhom : (ψ₁ (homogeneousComponent 1 (N' v)) - X v).IsHomogeneous 1 :=
    (homogeneousSubmodule σ ℂ 1).sub_mem
      (isWeightedHomogeneous_algHom (wσ := (1 : τ → ℕ)) (wτ := (1 : σ → ℕ)) ψ₁ h1
        (homogeneousComponent_isHomogeneous 1 (N' v)))
      (isHomogeneous_X ℂ v)
  have hcong : (homFrac N D k (N' v) - X v * homFrac N D k D') -
      (ψ₁ (homogeneousComponent 1 (N' v)) - X v) ∈ (degGe 2 : Ideal (MvPolynomial σ ℂ)) := by
    have := sub_mem hA hB
    have he : homFrac N D k (N' v) - ψ₁ (homogeneousComponent 1 (N' v)) -
        X v * (homFrac N D k D' - 1) =
        (homFrac N D k (N' v) - X v * homFrac N D k D') -
          (ψ₁ (homogeneousComponent 1 (N' v)) - X v) := by ring
    rwa [he] at this
  have h := linear_mem_tangentConeIdeal I _ _ u hhom hcong hu huf
  have := (tangentConeIdeal I).neg_mem h
  rwa [neg_sub] at this

/- Proof (source). Not a step of the note. In TeX:

Let $\psi_1 : \mathbb{C}[\tau] \to \mathbb{C}[\sigma]$ send $y_w$ to the linear part of $N_w$,
and $\varphi_1 : \mathbb{C}[\sigma] \to \mathbb{C}[\tau]$ send $x_v$ to the linear part of
$N'_v$. Since $N_w(0) = 0$, $N_w \equiv \psi_1(y_w)$ modulo degree $2$, and likewise for $N'$.
By the statement on tangent cones under a map with a denominator, $\psi_1$ maps the tangent cone
ideal $T'$ of $I'$ into the tangent cone ideal $T$ of $I$, and $\varphi_1$ maps $T$ into $T'$.

Fix $v \in \sigma$, with $k$ and $u$ as in the hypothesis, and put
$f := D^k N'_v(N/D) - x_v\, D^k D'(N/D)$, so that $u f \in I$ and $u(0) \ne 0$. Since
$N'_v(0) = 0$, $D^k N'_v(N/D) \equiv \psi_1(\varphi_1(x_v))$ modulo degree $2$ (if $k = 0$ then
$N'_v = 0$ and both sides vanish). Since $D'(0) = 1$, $D^k D'(N/D) \equiv 1$ modulo degree $1$.
Hence $f \equiv \psi_1(\varphi_1(x_v)) - x_v$ modulo degree $2$, and this linear form lies in
$T$. So $\psi_1 \varphi_1$ fixes every coordinate modulo $T$, hence every polynomial modulo $T$.
In the same way $\varphi_1 \psi_1$ fixes every polynomial modulo $T'$. The maps
$\mathbb{C}[\sigma]/T \to \mathbb{C}[\tau]/T'$ and $\mathbb{C}[\tau]/T' \to \mathbb{C}[\sigma]/T$
induced by $\varphi_1$ and $\psi_1$ are therefore mutually inverse, and the first sends the class
of $x_v$ to the class of the linear part of $N'_v$. -/
/-- **Tangent cones of two subschemes identified by maps with denominators.** Let `N/D` (from the
coordinates `σ` to `τ`) and `N'/D'` (from `τ` to `σ`) be maps with `D(0) = D'(0) = 1` and numerators
vanishing at `0`. Suppose that, each after multiplying by a polynomial `u` with `u(0) ≠ 0`:
`D^k g(N/D) ∈ I` for `g ∈ I'` (with `k` the total degree of `g`), `D'^k f(N'/D') ∈ I'` for
`f ∈ I`, and the two composites are the identity on the coordinates modulo `I` and `I'`
(`hcomp`, `hcomp'`). Then there is an isomorphism `ℂ[σ]/TC(I) ≅ ℂ[τ]/TC(I')` of the quotients by
the tangent cone ideals that sends the class of `X v` to the class of the linear part of `N' v`. -/
theorem tcEquiv_of_fracMaps (I : Ideal (MvPolynomial σ ℂ)) (I' : Ideal (MvPolynomial τ ℂ))
    (N : τ → MvPolynomial σ ℂ) (D : MvPolynomial σ ℂ)
    (N' : σ → MvPolynomial τ ℂ) (D' : MvPolynomial τ ℂ)
    (hD : constantCoeff D = 1) (hD' : constantCoeff D' = 1)
    (hN : ∀ v, constantCoeff (N v) = 0) (hN' : ∀ v, constantCoeff (N' v) = 0)
    (hfwd : ∀ g ∈ I', ∃ u : MvPolynomial σ ℂ, constantCoeff u ≠ 0 ∧
      u * homFrac N D g.totalDegree g ∈ I)
    (hbwd : ∀ f ∈ I, ∃ u : MvPolynomial τ ℂ, constantCoeff u ≠ 0 ∧
      u * homFrac N' D' f.totalDegree f ∈ I')
    (hcomp : ∀ v : σ, ∃ k : ℕ, (N' v).totalDegree ≤ k ∧ D'.totalDegree ≤ k ∧
      ∃ u : MvPolynomial σ ℂ, constantCoeff u ≠ 0 ∧
        u * (homFrac N D k (N' v) - X v * homFrac N D k D') ∈ I)
    (hcomp' : ∀ w : τ, ∃ k : ℕ, (N w).totalDegree ≤ k ∧ D.totalDegree ≤ k ∧
      ∃ u : MvPolynomial τ ℂ, constantCoeff u ≠ 0 ∧
        u * (homFrac N' D' k (N w) - X w * homFrac N' D' k D) ∈ I') :
    ∃ e : (MvPolynomial σ ℂ ⧸ tangentConeIdeal I) ≃ₐ[ℂ]
        (MvPolynomial τ ℂ ⧸ tangentConeIdeal I'),
      ∀ v : σ, e (Ideal.Quotient.mk _ (X v)) =
        Ideal.Quotient.mk _ (homogeneousComponent 1 (N' v)) := by
  set ψ₁ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
    aeval (fun w => homogeneousComponent 1 (N w)) with hψ
  set φ₁ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ :=
    aeval (fun v => homogeneousComponent 1 (N' v)) with hφ
  have hψT : ∀ g ∈ tangentConeIdeal I', ψ₁ g ∈ tangentConeIdeal I :=
    tangentCone_frac_mem I I' N D ψ₁
      (fun w => by
        rw [hψ, aeval_X]
        exact homogeneousComponent_isHomogeneous 1 (N w)) hD
      (fun w => by
        rw [hψ, aeval_X]
        exact sub_homogeneousComponent_mem (mem_degGe_one (hN w))) hfwd
  have hφT : ∀ f ∈ tangentConeIdeal I, φ₁ f ∈ tangentConeIdeal I' :=
    tangentCone_frac_mem I' I N' D' φ₁
      (fun v => by
        rw [hφ, aeval_X]
        exact homogeneousComponent_isHomogeneous 1 (N' v)) hD'
      (fun v => by
        rw [hφ, aeval_X]
        exact sub_homogeneousComponent_mem (mem_degGe_one (hN' v))) hbwd
  have hX : ∀ v : σ, X v - (ψ₁.comp φ₁) (X v) ∈ tangentConeIdeal I := by
    intro v
    obtain ⟨k, hk, -, u, hu, huf⟩ := hcomp v
    exact comp_linear_sub_X_mem I N D N' D' hD hD' hN hN' v k hk u hu huf
  have hX' : ∀ w : τ, X w - (φ₁.comp ψ₁) (X w) ∈ tangentConeIdeal I' := by
    intro w
    obtain ⟨k, hk, -, u, hu, huf⟩ := hcomp' w
    exact comp_linear_sub_X_mem I' N' D' N D hD' hD hN' hN w k hk u hu huf
  have hker : ∀ a ∈ tangentConeIdeal I,
      ((Ideal.Quotient.mkₐ ℂ (tangentConeIdeal I')).comp φ₁) a = 0 := fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (hφT a ha)
  have hker' : ∀ a ∈ tangentConeIdeal I',
      ((Ideal.Quotient.mkₐ ℂ (tangentConeIdeal I)).comp ψ₁) a = 0 := fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (hψT a ha)
  let L := Ideal.Quotient.liftₐ (tangentConeIdeal I)
    ((Ideal.Quotient.mkₐ ℂ (tangentConeIdeal I')).comp φ₁) hker
  let L' := Ideal.Quotient.liftₐ (tangentConeIdeal I')
    ((Ideal.Quotient.mkₐ ℂ (tangentConeIdeal I)).comp ψ₁) hker'
  have hL : ∀ f, L (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (φ₁ f) := fun f => rfl
  have hL' : ∀ g, L' (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ (ψ₁ g) := fun g => rfl
  have h12 : L.comp L' = AlgHom.id ℂ _ := by
    apply AlgHom.ext
    intro y
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [AlgHom.comp_apply, hL', hL, AlgHom.id_apply]
    exact (Ideal.Quotient.eq.2 (sub_algHom_mem _ (φ₁.comp ψ₁) hX' g)).symm
  have h21 : L'.comp L = AlgHom.id ℂ _ := by
    apply AlgHom.ext
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [AlgHom.comp_apply, hL, hL', AlgHom.id_apply]
    exact (Ideal.Quotient.eq.2 (sub_algHom_mem _ (ψ₁.comp φ₁) hX f)).symm
  refine ⟨AlgEquiv.ofAlgHom L L' h12 h21, fun v => ?_⟩
  show L (Ideal.Quotient.mk _ (X v)) = _
  rw [hL, hφ, aeval_X]

end

end WGA

end UnionCorr
