import StanleyConj.GenTCMaps

/-!
# Tangent cones of two sets related by polynomial charts

General commutative algebra, used for the rank reduction of the hook germ
(`HookRibbonBlockMaps.lean`). The statements are elementary and no source is used.

Let `S ⊆ ℂ^σ` and `W ⊆ ℂ^τ` be sets with points `p`, `q`, and let `F : ℂ^σ → ℂ^τ`,
`G : ℂ^τ → ℂ^σ` be polynomial maps such that `F` maps the part of `S` where a polynomial `u` is
nonzero into `W`, and `G` maps the part of `W` where `u'` is nonzero into `S`, with `u(p) ≠ 0`
and `u'(q) ≠ 0`. Let `φ`, `ψ` be the linear parts of `F` at `p` and of `G` at `q`.
`tcAt_eq_comap_of_charts` states: if `ψ φ = 1` on the coordinates and `1 - φ ψ` maps the
coordinates into the tangent cone ideal of `S` at `p`, then the tangent cone ideal of `S` at `p`
is the preimage under `ψ` of the tangent cone ideal of `W` at `q`, and `ψ` is surjective. The
maps `F` and `G` need not be inverse to each other.

It is `eq_comap_of_maps` with both inclusions supplied by `tangentCone_map_mem`, as in the
proof of `UnionCorr.KTT.BasePt.schurTC_comap`, for arbitrary sets and base points.

* `vanishingIdeal_cylinder`: the ideal of `S × ℂ^β` is the extension of the ideal of `S`.
* `tcAt_zero`: the tangent cone at the origin.
-/

open MvPolynomial Geo

namespace UnionCorr

open StairTC

noncomputable section

variable {σ τ : Type*}

/-- Substitution followed by evaluation is evaluation at the values of the substituted
polynomials. -/
theorem eval_aeval_fun (z : σ → ℂ) (g : τ → MvPolynomial σ ℂ) (f : MvPolynomial τ ℂ) :
    eval z (aeval g f) = eval (fun v => eval z (g v)) f := by
  have h : (eval z).comp (aeval g : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom =
      eval (fun v => eval z (g v)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro v
      simp
  exact RingHom.congr_fun h f

/-- The translate of a coordinate. -/
theorem transl_X' (p : σ → ℂ) (v : σ) : Window.transl p (X v) = X v + C (p v) := by
  simp [Window.transl]

/-- The translation by `0` is the identity. -/
theorem transl_zero' (f : MvPolynomial σ ℂ) : Window.transl (0 : σ → ℂ) f = f := by
  have h : Window.transl (0 : σ → ℂ) = AlgHom.id ℂ (MvPolynomial σ ℂ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [Window.transl]
  rw [h]
  rfl

/-- The tangent cone at the origin is the tangent cone ideal. -/
theorem tcAt_zero (J : Ideal (MvPolynomial σ ℂ)) : tcAt J 0 = tangentConeIdeal J := by
  have h : J.map (Window.transl (0 : σ → ℂ)) = J := by
    have h' : (Window.transl (0 : σ → ℂ) : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ) =
        RingHom.id _ := RingHom.ext transl_zero'
    change J.map (Window.transl (0 : σ → ℂ) : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ) = J
    rw [h', Ideal.map_id]
  rw [tcAt, h]

/-- **The ideal of `S × ℂ^β`** is the extension of the ideal of `S`. -/
theorem vanishingIdeal_cylinder {α β : Type*} (S : Set (α → ℂ)) :
    vanishingIdeal ℂ {z : α ⊕ β → ℂ | (fun a => z (Sum.inl a)) ∈ S} =
      (vanishingIdeal ℂ S).map (rename (Sum.inl : α → α ⊕ β)) := by
  ext G
  constructor
  · intro hG
    apply mem_map_rename_inl_vanishing
    intro z hz w
    exact (mem_vanishingIdeal_iff.1 hG) (Sum.elim z w) hz
  · intro hG
    rw [mem_vanishingIdeal_iff]
    intro z hz
    have e : z = Sum.elim (fun a => z (Sum.inl a)) (fun b => z (Sum.inr b)) := by
      funext v
      cases v <;> rfl
    rw [e]
    exact eval_eq_zero_of_mem_map_rename_inl S G hG hz _

/-- One inclusion of `tcAt_eq_comap_of_charts`: the linear part of a polynomial map that sends
the part of `S` with `u ≠ 0` into `W` maps the tangent cone ideal of `W` at `q` into that of `S`
at `p`. -/
theorem tcAt_map_mem_of_chart (S : Set (σ → ℂ)) (W : Set (τ → ℂ)) (p : σ → ℂ) (q : τ → ℂ)
    (F : τ → MvPolynomial σ ℂ) (φ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ)
    (u : MvPolynomial σ ℂ) (hu : eval p u ≠ 0)
    (hF : ∀ z ∈ S, eval z u ≠ 0 → (fun v => eval z (F v)) ∈ W)
    (hφ : ∀ v, (φ (X v)).IsHomogeneous 1)
    (hFφ : ∀ v, Window.transl p (F v) - C (q v) - φ (X v) ∈
      (degGe 2 : Ideal (MvPolynomial σ ℂ))) :
    ∀ g ∈ tcAt (vanishingIdeal ℂ W) q, φ g ∈ tcAt (vanishingIdeal ℂ S) p := by
  intro g hg
  refine tangentCone_map_mem ((Window.transl p).comp ((aeval F).comp (Window.transl (-q)))) φ
    ((vanishingIdeal ℂ S).map (Window.transl p)) ((vanishingIdeal ℂ W).map (Window.transl q))
    hφ ?_ (Window.transl p u) ?_ ?_ g hg
  · intro v
    have e : ((Window.transl p).comp ((aeval F).comp (Window.transl (-q)))) (X v) =
        Window.transl p (F v) - C (q v) := by
      simp [transl_X', sub_eq_add_neg]
    rw [e]
    exact hFφ v
  · rw [constantCoeff_transl]
    exact hu
  · intro g hg
    have hsurj : Function.Surjective
        (Window.transl q : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial τ ℂ) :=
      fun f => ⟨_, transl_transl_neg q f⟩
    obtain ⟨g', hg', rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1 hg
    have h1 : Window.transl (-q) (Window.transl q g') = g' := by
      have := transl_transl_neg (-q) g'
      rwa [neg_neg] at this
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h1, ← _root_.map_mul]
    apply Ideal.mem_map_of_mem
    rw [mem_vanishingIdeal_iff]
    intro z hz
    rw [aeval_eq_eval, _root_.map_mul, eval_aeval_fun]
    by_cases hδ : eval z u = 0
    · rw [hδ, zero_mul]
    · have h2 := (mem_vanishingIdeal_iff.1 hg') _ (hF z hz hδ)
      rw [aeval_eq_eval] at h2
      rw [h2, mul_zero]

/-- **Tangent cones of two sets related by polynomial charts.** Let `F` map the part of `S`
with `u ≠ 0` into `W` and `G` the part of `W` with `u' ≠ 0` into `S`, with `u(p) ≠ 0` and
`u'(q) ≠ 0`. Let `φ`, `ψ` send the coordinates to linear forms, with `F(· + p) - q ≡ φ` and
`G(· + q) - p ≡ ψ` modulo `degGe 2` on the coordinates. If `ψ φ = 1` on the coordinates and
`1 - φ ψ` maps the coordinates into the tangent cone ideal of `S` at `p`, then that ideal is the
preimage under `ψ` of the tangent cone ideal of `W` at `q`, and `ψ` is surjective. -/
theorem tcAt_eq_comap_of_charts (S : Set (σ → ℂ)) (W : Set (τ → ℂ)) (p : σ → ℂ) (q : τ → ℂ)
    (F : τ → MvPolynomial σ ℂ) (G : σ → MvPolynomial τ ℂ)
    (φ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) (ψ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (u : MvPolynomial σ ℂ) (u' : MvPolynomial τ ℂ) (hu : eval p u ≠ 0) (hu' : eval q u' ≠ 0)
    (hF : ∀ z ∈ S, eval z u ≠ 0 → (fun v => eval z (F v)) ∈ W)
    (hG : ∀ w ∈ W, eval w u' ≠ 0 → (fun v => eval w (G v)) ∈ S)
    (hφ : ∀ v, (φ (X v)).IsHomogeneous 1) (hψ : ∀ v, (ψ (X v)).IsHomogeneous 1)
    (hFφ : ∀ v, Window.transl p (F v) - C (q v) - φ (X v) ∈
      (degGe 2 : Ideal (MvPolynomial σ ℂ)))
    (hGψ : ∀ v, Window.transl q (G v) - C (p v) - ψ (X v) ∈
      (degGe 2 : Ideal (MvPolynomial τ ℂ)))
    (hψφ : ∀ v, ψ (φ (X v)) = X v)
    (hbad : ∀ v, X v - φ (ψ (X v)) ∈ tcAt (vanishingIdeal ℂ S) p) :
    tcAt (vanishingIdeal ℂ S) p = (tcAt (vanishingIdeal ℂ W) q).comap ψ ∧
      Function.Surjective ψ :=
  eq_comap_of_maps _ _ ψ φ (tcAt_map_mem_of_chart W S q p G ψ u' hu' hG hψ hGψ)
    (tcAt_map_mem_of_chart S W p q F φ u hu hF hφ hFφ) hψφ hbad

end

end UnionCorr
