import StanleyConj.GenTCMaps
import StanleyConj.KTTDefs

/-!
# Tangent cones under two polynomial maps inverse to each other on two subschemes

Proves that two subschemes of affine spaces that correspond under two polynomial maps inverse to
each other have isomorphic tangent cones at corresponding points (`tcIso_of_maps`), with the
isomorphism linear and weight preserving.

**Sources.** `hook_model_algebraic.tex` (version of 8 December 2026, called the note below, ours,
unpublished and not refereed), Lemma 6.1 (`lem:low`) and its proof, Step 23.

Let `Θ = F^*` and `Ξ = G^*` be the pull-backs by polynomial maps `F : ℂ^σ → ℂ^τ` and
`G : ℂ^τ → ℂ^σ` with `F(0) = q` and `G(q) = 0`, such that `F ∘ G` is the identity, `G ∘ F` is the
identity on the zero set of an ideal `I` of `ℂ[σ]`, `Θ` maps an ideal `J` of `ℂ[τ]` into `I` and
`Ξ` maps `I` into `J`. Then the coordinate rings of the tangent cones of `Z(I)` at `0` and of `Z(J)`
at `q` are isomorphic (`tcIso_of_maps`). The isomorphism sends each coordinate to the class of a
linear form, and it preserves the weights when the coordinates of `ℂ^σ` and `ℂ^τ` have weights
for which `G` is homogeneous and `q` has nonzero coordinates only in weight `0`.

* `linPart Φ`: the linear part of an algebra map `Φ`, the substitution sending each coordinate to
  the component of degree `1` of its image under `Φ`.
* `homogeneousComponent_one_comp`: on a coordinate, the component of degree `1` of `Ψ ∘ Φ` is
  `linPart Ψ ∘ linPart Φ`, when `Φ` and `Ψ` send the coordinates to polynomials with constant
  coefficient `0`.
* `isWeightedHomogeneous_transl`: the translation by a point whose nonzero coordinates have
  weight `0` preserves weighted homogeneity.
-/

open MvPolynomial

namespace UnionCorr

namespace KTT

namespace Hook

open StairTC StairTC.FreeAux

noncomputable section

section LinearPart

variable {σ τ : Type*}

/-- The linear part of an algebra map `Φ`: the substitution sending each coordinate `X v` to the
component of degree `1` of `Φ (X v)`. -/
def linPart (Φ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) :
    MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun v => homogeneousComponent 1 (Φ (X v))

theorem linPart_X (Φ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) (v : τ) :
    linPart Φ (X v) = homogeneousComponent 1 (Φ (X v)) := by
  rw [linPart, aeval_X]

theorem linPart_X_isHomogeneous (Φ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) (v : τ) :
    (linPart Φ (X v)).IsHomogeneous 1 := by
  rw [linPart_X]
  exact homogeneousComponent_isHomogeneous 1 _

theorem constantCoeff_linPart_X (Φ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) (v : τ) :
    constantCoeff (linPart Φ (X v)) = 0 :=
  constantCoeff_of_mem_degGe_one (mem_degGe_of_isHomogeneous (linPart_X_isHomogeneous Φ v))

/-- If each coordinate is sent to a polynomial with constant coefficient `0`, then `Φ` and its
linear part agree on the coordinates modulo `degGe 2`. -/
theorem sub_linPart_mem (Φ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ)
    (hΦ : ∀ v, constantCoeff (Φ (X v)) = 0) (v : τ) :
    Φ (X v) - linPart Φ (X v) ∈ (degGe 2 : Ideal (MvPolynomial σ ℂ)) := by
  rw [linPart_X]
  exact sub_homogeneousComponent_mem (mem_degGe_one (hΦ v))

/-- **The linear part of a composite.** If `Φ` and `Ψ` send the coordinates to polynomials with
constant coefficient `0`, then the component of degree `1` of `Ψ (Φ (X v))` is
`linPart Ψ (linPart Φ (X v))`. -/
theorem homogeneousComponent_one_comp (Φ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ)
    (Ψ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ) (hΦ : ∀ v, constantCoeff (Φ (X v)) = 0)
    (hΨ : ∀ v, constantCoeff (Ψ (X v)) = 0) (v : τ) :
    homogeneousComponent 1 (Ψ (Φ (X v))) = linPart Ψ (linPart Φ (X v)) := by
  have h1 : ∀ u, linPart Ψ (X u) ∈ (degGe 1 : Ideal (MvPolynomial τ ℂ)) := fun u =>
    mem_degGe_of_isHomogeneous (linPart_X_isHomogeneous Ψ u)
  have ha := algHom_sub_mem_degGe Ψ (linPart Ψ) h1 (sub_linPart_mem Ψ hΨ)
    (mem_degGe_one (hΦ v))
  have hb : linPart Ψ (Φ (X v) - linPart Φ (X v)) ∈ (degGe 2 : Ideal (MvPolynomial τ ℂ)) :=
    algHom_mem_degGe (linPart Ψ) (constantCoeff_linPart_X Ψ) (sub_linPart_mem Φ hΦ v)
  have hc := add_mem ha hb
  rw [map_sub, sub_add_sub_cancel] at hc
  have hhom : (linPart Ψ (linPart Φ (X v))).IsHomogeneous 1 :=
    isWeightedHomogeneous_algHom (wσ := (1 : σ → ℕ)) (wτ := (1 : τ → ℕ)) (linPart Ψ)
      (linPart_X_isHomogeneous Ψ) (linPart_X_isHomogeneous Φ v)
  have h0 := homogeneousComponent_eq_zero_of_mem_degGe hc
  rw [map_sub, sub_eq_zero, homogeneousComponent_of_mem hhom, if_pos rfl] at h0
  exact h0

end LinearPart

section Weights

variable {τ M : Type*} [AddCommMonoid M]

/-- A component of a fixed total degree of a weighted homogeneous polynomial is weighted
homogeneous of the same weight. -/
theorem isWeightedHomogeneous_homogeneousComponent {w : τ → M} {f : MvPolynomial τ ℂ} {m : M}
    (hf : IsWeightedHomogeneous w f m) (k : ℕ) :
    IsWeightedHomogeneous w (homogeneousComponent k f) m := by
  intro d hd
  apply hf
  rw [coeff_homogeneousComponent] at hd
  split_ifs at hd
  · exact hd
  · exact absurd rfl hd

theorem transl_X (p : τ → ℂ) (v : τ) : Window.transl p (X v) = X v + C (p v) := by
  rw [Window.transl, aeval_X]

/-- The translation by a point `p` whose nonzero coordinates have weight `0` preserves weighted
homogeneity. -/
theorem isWeightedHomogeneous_transl (w : τ → M) (p : τ → ℂ) (hp : ∀ v, p v ≠ 0 → w v = 0)
    {f : MvPolynomial τ ℂ} {m : M} (hf : IsWeightedHomogeneous w f m) :
    IsWeightedHomogeneous w (Window.transl p f) m := by
  refine isWeightedHomogeneous_algHom (Window.transl p) (fun v => ?_) hf
  rw [transl_X]
  refine (isWeightedHomogeneous_X ℂ w v).add ?_
  by_cases h : p v = 0
  · rw [h, C_0]
    exact isWeightedHomogeneous_zero ℂ w _
  · rw [hp v h]
    exact isWeightedHomogeneous_C w (p v)

/-- Translating `f` by `p` and then by `-p` gives back `f`. -/
theorem transl_neg_transl (p : τ → ℂ) (f : MvPolynomial τ ℂ) :
    Window.transl (-p) (Window.transl p f) = f := by
  have h := transl_transl_neg (-p) f
  rwa [neg_neg] at h

end Weights

section Main

/- Proof (source). `hook_model_algebraic.tex`, Lemma 6.1 (`lem:low`), Step 23:

If $G$ has no term of degree less than $d$ and $G_d$ is its part of degree $d$, then
$G\circ F'-G_d\circ L'$ has no term of degree less than $d+1$: each coordinate of $F'$ is the
corresponding coordinate of $L'$ plus terms of degree at least $2$. Let $G\in I$ with lowest form
$G_d$. Then $G\circ F'\in I'$ by (a), and $G_d\circ L'$ is $0$ or the lowest form of $G\circ F'$;
in both cases $G_d\circ L'\in\init_0(I')$. The lowest forms generate $\init_0(I)$ and
$G\mapsto G\circ L'$ is a homomorphism of algebras, so it maps $\init_0(I)$ into $\init_0(I')$.
With $F$, $I'$, $I$ in the places of $F'$, $I$, $I'$, the first part of (a) gives that
$f\mapsto f\circ L$ maps $\init_0(I')$ into $\init_0(I)$. The linear part of $F\circ F'$ is
$L\circ L'$, so $L\circ L'=\mathrm{id}$ by (b). The polynomial $x_i-x_i\circ F'\circ F\in I$ has
no constant term, and its part of degree $1$ is $x_i-x_i\circ L'\circ L$, which is therefore $0$
or the lowest form of an element of $I$. So the two homomorphisms $G\mapsto G$ and
$G\mapsto G\circ L'\circ L$ from $\CC[V]$ to $\CC[V]/\init_0(I)$ agree on the coordinates, hence
everywhere. The two induced maps are therefore mutually inverse.

The Lean proof departs from the note in two places.

(1) The translations. In the note both maps fix the origin. In Step 24 they are
$F = \Theta(a_T + \cdot) - y_T$ and $F' = \Xi(y_T + \cdot) - a_T$. Here the coordinates of
$\CC^\sigma$ are already centred at the point, $\Theta = F^*$ with $F(0) = q$ and $\Xi = G^*$ with
$G(q) = 0$. With $\tau_p f = f(\cdot + p)$, the pull-backs by the maps $F - q$ and $G(\cdot + q)$,
which fix the origins, are $\Phi = \Theta\circ\tau_{-q}$ and $\Psi = \tau_q\circ\Xi$. Their values
on the coordinates have constant coefficient $0$ because $\Theta(x_v)(0) = q_v$ and
$\Xi(x_v)(q) = 0$. Then $\Psi\Phi(x_v) = x_v$ for the coordinates of
$\CC^\tau$ (condition (b)), $\Phi\Psi = \Theta\Xi$ (condition (c)), $\Psi$ maps $I$ into the ideal
$\tau_q(J)$ of $Z(J) - q$ and $\Phi$ maps $\tau_q(J)$ into $I$ (condition (a)). With
$\varphi$, $\psi$ the linear parts of $\Phi$, $\Psi$ (`linPart`), `tangentCone_map_mem` with
$u = 1$ gives the two inclusions of tangent cone ideals, `homogeneousComponent_one_comp` gives
$\psi\varphi(x_v) = x_v$ and that the component of degree $1$ of $x_v - \Theta\Xi(x_v)$ is
$x_v - \varphi\psi(x_v)$, and `eq_comap_of_maps`, `exists_quotEquiv` give the isomorphism induced
by $\psi$.

(2) The weights. The note obtains the weights of the linear forms in Step 24 from the
homogeneity of the coordinates of $F'$. Here this is a hypothesis: each $\Xi(x_v)$ is weighted
homogeneous of the weight of $x_v$, and $q_v \ne 0$ only for coordinates of weight $0$. Then
$\tau_q$ preserves weighted homogeneity (`isWeightedHomogeneous_transl`), so $\Psi(x_v)$ is
weighted homogeneous of the weight of $x_v$, and so is its component of degree $1$, which is
$\psi(x_v)$, since its monomials are among those of $\Psi(x_v)$. -/
/-- **Tangent cones under two polynomial maps inverse to each other on two subschemes.** Let
`Θ = F^*` and `Ξ = G^*` with `F(0) = q`, `G(q) = 0`, `F ∘ G = id`, `G ∘ F = id` on `Z(I)`,
`Θ(J) ⊆ I` and `Ξ(I) ⊆ J`. Then the coordinate rings of the tangent cones of `Z(I)` at `0` and of
`Z(J)` at `q` are isomorphic, by an isomorphism sending each coordinate to the class of a linear
form. When the coordinates of `ℂ^σ` and `ℂ^τ` have weights `wσ`, `wτ` for which every `Ξ(X v)` is
weighted homogeneous of the weight of `v`, and `q` has nonzero coordinates only in weight `0`, the
isomorphism preserves the weights. -/
theorem tcIso_of_maps {σ τ : Type*} (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ))
    (q : τ → ℂ) (Θ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ)
    (Ξ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (hΘ : ∀ f ∈ J, Θ f ∈ I) (hΞ : ∀ g ∈ I, Ξ g ∈ J)
    (hΞΘ : ∀ v, Ξ (Θ (X v)) = X v) (hΘΞ : ∀ v, X v - Θ (Ξ (X v)) ∈ I)
    (hΘ0 : ∀ v, constantCoeff (Θ (X v)) = q v) (hΞ0 : ∀ v, eval q (Ξ (X v)) = 0)
    (wσ : σ → TBasis →₀ ℤ) (wτ : τ → TBasis →₀ ℤ) (hq : ∀ v, q v ≠ 0 → wτ v = 0)
    (hw : ∀ v, IsWeightedHomogeneous wτ (Ξ (X v)) (wσ v)) :
    ∃ e : (MvPolynomial σ ℂ ⧸ tangentConeIdeal I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ tcAt J q),
      IsLinearIso e ∧ IsEquivariant wσ wτ e := by
  -- the two maps fixing the origins
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ,
      Φ = Θ.comp (Window.transl (-q)) := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ,
      Ψ = (Window.transl q).comp Ξ := ⟨_, rfl⟩
  have hΦ0 : ∀ v, constantCoeff (Φ (X v)) = 0 := fun v => by
    rw [hΦ, AlgHom.comp_apply, transl_X, map_add, algHom_C, algebraMap_eq, map_add, hΘ0,
      constantCoeff_C, Pi.neg_apply, add_neg_cancel]
  have hΨ0 : ∀ v, constantCoeff (Ψ (X v)) = 0 := fun v => by
    rw [hΨ, AlgHom.comp_apply, constantCoeff_transl, hΞ0]
  have hΨΦ : ∀ v, Ψ (Φ (X v)) = X v := fun v => by
    rw [hΦ, hΨ, AlgHom.comp_apply, AlgHom.comp_apply, transl_X, map_add, algHom_C, algebraMap_eq,
      map_add, hΞΘ, algHom_C, algebraMap_eq, map_add, transl_X, algHom_C, algebraMap_eq,
      Pi.neg_apply, C_neg, add_neg_cancel_right]
  have hΦΨ : ∀ v, Φ (Ψ (X v)) = Θ (Ξ (X v)) := fun v => by
    rw [hΦ, hΨ, AlgHom.comp_apply, AlgHom.comp_apply, transl_neg_transl]
  -- the linear parts
  set φ := linPart Φ
  set ψ := linPart Ψ with hψ
  have hone : (constantCoeff (1 : MvPolynomial σ ℂ)) ≠ 0 := by
    rw [map_one]
    exact one_ne_zero
  have hone' : (constantCoeff (1 : MvPolynomial τ ℂ)) ≠ 0 := by
    rw [map_one]
    exact one_ne_zero
  -- condition (a): the two inclusions of tangent cone ideals
  have h21 : ∀ f ∈ tangentConeIdeal I, ψ f ∈ tcAt J q :=
    tangentCone_map_mem Ψ ψ (J.map (Window.transl q)) I (linPart_X_isHomogeneous Ψ)
      (sub_linPart_mem Ψ hΨ0) 1 hone' fun g hg => by
        rw [one_mul, hΨ, AlgHom.comp_apply]
        exact Ideal.mem_map_of_mem _ (hΞ g hg)
  have h12 : ∀ g ∈ tcAt J q, φ g ∈ tangentConeIdeal I :=
    tangentCone_map_mem Φ φ I (J.map (Window.transl q)) (linPart_X_isHomogeneous Φ)
      (sub_linPart_mem Φ hΦ0) 1 hone fun g hg => by
        have hsurj : Function.Surjective
            (Window.transl q : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial τ ℂ) :=
          fun f => ⟨_, transl_transl_neg q f⟩
        obtain ⟨f', hf', rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1 hg
        rw [one_mul, hΦ, AlgHom.comp_apply, transl_neg_transl]
        exact hΘ f' hf'
  -- condition (b): `ψ φ = 1`
  have hψφ : ∀ v, ψ (φ (X v)) = X v := fun v => by
    rw [← homogeneousComponent_one_comp Φ Ψ hΦ0 hΨ0 v, hΨΦ v,
      homogeneousComponent_of_mem (isHomogeneous_X ℂ v), if_pos rfl]
  -- condition (c): `1 - φ ψ` maps the coordinates into the tangent cone ideal of `I`
  have hbad : ∀ v, X v - φ (ψ (X v)) ∈ tangentConeIdeal I := fun v => by
    have hg1 : X v - Θ (Ξ (X v)) ∈ (degGe 1 : Ideal (MvPolynomial σ ℂ)) := by
      refine sub_mem (X_mem_degGe_one v) ?_
      rw [← hΦΨ v]
      exact algHom_mem_degGe Φ hΦ0 (mem_degGe_one (hΨ0 v))
    have h4 := homogeneousComponent_mem_tangentConeIdeal I (hΘΞ v) (k := 1) hg1
    rwa [map_sub, homogeneousComponent_of_mem (isHomogeneous_X ℂ v), if_pos rfl, ← hΦΨ v,
      homogeneousComponent_one_comp Ψ Φ hΨ0 hΦ0 v] at h4
  -- the isomorphism induced by `ψ`
  obtain ⟨hT, hs⟩ := eq_comap_of_maps (tangentConeIdeal I) (tcAt J q) ψ φ h21 h12 hψφ hbad
  obtain ⟨e, he⟩ := exists_quotEquiv _ _ ψ hT hs
  refine ⟨e, fun v => ⟨ψ (X v), linPart_X_isHomogeneous Ψ v, he _⟩,
    fun v => ⟨ψ (X v), ?_, he _⟩⟩
  rw [hψ, linPart_X, hΨ, AlgHom.comp_apply]
  exact isWeightedHomogeneous_homogeneousComponent (isWeightedHomogeneous_transl wτ q hq (hw v)) 1

end Main

end

end Hook

end KTT

end UnionCorr
