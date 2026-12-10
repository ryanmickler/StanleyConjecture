import StanleyConj.WGACor44Basis
import StanleyConj.WGALow

/-!
# Corollary 4.5: the linear changes of coordinates

`stanley/hidden_structure_2/window_germ_algebraic.tex` (version of 8 December 2026, numbering of
the build of 8 December 2026, ours and unpublished, called the note), proof of Corollary 4.5
(`cor:low`, lines 670–679). The note passes to "the polynomial ring over `ℂ[gl_S² × 𝔸_ν]/in(𝔧)`
on a basis `s_1, …, s_M` of the dual of `T ⊕ Nm_PQ`", chosen so that the forms `Λ(·)_{k,c}` are
`s_1, …, s_r`. In the Lean proof this change of coordinates is the pull-back `pullLin`
(`WindowDefs.lean`) along linear maps between coordinate spaces.

Notation as in `WGAChartDefs.lean` (`𝔸`, its coordinates `AVar`, the point `p = aPt`, the matrix
`ℰ = calE`) and `WGACor44Basis.lean` (`Nm ⊕ Nm_PQ`, `T ⊕ Nm_PQ`, `Λ`, `K`). `r = bdNum μ lam` is
the number of the pairs `(k, c)` with `k ∈ S` and `c ∈ B^∂`, `N = dim K`, and for a basis `b`
indexed by `Fin r ⊕ Fin N` we write `b_i = b_{inl i}` and `b_{N,k} = b_{inr k}`.

* `gam0 D`: the map `(a, s, t) ↦ (Σ_i s_i b_i + Σ_k t_k b_{N,k}, a)` from
  `gl_S² × 𝔸_ν × ℂ^r × ℂ^N` to `𝔸` (in the coordinates centred at `p`), for a basis `b` of
  `T ⊕ Nm_PQ` adapted to `Λ` (`BData`, from `exists_basis`). Its pull-back sends the coordinates
  of `gl_S² × 𝔸_ν` to themselves and the coordinates of `𝔸_μ × 𝔸_PQ` to linear forms in `s`, `t`.
* `the0 D`: a left inverse of `gam0 D`, made of the coordinate forms `θ` of the basis.
* `xi D`: the map `(a, t) ↦ (a, -x Q̃_T + y P̃_T, t)` (the entries of `-betaL a` at the pairs
  `(k, c)`, `c ∈ B^∂`), and `xi' D`, the map `(a, s, t) ↦ (a, t)`, a left inverse of `xi D`.
* `lp φ`: the linear form `Σ_v φ(e_v) X_v` of a linear functional `φ` on the coordinate space.
* `ellP i`: the linear part `Λ(·)_i + (x Q̃_T - y P̃_T)_i` of the `i`-th entry `fP i` of `ℰ`
  centred at `p` (`i` numbers the pairs `(k, c)` with `c ∈ B^∂`), and `betaP i`, the linear form
  `(x Q̃_T - y P̃_T)_i` on `gl_S² × 𝔸_ν`.

The helper declarations are in the namespace `UnionCorr.WGA.Cor44`.
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

namespace Cor44

open Window

noncomputable section

/-! ## Linear forms and pull-backs -/

section LP

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The linear form `Σ_v φ(e_v) X_v` of a linear functional `φ` on `σ → ℂ`. -/
def lp (φ : (σ → ℂ) →ₗ[ℂ] ℂ) : MvPolynomial σ ℂ := ∑ v, C (φ (Pi.single v 1)) * X v

/-- The value at `z` of the linear form `lp φ` is `φ(z)`. -/
theorem eval_lp (φ : (σ → ℂ) →ₗ[ℂ] ℂ) (z : σ → ℂ) : eval z (lp φ) = φ z := by
  have hz : z = ∑ v, z v • (Pi.single v 1 : σ → ℂ) := by
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hz]
  simp [lp, map_sum, mul_comm]

/-- The polynomial `lp φ` is homogeneous of degree `1`. -/
theorem lp_isHomogeneous (φ : (σ → ℂ) →ₗ[ℂ] ℂ) : (lp φ).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun v _ => isHomogeneous_C_mul_X _ v

omit [Fintype σ] [DecidableEq σ] in
/-- The pull-back along a linear map `A` of the coordinate `X_v` is the linear form of the
functional `z ↦ (A z)_v`. -/
theorem pullLin_X {τ : Type*} [Fintype τ] [DecidableEq τ] (A : (τ → ℂ) →ₗ[ℂ] (σ → ℂ)) (v : σ) :
    pullLin A (X v) = lp (LinearMap.proj v ∘ₗ A) := by
  simp [pullLin, lp]

omit [Fintype σ] [DecidableEq σ] in
/-- The value at `x` of the pull-back along `A` of `f` is the value of `f` at `A x`. -/
theorem eval_pullLin {τ : Type*} [Fintype τ] [DecidableEq τ] (A : (τ → ℂ) →ₗ[ℂ] (σ → ℂ))
    (x : τ → ℂ) (f : MvPolynomial σ ℂ) : eval x (pullLin A f) = eval (A x) f :=
  VertexAux.eval_pullLin A x f

omit [Fintype σ] [DecidableEq σ] in
/-- A pull-back along a linear map sends a coordinate to a polynomial homogeneous for the degrees
refined by the total degree, when the nonzero coefficients join coordinates of equal degree. -/
theorem pullLin_X_isWeightedHomogeneous {τ : Type*} [Fintype τ] [DecidableEq τ]
    (A : (τ → ℂ) →ₗ[ℂ] (σ → ℂ)) (wσ : σ → TBasis →₀ ℤ) (wτ : τ → TBasis →₀ ℤ) (v : σ)
    (h : ∀ t, A (Pi.single t 1) v ≠ 0 → wτ t = wσ v) :
    IsWeightedHomogeneous (refineW TBasis.deg wτ) (pullLin A (X v)) (refineW TBasis.deg wσ v) := by
  rw [pullLin_X, lp]
  refine IsWeightedHomogeneous.sum _ _ _ fun t _ => ?_
  by_cases ht : A (Pi.single t 1) v = 0
  · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
      Function.eval, ht, C_0, zero_mul]
    exact isWeightedHomogeneous_zero _ _ _
  · have h1 := (isWeightedHomogeneous_C (refineW TBasis.deg wτ)
      ((LinearMap.proj v ∘ₗ A) (Pi.single t 1))).mul
      (isWeightedHomogeneous_X ℂ (refineW TBasis.deg wτ) t)
    rw [zero_add] at h1
    have h2 : refineW TBasis.deg wτ t = refineW TBasis.deg wσ v := by
      simp only [refineW, h t ht]
    rwa [h2] at h1

end LP

/-- The ideal of lowest forms of the zero ideal is zero. -/
theorem tangentConeIdeal_bot' {σ : Type*} :
    tangentConeIdeal (⊥ : Ideal (MvPolynomial σ ℂ)) = ⊥ := by
  unfold tangentConeIdeal
  rw [Ideal.span_eq_bot]
  rintro _ ⟨f, hf, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_bot] at hf
  subst hf
  simp [lowForm]

/-! ## The data of a basis of `T ⊕ Nm_PQ` adapted to `Λ` -/

variable (μ ν lam : YoungDiagram)

/-- **A basis of `T ⊕ Nm_PQ` adapted to `Λ`**, with its coordinate forms and degrees: the data and
properties of `exists_basis`. -/
structure BData (μ ν lam : YoungDiagram) (N : ℕ) where
  /-- The basis vectors. -/
  b : Fin (bdNum μ lam) ⊕ Fin N → (TPQVar μ lam → ℂ)
  /-- The coordinate forms, extended to `Nm ⊕ Nm_PQ`. -/
  θ : Fin (bdNum μ lam) ⊕ Fin N → ((TPQVar μ lam → ℂ) →ₗ[ℂ] ℂ)
  /-- The degrees of the basis vectors of `K`. -/
  L : Fin N → TBasis →₀ ℤ
  mem : ∀ f, b f ∈ tanPQ μ lam
  lamL : ∀ i, Lam μ lam (b (Sum.inl i)) = unitE μ lam i
  lamR : ∀ k, Lam μ lam (b (Sum.inr k)) = 0
  dual : ∀ f g, θ f (b g) = if f = g then 1 else 0
  repr : ∀ u ∈ tanPQ μ lam, u = ∑ f, θ f u • b f
  wtL : ∀ i, b (Sum.inl i) ∈ wtPiece (tpqWt μ lam) (eWt μ lam (bdEnum μ lam i).1)
  wtR : ∀ k, b (Sum.inr k) ∈ wtPiece (tpqWt μ lam) (L k)
  deg : ∀ k, L k TBasis.deg = 0
  char : ∑ k, ex (L k) = coordChar (tpqWt μ lam) (kerLam μ lam)

/-- For `μ ⊆ λ`, `(0, 0) ∈ μ` and `N = dim K`, a basis of `T ⊕ Nm_PQ` adapted to `Λ`, with its
coordinate forms and degrees (`BData μ ν lam N`), exists. -/
theorem nonempty_bData (hμ : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) (N : ℕ)
    (hN : Module.finrank ℂ (kerLam μ lam) = N) : Nonempty (BData μ ν lam N) := by
  obtain ⟨b, θ, L, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exists_basis μ lam hμ h0 N hN
  exact ⟨⟨b, θ, L, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

variable {μ ν lam} {N : ℕ} (D : BData μ ν lam N)

/-! ## The coordinate spaces -/

/-- The coordinates of `gl_S² × 𝔸_ν × ℂ^r × ℂ^N`. -/
abbrev TA (μ ν lam : YoungDiagram) (N : ℕ) : Type :=
  ACoord μ ν lam ⊕ (Fin (bdNum μ lam) ⊕ Fin N)

/-- The coordinates of `gl_S² × 𝔸_ν × ℂ^N`. -/
abbrev TF (μ ν lam : YoungDiagram) (N : ℕ) : Type := ACoord μ ν lam ⊕ Fin N

/-- **The map `(a, s, t) ↦ (Σ_i s_i b_i + Σ_k t_k b_{N,k}, a)`** from `gl_S² × 𝔸_ν × ℂ^r × ℂ^N` to
`𝔸`, in the coordinates of `𝔸` centred at `p`. -/
def gam0 : (TA μ ν lam N → ℂ) →ₗ[ℂ] (AVar μ ν lam → ℂ) :=
  LinearMap.pi (Sum.elim (fun c => ∑ f, D.b f (Sum.inl c) • LinearMap.proj (Sum.inr f))
    (Sum.elim (fun q => ∑ f, D.b f (Sum.inr q) • LinearMap.proj (Sum.inr f))
      (fun a => LinearMap.proj (Sum.inl a))))

/-- **A left inverse of `gam0`**: `z ↦ (a, θ(u))` for `z = (u, a)`. -/
def the0 : (AVar μ ν lam → ℂ) →ₗ[ℂ] (TA μ ν lam N → ℂ) :=
  LinearMap.pi (Sum.elim (fun a => LinearMap.proj (ac μ ν lam a))
    (fun f => D.θ f ∘ₗ tpqL μ ν lam))

/-- **The map `(a, t) ↦ (a, -betaL(a), t)`** from `gl_S² × 𝔸_ν × ℂ^N` to
`gl_S² × 𝔸_ν × ℂ^r`, where the `i`-th coordinate of `-betaL(a)` is its entry at the `i`-th pair
`(k, c)`, `c ∈ B^∂`. -/
def xi (μ ν lam : YoungDiagram) (N : ℕ) : (TF μ ν lam N → ℂ) →ₗ[ℂ] (TA μ ν lam N → ℂ) :=
  LinearMap.pi (Sum.elim (fun a => LinearMap.proj (Sum.inl a))
    (Sum.elim (fun i => -(LinearMap.proj (bdEnum μ lam i).1 ∘ₗ betaL μ ν lam ∘ₗ
        LinearMap.funLeft ℂ ℂ (Sum.inl : ACoord μ ν lam → TF μ ν lam N)))
      (fun k => LinearMap.proj (Sum.inr k))))

/-- **The map `(a, s, t) ↦ (a, t)`**, a left inverse of `xi`. -/
def xi' (μ ν lam : YoungDiagram) (N : ℕ) : (TA μ ν lam N → ℂ) →ₗ[ℂ] (TF μ ν lam N → ℂ) :=
  LinearMap.pi (Sum.elim (fun a => LinearMap.proj (Sum.inl a))
    (fun k => LinearMap.proj (Sum.inr (Sum.inr k))))

/-- The composite `gam0 ∘ xi`: `(a, t) ↦ (-Σ_i betaL(a)_i b_i + Σ_k t_k b_{N,k}, a)`. -/
def gamF : (TF μ ν lam N → ℂ) →ₗ[ℂ] (AVar μ ν lam → ℂ) := gam0 D ∘ₗ xi μ ν lam N

/-! ## Evaluations -/

theorem gam0_inl (t : TA μ ν lam N → ℂ) (c : ChartVar μ) :
    gam0 D t (Sum.inl c) = ∑ f, D.b f (Sum.inl c) * t (Sum.inr f) := by
  rw [gam0, LinearMap.pi_apply]
  simp only [Sum.elim_inl, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]

theorem gam0_inr_inl (t : TA μ ν lam N → ℂ) (q : PQVar μ lam) :
    gam0 D t (Sum.inr (Sum.inl q)) = ∑ f, D.b f (Sum.inr q) * t (Sum.inr f) := by
  rw [gam0, LinearMap.pi_apply]
  simp only [Sum.elim_inl, Sum.elim_inr, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

/-- The coordinate `a` of `gl_S² × 𝔸_ν` of `gam0 t` is the coordinate `a` of `t`. -/
theorem gam0_ac (t : TA μ ν lam N → ℂ) (a : ACoord μ ν lam) :
    gam0 D t (ac μ ν lam a) = t (Sum.inl a) := by
  rw [ac, gam0, LinearMap.pi_apply]
  simp only [Sum.elim_inr, LinearMap.proj_apply]

theorem gam0_tv (t : TA μ ν lam N → ℂ) (u : TPQVar μ lam) :
    gam0 D t (tv μ ν lam u) = ∑ f, D.b f u * t (Sum.inr f) := by
  rcases u with c | q
  · exact gam0_inl D t c
  · exact gam0_inr_inl D t q

/-- The component of `gam0 t` in `Nm ⊕ Nm_PQ` is `Σ_f t_f b_f`, the combination of the basis
vectors with the coordinates of `t` in `ℂ^r × ℂ^N`. -/
theorem tpqL_gam0 (t : TA μ ν lam N → ℂ) :
    tpqL μ ν lam (gam0 D t) = ∑ f, t (Sum.inr f) • D.b f := by
  funext u
  rw [tpqL_apply, gam0_tv, Finset.sum_apply]
  simp [mul_comm]

theorem acL_gam0 (t : TA μ ν lam N → ℂ) :
    acL μ ν lam (gam0 D t) = fun a => t (Sum.inl a) := by
  funext a
  rw [acL_apply, gam0_ac]

/-- The coordinate `a` of `gl_S² × 𝔸_ν` of `the0 z` is the coordinate `a` of `z`. -/
theorem the0_inl (z : AVar μ ν lam → ℂ) (a : ACoord μ ν lam) :
    the0 D z (Sum.inl a) = z (ac μ ν lam a) := by
  rw [the0, LinearMap.pi_apply]
  simp only [Sum.elim_inl, LinearMap.proj_apply]

theorem the0_inr (z : AVar μ ν lam → ℂ) (f : Fin (bdNum μ lam) ⊕ Fin N) :
    the0 D z (Sum.inr f) = D.θ f (tpqL μ ν lam z) := by
  rw [the0, LinearMap.pi_apply]
  simp only [Sum.elim_inr, LinearMap.comp_apply]

/-- `the0 ∘ gam0 = 1`: `the0` is a left inverse of `gam0` on `gl_S² × 𝔸_ν × ℂ^r × ℂ^N`, since the
coordinate forms `θ` are dual to the basis `b`. -/
theorem the0_gam0 (t : TA μ ν lam N → ℂ) : the0 D (gam0 D t) = t := by
  funext x
  rcases x with a | f
  · rw [the0_inl, gam0_ac]
  · rw [the0_inr, tpqL_gam0, map_sum]
    simp only [map_smul, D.dual, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]

/-- A vector of `𝔸` is determined by its components in `Nm ⊕ Nm_PQ` and in `gl_S² × 𝔸_ν`. -/
theorem eq_of_tpqL_acL {z z' : AVar μ ν lam → ℂ} (h1 : tpqL μ ν lam z = tpqL μ ν lam z')
    (h2 : acL μ ν lam z = acL μ ν lam z') : z = z' := by
  funext v
  rcases v with c | q | a
  · exact congrFun h1 (Sum.inl c)
  · exact congrFun h1 (Sum.inr q)
  · exact congrFun h2 a

/-- `gam0 ∘ the0 = 1` on the vectors whose component in `Nm ⊕ Nm_PQ` lies in `T ⊕ Nm_PQ`. -/
theorem gam0_the0 {z : AVar μ ν lam → ℂ} (hz : tpqL μ ν lam z ∈ tanPQ μ lam) :
    gam0 D (the0 D z) = z := by
  apply eq_of_tpqL_acL
  · rw [tpqL_gam0]
    simp only [the0_inr]
    exact (D.repr _ hz).symm
  · rw [acL_gam0]
    funext a
    rw [the0_inl, acL_apply]

theorem lam_gam0 (t : TA μ ν lam N → ℂ) (i : Fin (bdNum μ lam)) :
    Lam μ lam (tpqL μ ν lam (gam0 D t)) (bdEnum μ lam i).1 = t (Sum.inr (Sum.inl i)) := by
  rw [tpqL_gam0, map_sum, Finset.sum_apply, Fintype.sum_sum_type]
  simp only [map_smul, D.lamL, D.lamR, Pi.smul_apply, unitE_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true,
    smul_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero]

/-- The derivative of `ℰ` at `p` in the direction `gam0 t`, at the `i`-th pair `(k, c)`,
`c ∈ B^∂`: `t(s_i) + betaL(a)_i`. -/
theorem linE_gam0 (t : TA μ ν lam N → ℂ) (i : Fin (bdNum μ lam)) :
    linE μ ν lam (gam0 D t) (bdEnum μ lam i).1 =
      t (Sum.inr (Sum.inl i)) + betaL μ ν lam (fun a => t (Sum.inl a)) (bdEnum μ lam i).1 := by
  simp only [linE, LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, lam_gam0,
    acL_gam0]

/-- The coordinate `a` of `gl_S² × 𝔸_ν` of `xi s` is the coordinate `a` of `s`. -/
theorem xi_inl (s : TF μ ν lam N → ℂ) (a : ACoord μ ν lam) :
    xi μ ν lam N s (Sum.inl a) = s (Sum.inl a) := by
  rw [xi, LinearMap.pi_apply]
  simp only [Sum.elim_inl, LinearMap.proj_apply]

/-- The coordinate `s_i` of `xi s` is `-betaL(a)` at the `i`-th pair `(k, c)`, where `a` is the
component of `s` in `gl_S² × 𝔸_ν`. -/
theorem xi_inr_inl (s : TF μ ν lam N → ℂ) (i : Fin (bdNum μ lam)) :
    xi μ ν lam N s (Sum.inr (Sum.inl i)) =
      -betaL μ ν lam (fun a => s (Sum.inl a)) (bdEnum μ lam i).1 := by
  rw [xi, LinearMap.pi_apply]
  simp only [Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rfl

/-- The coordinate `t_k` of `xi s` is the coordinate `t_k` of `s`. -/
theorem xi_inr_inr (s : TF μ ν lam N → ℂ) (k : Fin N) :
    xi μ ν lam N s (Sum.inr (Sum.inr k)) = s (Sum.inr k) := by
  rw [xi, LinearMap.pi_apply]
  simp only [Sum.elim_inr, LinearMap.proj_apply]

/-- The coordinate `a` of `gl_S² × 𝔸_ν` of `xi' s` is the coordinate `a` of `s`. -/
theorem xi'_inl (s : TA μ ν lam N → ℂ) (a : ACoord μ ν lam) :
    xi' μ ν lam N s (Sum.inl a) = s (Sum.inl a) := by
  rw [xi', LinearMap.pi_apply]
  simp only [Sum.elim_inl, LinearMap.proj_apply]

/-- The coordinate `t_k` of `xi' s` is the coordinate `t_k` of `s`. -/
theorem xi'_inr (s : TA μ ν lam N → ℂ) (k : Fin N) :
    xi' μ ν lam N s (Sum.inr k) = s (Sum.inr (Sum.inr k)) := by
  rw [xi', LinearMap.pi_apply]
  simp only [Sum.elim_inr, LinearMap.proj_apply]

/-- `xi' ∘ xi = 1`: `xi'` is a left inverse of `xi` on `gl_S² × 𝔸_ν × ℂ^N`. -/
theorem xi'_xi (s : TF μ ν lam N → ℂ) : xi' μ ν lam N (xi μ ν lam N s) = s := by
  funext x
  rcases x with a | k
  · rw [xi'_inl, xi_inl]
  · rw [xi'_inr, xi_inr_inr]

/-- The coordinate `a` of `gl_S² × 𝔸_ν` of `gamF s` is the coordinate `a` of `s`. -/
theorem gamF_ac (s : TF μ ν lam N → ℂ) (a : ACoord μ ν lam) :
    gamF D s (ac μ ν lam a) = s (Sum.inl a) := by
  rw [gamF, LinearMap.comp_apply, gam0_ac, xi_inl]

/-- The coordinate `u` of `Nm ⊕ Nm_PQ` of `gamF s` is
`Σ_i (b_i)_u · (-betaL(a)_i) + Σ_k (b_{N,k})_u · t_k`, where `a` and `t` are the components of
`s`. -/
theorem gamF_tv (s : TF μ ν lam N → ℂ) (u : TPQVar μ lam) :
    gamF D s (tv μ ν lam u) =
      ∑ i, D.b (Sum.inl i) u * -betaL μ ν lam (fun a => s (Sum.inl a)) (bdEnum μ lam i).1 +
        ∑ k, D.b (Sum.inr k) u * s (Sum.inr k) := by
  rw [gamF, LinearMap.comp_apply, gam0_tv, Fintype.sum_sum_type]
  simp only [xi_inr_inl, xi_inr_inr]

/-! ## The polynomials -/

/-- The linear form `(x Q̃_T - y P̃_T)_i` on `gl_S² × 𝔸_ν`, at the `i`-th pair `(k, c)`,
`c ∈ B^∂`. -/
def betaP (μ ν lam : YoungDiagram) (i : Fin (bdNum μ lam)) : MvPolynomial (ACoord μ ν lam) ℂ :=
  lp (LinearMap.proj (bdEnum μ lam i).1 ∘ₗ betaL μ ν lam)

/-- **The linear part of `ℰ_i` at `p`**: the linear form `linE(·)_i` on `𝔸`. -/
def ellP (μ ν lam : YoungDiagram) (i : Fin (bdNum μ lam)) : MvPolynomial (AVar μ ν lam) ℂ :=
  lp (LinearMap.proj (bdEnum μ lam i).1 ∘ₗ linE μ ν lam)

/-- **The entry `ℰ_i` in the coordinates centred at `p`**, at the `i`-th pair `(k, c)`,
`c ∈ B^∂`. -/
def fP (μ ν lam : YoungDiagram) (i : Fin (bdNum μ lam)) : MvPolynomial (AVar μ ν lam) ℂ :=
  transl (aPt μ ν lam) (calE μ ν lam (XA μ ν lam) (bdEnum μ lam i).1.1 (bdEnum μ lam i).1.2)

/-- The value at `z` of the linear form `betaP i` is `betaL(z)` at the `i`-th pair `(k, c)`. -/
theorem eval_betaP (z : ACoord μ ν lam → ℂ) (i : Fin (bdNum μ lam)) :
    eval z (betaP μ ν lam i) = betaL μ ν lam z (bdEnum μ lam i).1 := by
  rw [betaP, eval_lp]
  rfl

/-- The value at `z` of the linear part `ellP i` of `ℰ_i` at `p` is `linE(z)` at the `i`-th pair
`(k, c)`. -/
theorem eval_ellP (z : AVar μ ν lam → ℂ) (i : Fin (bdNum μ lam)) :
    eval z (ellP μ ν lam i) = linE μ ν lam z (bdEnum μ lam i).1 := by
  rw [ellP, eval_lp]
  rfl

end

end Cor44

end WGA

end UnionCorr
