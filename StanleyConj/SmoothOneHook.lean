import StanleyConj.SmoothLagrangian
import StanleyConj.SmoothIsotropic
import StanleyConj.SmoothLagLocal
import StanleyConj.SmoothLagUnion
import StanleyConj.SmoothUnionDimLowerBound

/-!
# At a smooth point the tangent cone has one normal weight for each box

This file is a step of the proof that statement (S) (`StatementS`: the union correspondence `𝔏`
is smooth at `I_T` whenever `c^λ_{μν} = 1`) implies Stanley's Conjecture 8.5. It proves
`KTCLinear` at a smooth point from the Lagrangian statement `tangentCone_lagrangian` (section
`Lagrangian`), in place of `StanleyDegeneration`. It is general: it holds for every triple
`T = (μ, ν; λ)` and imports no file for `ν = (2, 1^k)`. It reaches no `sorry` (`#sorry_deps`,
9 December 2026): the bound `unionDimLowerBound` behind `tangentCone_lagrangian` is proved in
`UnionDimLowerBound.lean`.

**The Lagrangian statement.** `tangentCone_lagrangian`: at a smooth point of dimension `d`,
`d = 2|λ|` and `sympT` vanishes on `tcZero`. The isotropy (`sympT_tcZero`) comes from the
isotropy of the tangent spaces at the points of `unionSet`
(`SmoothLag.sympT_eq_zero_of_mem_unionSet`, `SmoothLagUnion.lean`) and local generators of
`unionIdeal` at `0` (`SmoothLagLocal.lean`). Then `d ≤ 2|λ|` because `sympT` is nondegenerate on
`V_T` of dimension `4|λ|`, and `2|λ| ≤ d` from `unionDimLowerBound` and
`SmoothLag.ringKrullDim_locQuot_le`.

**Statement.** `ktcLinear_of_lagrangian`: if `|λ| = |μ| + |ν|` and `𝔏` is smooth at `I_T` of
dimension `d` (`KTT.SmoothAtDim`), there is a set `A` of boxes with
`𝒦(TC_T) = 𝒦(V_T) ∏_{b∈A} (1 - e^{U_b + σ}) ∏_{b∉A} (1 - e^{-L_b + σ})` (`KTCLinear`), with
`σ` the weight of the total degree.

**Proof.**
1. `SmoothAtDim` gives an injective linear map `ι : ℂ^d → ℂ^{TVar}` whose image `W` has the
   tangent cone ideal as its vanishing ideal (`exists_linMap_inj_of_linearIso`). So `W = tcZero`
   (`zeroSet_eq_of_vanishing`), `dim W = d`, and `W` is homogeneous for the chart weights `wT`
   (`LinCone.isWtHom_of_vanishing`, with `LinCone.tc_homogeneous`).
2. `W` lies in `V_T = tanSpace μ × tanSpace ν × tanSpace λ` (`tcZero_le_vT`): the chart
   equations vanish on `unionSet` (`chartIdealT_le_unionIdeal`), so the linear forms that vanish on
   `tanSpace ρ`, which generate the tangent cone ideal of the chart (`WGA.initialChart`), lie in
   the tangent cone ideal of `𝔏`.
3. `sympT z z' = 0` for `z` of weight `γ` and `z'` of weight `γ'` unless `γ + γ' = β`,
   `β = ε₁ + ε₂` (`sympT_eq_zero_of_wt`), and no nonzero vector of `V_T` is orthogonal to `V_T`
   (`sympT_nondeg`, from `WGA.tangentChart`). By `tangentCone_lagrangian`, `d = 2|λ|` and `sympT`
   vanishes on `W`, while `dim V_T = 4|λ|`. So `dim W_γ + dim W_{β-γ} = dim (V_T)_γ` for every
   weight `γ` (`Isotropic.finrank_piece_add_finrank_piece`).
4. `dim (V_T)_γ` is the multiplicity of `γ` in `vtWts`, the multiset of the weights `U_b` and
   `-L_b = β - U_b` of the boxes (`WGA.coordChar_tanSpace`), and `dim W_γ` is the multiplicity of
   `γ` in the weights of a homogeneous basis of `W`. `Isotropic.exists_choice_add` gives the set
   `A` of boxes: the weights of `W` and the weights in `normalWts A` together are the weights of
   `V_T`.
5. The presentation of `ℂ[V]/in(𝔏)` by a homogeneous basis of `W` gives
   `∏_{W} (1 - e^v) 𝒦(TC_T) = ∏_{coordinates} (1 - e^v)`, and `tangentSpaceKPoly` gives
   `∏_{V_T} (1 - e^v) 𝒦(V_T) = ∏_{coordinates} (1 - e^v)`. With step 4, `∏_W (1 - e^v)` cancels
   (`Isotropic.altSumM_injective`).

**Sources.**
* `stanley85_from_smoothness_note.tex` (`stanley/hidden_structure_2/`, version of 9 December 2026),
  ours and unpublished, Section 2 and Theorem 1.1 (i).
* I. Grojnowski, *Instantons and affine algebras I: the Hilbert scheme and vertex operators*,
  Math. Res. Lett. 3 (1996), 275–291, p. 282, Lemma 1, for `tangentCone_lagrangian`.
* C. Stroppel, T. Wehrhan, *Existence and orthogonality of stable envelopes for bow varieties*,
  arXiv:2312.03144v1, §7.4, Proposition 7.4, for `tangentCone_lagrangian`.

**Conventions.** All weights are weights of coordinates: a vector supported on the coordinates of
weight `γ` has weight `γ`, as in `coordChar` and `tangentWts`. The weights `boxU b = U_b` and
`-boxL b = -L_b` (`StanleySumDefs.lean`) are `uW` and `lW` (`GenCharacters.lean`) of the box, the
two weights of `tangentWts` for that box, and `boxU b - boxL b = ε₁ + ε₂`.
-/

open MvPolynomial Module

namespace UnionCorr

namespace StanleySmooth

open WGA KTT StanleySum

noncomputable section

/-! ## The tangent cone at a smooth point is a linear subspace -/

section Linear

/-- **A linear isomorphism onto a polynomial ring, with an injective map.** If
`ℂ[σ]/I ≅ ℂ[τ]` by an isomorphism sending each coordinate to the class of a linear form, then `I`
is the ideal of the polynomials vanishing on the image of an injective linear map `ℂ^τ → ℂ^σ`.
This is `LinCone.exists_linMap_of_linearIso` with the injectivity added: each `X_k` of `ℂ[τ]` is
the pull-back of a polynomial `f_k`, so `t_k = f_k(A t) = f_k(0) = 0` when `A t = 0`. -/
theorem exists_linMap_inj_of_linearIso {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] {I : Ideal (MvPolynomial σ ℂ)}
    (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ (⊥ : Ideal (MvPolynomial τ ℂ))))
    (he : IsLinearIso e) :
    ∃ A : (τ → ℂ) →ₗ[ℂ] (σ → ℂ), Function.Injective A ∧
      ∀ f, f ∈ I ↔ ∀ z ∈ LinearMap.range A, eval z f = 0 := by
  choose g hg1 hg2 using he
  set A := LinCone.linMapOf g with hAdef
  have hpull : ∀ v, Window.pullLin A (X v) = g v := by
    intro v
    rw [Window.pullLin, aeval_X]
    simp only [hAdef, LinCone.linMapOf_single]
    exact (LinCone.eq_sum_of_isHomogeneous_one (hg1 v)).symm
  have key : ∀ f, e (Ideal.Quotient.mk I f) =
      Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial τ ℂ)) (Window.pullLin A f) := by
    have h : (e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ I)) =
        (Ideal.Quotient.mkₐ ℂ (⊥ : Ideal (MvPolynomial τ ℂ))).comp (Window.pullLin A) := by
      apply MvPolynomial.algHom_ext
      intro v
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      exact (hg2 v).trans (by rw [hpull])
    intro f
    exact AlgHom.congr_fun h f
  refine ⟨A, ?_, fun f => ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    funext k
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective
      (e.symm (Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial τ ℂ)) (X k)))
    have h1 : Window.pullLin A f = X k := by
      have h := key f
      rw [hf, AlgEquiv.apply_symm_apply] at h
      have h' := Ideal.Quotient.eq.1 h
      rw [Ideal.mem_bot, sub_eq_zero] at h'
      exact h'.symm
    have h2 := congrArg (eval t) h1
    have h3 := congrArg (eval (0 : τ → ℂ)) h1
    rw [WGA.Cor44.eval_pullLin, ht, eval_X] at h2
    rw [WGA.Cor44.eval_pullLin, map_zero, eval_X] at h3
    rw [← h2, h3]
  · have h1 : f ∈ I ↔ Window.pullLin A f = 0 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← map_eq_zero_iff e e.injective, key,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]
    rw [h1]
    constructor
    · rintro h0 _ ⟨t, rfl⟩
      rw [← WGA.Cor44.eval_pullLin, h0, map_zero]
    · intro h0
      apply MvPolynomial.funext
      intro t
      rw [WGA.Cor44.eval_pullLin, map_zero]
      exact h0 _ ⟨t, rfl⟩

/-- The zero set of the ideal of the polynomials vanishing on a subspace `V` is `V`. -/
theorem zeroSet_eq_of_vanishing {σ : Type*} [Fintype σ] [DecidableEq σ]
    (V : Submodule ℂ (σ → ℂ)) (I : Ideal (MvPolynomial σ ℂ))
    (hI : ∀ f, f ∈ I ↔ ∀ z ∈ V, eval z f = 0) (z : σ → ℂ) :
    (∀ f ∈ I, eval z f = 0) ↔ z ∈ V := by
  constructor
  · intro h
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := V), Submodule.mem_dualCoannihilator]
    intro φ hφ
    rw [Submodule.mem_dualAnnihilator] at hφ
    have h1 := h (WGA.Cor44.lp φ) ((hI _).2 fun y hy => by
      rw [WGA.Cor44.eval_lp]
      exact hφ y hy)
    rwa [WGA.Cor44.eval_lp] at h1
  · intro hz f hf
    exact (hI f).1 hf z hz

/-- **The tangent cone at a smooth point is a homogeneous subspace of dimension `d`.** If
`SmoothAtDim (μ, ν, λ) d`, there is a subspace `W` of the chart space, of dimension `d` and
homogeneous for the weights `wT`, such that `tcZero` is `W` and the tangent cone ideal is the ideal
of the polynomials vanishing on `W`. -/
theorem exists_subspace_of_smoothAtDim {μ ν lam : YoungDiagram} {d : ℕ}
    (h : SmoothAtDim (μ, ν, lam) d) :
    ∃ W : Submodule ℂ (TVar μ ν lam → ℂ), finrank ℂ W = d ∧ IsWtHom (wT μ ν lam) W ∧
      (∀ f, f ∈ tangentConeIdeal (unionIdeal μ ν lam) ↔ ∀ z ∈ W, eval z f = 0) ∧
      ∀ z, z ∈ tcZero μ ν lam ↔ z ∈ W := by
  obtain ⟨e, he⟩ := h
  obtain ⟨A, hAinj, hA⟩ := exists_linMap_inj_of_linearIso e he
  refine ⟨LinearMap.range A, ?_, ?_, hA, fun z => zeroSet_eq_of_vanishing _ _ hA z⟩
  · rw [LinearMap.finrank_range_of_inj hAinj, Module.finrank_fin_fun]
  · exact LinCone.isWtHom_of_vanishing (wT μ ν lam) _ _ (LinCone.tc_homogeneous μ ν lam) hA

end Linear

/-! ## The tangent space `V_T` of the chart -/

section VT

variable {ι κ : Type*}

/-- The vectors of `ι ⊕ κ → ℂ` whose two components lie in `X` and in `Y`. -/
def prodSub (X : Submodule ℂ (ι → ℂ)) (Y : Submodule ℂ (κ → ℂ)) : Submodule ℂ (ι ⊕ κ → ℂ) :=
  X.comap (LinearMap.funLeft ℂ ℂ Sum.inl) ⊓ Y.comap (LinearMap.funLeft ℂ ℂ Sum.inr)

theorem mem_prodSub {X : Submodule ℂ (ι → ℂ)} {Y : Submodule ℂ (κ → ℂ)} {z : ι ⊕ κ → ℂ} :
    z ∈ prodSub X Y ↔ z ∘ Sum.inl ∈ X ∧ z ∘ Sum.inr ∈ Y := Iff.rfl

/-- `prodSub X Y ≅ X × Y`. -/
def prodSubEquiv (X : Submodule ℂ (ι → ℂ)) (Y : Submodule ℂ (κ → ℂ)) :
    prodSub X Y ≃ₗ[ℂ] X × Y where
  toFun z := (⟨(z : ι ⊕ κ → ℂ) ∘ Sum.inl, z.2.1⟩, ⟨(z : ι ⊕ κ → ℂ) ∘ Sum.inr, z.2.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨Sum.elim (x.1 : ι → ℂ) (x.2 : κ → ℂ), x.1.2, x.2.2⟩
  left_inv z := by
    apply Subtype.ext
    funext v
    rcases v with v | v <;> rfl
  right_inv x := rfl

theorem finrank_prodSub [Fintype ι] [Fintype κ] (X : Submodule ℂ (ι → ℂ))
    (Y : Submodule ℂ (κ → ℂ)) : finrank ℂ (prodSub X Y) = finrank ℂ X + finrank ℂ Y := by
  rw [(prodSubEquiv X Y).finrank_eq, Module.finrank_prod]

theorem prodSub_inf_wtPiece (X : Submodule ℂ (ι → ℂ)) (Y : Submodule ℂ (κ → ℂ))
    (w : ι → TBasis →₀ ℤ) (w' : κ → TBasis →₀ ℤ) (γ : TBasis →₀ ℤ) :
    prodSub X Y ⊓ wtPiece (Sum.elim w w') γ =
      prodSub (X ⊓ wtPiece w γ) (Y ⊓ wtPiece w' γ) := by
  ext z
  simp only [Submodule.mem_inf, mem_prodSub]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, fun i hi => h3 (Sum.inl i) hi⟩, ⟨h2, fun i hi => h3 (Sum.inr i) hi⟩⟩
  · rintro ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩
    refine ⟨⟨h1, h2⟩, fun i hi => ?_⟩
    rcases i with i | i
    · exact h1' i hi
    · exact h2' i hi

theorem isWtHom_prodSub {X : Submodule ℂ (ι → ℂ)} {Y : Submodule ℂ (κ → ℂ)}
    {w : ι → TBasis →₀ ℤ} {w' : κ → TBasis →₀ ℤ} (hX : IsWtHom w X) (hY : IsWtHom w' Y) :
    IsWtHom (Sum.elim w w') (prodSub X Y) := by
  rintro γ z ⟨h1, h2⟩
  exact ⟨hX γ _ h1, hY γ _ h2⟩

/-- **`V_T`**: the tangent space of the chart of `H_{|μ|} × H_{|ν|} × H_{|λ|}` at `I_T`, the vectors
whose components lie in `tanSpace μ`, `tanSpace ν`, `tanSpace λ`. -/
def vT (μ ν lam : YoungDiagram) : Submodule ℂ (TVar μ ν lam → ℂ) :=
  prodSub (tanSpace μ) (prodSub (tanSpace ν) (tanSpace lam))

theorem mem_vT {μ ν lam : YoungDiagram} {z : TVar μ ν lam → ℂ} :
    z ∈ vT μ ν lam ↔ comp1 z ∈ tanSpace μ ∧ comp2 z ∈ tanSpace ν ∧ comp3 z ∈ tanSpace lam :=
  Iff.rfl

theorem isWtHom_vT (μ ν lam : YoungDiagram) : IsWtHom (wT μ ν lam) (vT μ ν lam) :=
  isWtHom_prodSub (tangentChart μ).2.2.1
    (isWtHom_prodSub (tangentChart ν).2.2.1 (tangentChart lam).2.2.1)

/-- `dim V_T = 2|μ| + 2|ν| + 2|λ|`. -/
theorem finrank_vT (μ ν lam : YoungDiagram) :
    finrank ℂ (vT μ ν lam) = 2 * μ.size + 2 * ν.size + 2 * lam.size := by
  rw [vT, finrank_prodSub, finrank_prodSub, (tangentChart μ).1, (tangentChart ν).1,
    (tangentChart lam).1, add_assoc]

/-- `dim (V_T)_γ` is the sum of the dimensions of the pieces of degree `γ` of the three tangent
spaces. -/
theorem finrank_vT_piece (μ ν lam : YoungDiagram) (γ : TBasis →₀ ℤ) :
    finrank ℂ ↥(vT μ ν lam ⊓ wtPiece (wT μ ν lam) γ) =
      finrank ℂ ↥(tanSpace μ ⊓ wtPiece (chartWt μ) γ) +
        finrank ℂ ↥(tanSpace ν ⊓ wtPiece (chartWt ν) γ) +
          finrank ℂ ↥(tanSpace lam ⊓ wtPiece (chartWt lam) γ) := by
  rw [vT, wT, prodSub_inf_wtPiece, prodSub_inf_wtPiece, finrank_prodSub, finrank_prodSub,
    add_assoc]

end VT

/-! ## The tangent cone lies in `V_T` -/

section Inclusion

/-- The chart equations vanish at the points of `U_μ`. The same statement is
`WGA.eval_chartIdeal` (`WGAIdeal.lean`). -/
theorem eval_chartIdeal_of_isChartPoint {ρ : YoungDiagram} {z : ChartVar ρ → ℂ}
    (hz : IsChartPoint ρ z) : ∀ g ∈ chartIdeal ρ, eval z g = 0 := by
  have hle : chartIdeal ρ ≤ RingHom.ker (eval z) := by
    rw [chartIdeal, Ideal.span_le]
    rintro _ ⟨⟨b, c⟩, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have h : (genMat ρ .x * genMat ρ .y - genMat ρ .y * genMat ρ .x).map (eval z) =
        mulMat ρ z .x * mulMat ρ z .y - mulMat ρ z .y * mulMat ρ z .x := by
      have hm : ∀ d, (genMat ρ d).map (eval z) = mulMat ρ z d := by
        intro d
        have h1 : (genMat ρ d).map (eval z) =
            mulMat ρ ((eval z : MvPolynomial (ChartVar ρ) ℂ →+* ℂ) ∘ X) d := by
          ext b' c'
          simp only [genMat, Matrix.map_apply, mulMat]
          split_ifs <;> first | rfl | simp
        have h2 : ((eval z : MvPolynomial (ChartVar ρ) ℂ →+* ℂ) ∘ X) = z :=
          funext fun v => by simp
        rw [h1, h2]
      rw [Matrix.map_sub _ (map_sub (eval z)), Matrix.map_mul, Matrix.map_mul, hm, hm]
    have h' := congrFun (congrFun h b) c
    rw [Matrix.map_apply] at h'
    rw [h', hz, sub_self]
    rfl
  exact fun g hg => RingHom.mem_ker.mp (hle hg)

/-- **The chart equations lie in the ideal of `𝔏`**: they vanish on `unionSet`. -/
theorem chartIdealT_le_unionIdeal (μ ν lam : YoungDiagram) :
    chartIdealT μ ν lam ≤ unionIdeal μ ν lam := by
  have key : ∀ {ρ : YoungDiagram} (ι : ChartVar ρ → TVar μ ν lam)
      (hι : ∀ z ∈ unionSet μ ν lam, IsChartPoint ρ (z ∘ ι)),
      Ideal.map (rename ι) (chartIdeal ρ) ≤ unionIdeal μ ν lam := by
    intro ρ ι hι
    rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, unionIdeal, mem_vanishingIdeal_iff]
    intro z hz
    rw [aeval_eq_eval, eval_rename]
    exact eval_chartIdeal_of_isChartPoint (hι z hz) g hg
  exact sup_le (sup_le (key _ fun z hz => hz.1) (key _ fun z hz => hz.2.1))
    (key _ fun z hz => hz.2.2.1)

/-- The tangent cone ideal is monotone in the ideal. -/
theorem tangentConeIdeal_mono {σ : Type*} {J J' : Ideal (MvPolynomial σ ℂ)} (h : J ≤ J') :
    tangentConeIdeal J ≤ tangentConeIdeal J' :=
  Ideal.span_mono (Set.image_mono h)

/-- A vector annihilated by the linear forms in the tangent cone ideal of the chart of `ρ` lies in
`tanSpace ρ`. -/
theorem mem_tanSpace_of_forall {ρ : YoungDiagram} {x : ChartVar ρ → ℂ}
    (h : ∀ g ∈ tangentConeIdeal (chartIdeal ρ), eval x g = 0) : x ∈ tanSpace ρ := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := tanSpace ρ),
    Submodule.mem_dualCoannihilator]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  have hmem : WGA.Cor44.lp φ ∈ tangentConeIdeal (chartIdeal ρ) := by
    rw [initialChart ρ]
    refine Ideal.subset_span ⟨WGA.Cor44.lp_isHomogeneous φ, fun y hy => ?_⟩
    rw [WGA.Cor44.eval_lp]
    exact hφ y hy
  have h1 := h _ hmem
  rwa [WGA.Cor44.eval_lp] at h1

/-- **The tangent cone of `𝔏` lies in `V_T`.** -/
theorem tcZero_le_vT {μ ν lam : YoungDiagram} {z : TVar μ ν lam → ℂ} (hz : z ∈ tcZero μ ν lam) :
    z ∈ vT μ ν lam := by
  have hle : tangentConeIdeal (chartIdealT μ ν lam) ≤ tangentConeIdeal (unionIdeal μ ν lam) :=
    tangentConeIdeal_mono (chartIdealT_le_unionIdeal μ ν lam)
  have hT := TSProof.tangentConeIdeal_chartIdealT μ ν lam
  refine ⟨mem_tanSpace_of_forall fun g hg => ?_, mem_tanSpace_of_forall fun g hg => ?_,
    mem_tanSpace_of_forall fun g hg => ?_⟩
  · have hm : rename Sum.inl g ∈ tangentConeIdeal (unionIdeal μ ν lam) := by
      apply hle
      rw [hT]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hg)
    have h1 := hz _ hm
    rwa [eval_rename] at h1
  · have hm : rename Sum.inr (rename Sum.inl g) ∈ tangentConeIdeal (unionIdeal μ ν lam) := by
      apply hle
      rw [hT]
      exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _
        (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hg)))
    have h1 := hz _ hm
    rwa [eval_rename, eval_rename] at h1
  · have hm : rename Sum.inr (rename Sum.inr g) ∈ tangentConeIdeal (unionIdeal μ ν lam) := by
      apply hle
      rw [hT]
      exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _
        (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hg)))
    have h1 := hz _ hm
    rwa [eval_rename, eval_rename] at h1

end Inclusion

/-! ## The form `sympT` -/

section Form

theorem symp_add_left (ρ : YoungDiagram) (x y z : ChartVar ρ → ℂ) :
    WGA.symp ρ (x + y) z = WGA.symp ρ x z + WGA.symp ρ y z := by
  simp only [WGA.symp, map_add, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add]
  ring

theorem symp_smul_left (ρ : YoungDiagram) (a : ℂ) (x z : ChartVar ρ → ℂ) :
    WGA.symp ρ (a • x) z = a * WGA.symp ρ x z := by
  simp only [WGA.symp, map_smul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  ring

theorem symp_add_right (ρ : YoungDiagram) (x y z : ChartVar ρ → ℂ) :
    WGA.symp ρ x (y + z) = WGA.symp ρ x y + WGA.symp ρ x z := by
  simp only [WGA.symp, map_add, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add]
  ring

theorem symp_smul_right (ρ : YoungDiagram) (a : ℂ) (x z : ChartVar ρ → ℂ) :
    WGA.symp ρ x (a • z) = a * WGA.symp ρ x z := by
  simp only [WGA.symp, map_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  ring

/-- The form `ω((a, b), (a', b')) = tr(a b' - b a')` on the chart space of `ρ` (`WGA.symp`) is
antisymmetric: `ω(x, y) = -ω(y, x)`. -/
theorem symp_antisymm (ρ : YoungDiagram) (x y : ChartVar ρ → ℂ) :
    WGA.symp ρ x y = -WGA.symp ρ y x := by
  simp only [WGA.symp, Matrix.trace_sub]
  rw [Matrix.trace_mul_comm (tanMat ρ .x x), Matrix.trace_mul_comm (tanMat ρ .y x)]
  ring

theorem symp_zero_right (ρ : YoungDiagram) (x : ChartVar ρ → ℂ) : WGA.symp ρ x 0 = 0 := by
  simp [WGA.symp]

variable {μ ν lam : YoungDiagram}

theorem sympT_add_left (z₁ z₂ z' : TVar μ ν lam → ℂ) :
    sympT μ ν lam (z₁ + z₂) z' = sympT μ ν lam z₁ z' + sympT μ ν lam z₂ z' := by
  simp only [sympT]
  rw [show comp1 (z₁ + z₂) = comp1 z₁ + comp1 z₂ from rfl,
    show comp2 (z₁ + z₂) = comp2 z₁ + comp2 z₂ from rfl,
    show comp3 (z₁ + z₂) = comp3 z₁ + comp3 z₂ from rfl, symp_add_left, symp_add_left,
    symp_add_left]
  ring

theorem sympT_smul_left (a : ℂ) (z z' : TVar μ ν lam → ℂ) :
    sympT μ ν lam (a • z) z' = a • sympT μ ν lam z z' := by
  simp only [sympT, smul_eq_mul]
  rw [show comp1 (a • z) = a • comp1 z from rfl, show comp2 (a • z) = a • comp2 z from rfl,
    show comp3 (a • z) = a • comp3 z from rfl, symp_smul_left, symp_smul_left, symp_smul_left]
  ring

theorem sympT_add_right (z z₁ z₂ : TVar μ ν lam → ℂ) :
    sympT μ ν lam z (z₁ + z₂) = sympT μ ν lam z z₁ + sympT μ ν lam z z₂ := by
  simp only [sympT]
  rw [show comp1 (z₁ + z₂) = comp1 z₁ + comp1 z₂ from rfl,
    show comp2 (z₁ + z₂) = comp2 z₁ + comp2 z₂ from rfl,
    show comp3 (z₁ + z₂) = comp3 z₁ + comp3 z₂ from rfl, symp_add_right, symp_add_right,
    symp_add_right]
  ring

theorem sympT_smul_right (a : ℂ) (z z' : TVar μ ν lam → ℂ) :
    sympT μ ν lam z (a • z') = a • sympT μ ν lam z z' := by
  simp only [sympT, smul_eq_mul]
  rw [show comp1 (a • z') = a • comp1 z' from rfl, show comp2 (a • z') = a • comp2 z' from rfl,
    show comp3 (a • z') = a • comp3 z' from rfl, symp_smul_right, symp_smul_right,
    symp_smul_right]
  ring

theorem sympT_antisymm (z z' : TVar μ ν lam → ℂ) : sympT μ ν lam z z' = -sympT μ ν lam z' z := by
  simp only [sympT]
  rw [symp_antisymm μ (comp1 z), symp_antisymm ν (comp2 z), symp_antisymm lam (comp3 z)]
  ring

variable (μ ν lam) in
/-- `sympT` as a bilinear map. -/
def sympL : (TVar μ ν lam → ℂ) →ₗ[ℂ] (TVar μ ν lam → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (sympT μ ν lam) sympT_add_left sympT_smul_left sympT_add_right sympT_smul_right

theorem sympL_apply (z z' : TVar μ ν lam → ℂ) : sympL μ ν lam z z' = sympT μ ν lam z z' := rfl

/-- The entry `(i, j)` of the matrix of `d` of `x` times the entry `(j, i)` of the matrix of `d'`
of `y` is `0` unless `γ + γ' = dirWt d + dirWt d'`, for `x` of weight `γ` and `y` of weight
`γ'`. -/
theorem tanMat_mul_eq_zero {ρ : YoungDiagram} {x y : ChartVar ρ → ℂ} {γ γ' : TBasis →₀ ℤ}
    (hx : x ∈ wtPiece (chartWt ρ) γ) (hy : y ∈ wtPiece (chartWt ρ) γ') (d d' : Dir)
    (h : γ + γ' ≠ dirWt d + dirWt d') (i j : Cell ρ) :
    tanMat ρ d x i j * tanMat ρ d' y j i = 0 := by
  show (if h1 : step d j.1 ∉ ρ.cells then x ⟨(d, i, j), h1⟩ else 0) *
      (if h2 : step d' i.1 ∉ ρ.cells then y ⟨(d', j, i), h2⟩ else 0) = 0
  by_cases h1 : step d j.1 ∉ ρ.cells
  · by_cases h2 : step d' i.1 ∉ ρ.cells
    · rw [dif_pos h1, dif_pos h2]
      by_cases hw : chartWt ρ ⟨(d, i, j), h1⟩ = γ
      · by_cases hw' : chartWt ρ ⟨(d', j, i), h2⟩ = γ'
        · exfalso
          apply h
          rw [← hw, ← hw']
          simp only [chartWt]
          abel
        · rw [hy _ hw', mul_zero]
      · rw [hx _ hw, zero_mul]
    · rw [dif_neg h2, mul_zero]
  · rw [dif_neg h1, zero_mul]

/-- `dirWt .x + dirWt .y = ε₁ + ε₂`: the weights of the plane coordinates `x` and `y` add up to
`ε₁ + ε₂`. -/
theorem dirWt_x_add_y : dirWt .x + dirWt .y = wt2 1 1 := rfl

/-- **The weights of `ω`**: `ω(x, y) = 0` for `x` of weight `γ` and `y` of weight `γ'` unless
`γ + γ' = ε₁ + ε₂`. The coordinates `z^x_{b,c}` and `z^y_{c,b}` have the weights
`ε₁ + d(c) - d(b)` and `ε₂ + d(b) - d(c)`. -/
theorem symp_eq_zero_of_wt {ρ : YoungDiagram} {x y : ChartVar ρ → ℂ} {γ γ' : TBasis →₀ ℤ}
    (hx : x ∈ wtPiece (chartWt ρ) γ) (hy : y ∈ wtPiece (chartWt ρ) γ') (h : γ + γ' ≠ wt2 1 1) :
    WGA.symp ρ x y = 0 := by
  have hyx : dirWt .y + dirWt .x = wt2 1 1 := by rw [add_comm]; rfl
  simp only [WGA.symp, Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_eq_zero fun j _ => tanMat_mul_eq_zero hx hy .x .y (dirWt_x_add_y ▸ h) i j,
    Finset.sum_eq_zero fun j _ => tanMat_mul_eq_zero hx hy .y .x (hyx ▸ h) i j, sub_zero]

/-- The components of a vector of weight `γ` have weight `γ`. -/
theorem comp_mem_wtPiece {z : TVar μ ν lam → ℂ} {γ : TBasis →₀ ℤ}
    (hz : z ∈ wtPiece (wT μ ν lam) γ) :
    comp1 z ∈ wtPiece (chartWt μ) γ ∧ comp2 z ∈ wtPiece (chartWt ν) γ ∧
      comp3 z ∈ wtPiece (chartWt lam) γ :=
  ⟨fun i hi => hz (Sum.inl i) hi, fun i hi => hz (Sum.inr (Sum.inl i)) hi,
    fun i hi => hz (Sum.inr (Sum.inr i)) hi⟩

/-- **The weights of `sympT`**: `sympT z z' = 0` for `z` of weight `γ` and `z'` of weight `γ'`
unless `γ + γ' = ε₁ + ε₂`. -/
theorem sympT_eq_zero_of_wt {z z' : TVar μ ν lam → ℂ} {γ γ' : TBasis →₀ ℤ}
    (hz : z ∈ wtPiece (wT μ ν lam) γ) (hz' : z' ∈ wtPiece (wT μ ν lam) γ')
    (h : γ + γ' ≠ wt2 1 1) : sympT μ ν lam z z' = 0 := by
  obtain ⟨h1, h2, h3⟩ := comp_mem_wtPiece hz
  obtain ⟨h1', h2', h3'⟩ := comp_mem_wtPiece hz'
  rw [sympT, symp_eq_zero_of_wt h1 h1' h, symp_eq_zero_of_wt h2 h2' h,
    symp_eq_zero_of_wt h3 h3' h]
  ring

/-- **`sympT` is nondegenerate on `V_T`** (from `WGA.tangentChart` on each factor). -/
theorem sympT_nondeg {y : TVar μ ν lam → ℂ} (hy : y ∈ vT μ ν lam)
    (h : ∀ x ∈ vT μ ν lam, sympT μ ν lam x y = 0) : y = 0 := by
  have h' : ∀ x ∈ vT μ ν lam, sympT μ ν lam y x = 0 := fun x hx => by
    rw [sympT_antisymm, h x hx, neg_zero]
  obtain ⟨h1, h2, h3⟩ := mem_vT.1 hy
  have e1 : comp1 y = 0 := (tangentChart μ).2.1 _ h1 fun x hx => by
    have hm : (Sum.elim x (Sum.elim 0 0) : TVar μ ν lam → ℂ) ∈ vT μ ν lam :=
      ⟨hx, (tanSpace ν).zero_mem, (tanSpace lam).zero_mem⟩
    have := h' _ hm
    change WGA.symp μ (comp1 y) x + WGA.symp ν (comp2 y) 0 - WGA.symp lam (comp3 y) 0 = 0
      at this
    rwa [symp_zero_right, symp_zero_right, add_zero, sub_zero] at this
  have e2 : comp2 y = 0 := (tangentChart ν).2.1 _ h2 fun x hx => by
    have hm : (Sum.elim 0 (Sum.elim x 0) : TVar μ ν lam → ℂ) ∈ vT μ ν lam :=
      ⟨(tanSpace μ).zero_mem, hx, (tanSpace lam).zero_mem⟩
    have := h' _ hm
    change WGA.symp μ (comp1 y) 0 + WGA.symp ν (comp2 y) x - WGA.symp lam (comp3 y) 0 = 0
      at this
    rwa [symp_zero_right, symp_zero_right, zero_add, sub_zero] at this
  have e3 : comp3 y = 0 := (tangentChart lam).2.1 _ h3 fun x hx => by
    have hm : (Sum.elim 0 (Sum.elim 0 x) : TVar μ ν lam → ℂ) ∈ vT μ ν lam :=
      ⟨(tanSpace μ).zero_mem, (tanSpace ν).zero_mem, hx⟩
    have := h' _ hm
    change WGA.symp μ (comp1 y) 0 + WGA.symp ν (comp2 y) 0 - WGA.symp lam (comp3 y) x = 0
      at this
    rwa [symp_zero_right, symp_zero_right, add_zero, zero_sub, neg_eq_zero] at this
  funext v
  rcases v with v | v | v
  · exact congrFun e1 v
  · exact congrFun e2 v
  · exact congrFun e3 v

end Form

/-! ## The tangent cone is Lagrangian -/

section Lagrangian

/-- **A bilinear form in coordinates.** For a bilinear form `B` on `σ → ℂ`,
`B z z' = Σ_k Σ_l z_k z'_l B(e_k, e_l)` with `e_k = Pi.single k 1` (`Finset.univ_sum_single`,
`map_sum`, `map_smul`). -/
theorem bilin_eq_sum {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B : (σ → ℂ) →ₗ[ℂ] (σ → ℂ) →ₗ[ℂ] ℂ) (z z' : σ → ℂ) :
    B z z' = ∑ k, ∑ l, z k * z' l * B (Pi.single k 1) (Pi.single l 1) := by
  have hs : ∀ x : σ → ℂ, x = ∑ k, x k • (Pi.single k 1 : σ → ℂ) := fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_lhs => rw [hs z, hs z']
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

variable {μ ν lam : YoungDiagram}

/-- **3a. The form `sympT` of two polynomial vector fields.** For polynomial vector fields `V`,
`V'` on the chart space of the triple, the polynomial
`Σ_k Σ_l sympT(e_k, e_l) V_k V'_l`, whose value at `p` is `sympT (V(p)) (V'(p))`
(`eval_sympPoly`). -/
def sympPoly (V V' : TVar μ ν lam → MvPolynomial (TVar μ ν lam) ℂ) :
    MvPolynomial (TVar μ ν lam) ℂ :=
  ∑ k, ∑ l, C (sympT μ ν lam (Pi.single k 1) (Pi.single l 1)) * V k * V' l

/-- The value of `sympPoly V V'` at `p` is `sympT (V(p)) (V'(p))` (`bilin_eq_sum` for `sympL`). -/
theorem eval_sympPoly (V V' : TVar μ ν lam → MvPolynomial (TVar μ ν lam) ℂ)
    (p : TVar μ ν lam → ℂ) :
    eval p (sympPoly V V') = sympT μ ν lam (fun k => eval p (V k)) (fun k => eval p (V' k)) := by
  rw [← sympL_apply, bilin_eq_sum, sympPoly, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eval_mul, eval_mul, eval_C, sympL_apply]
  ring

/-- **3b. `sympT` vanishes on the tangent cone at a smooth point.** If `|λ| = |μ| + |ν|`,
`I_T ∈ 𝔏` and `𝔏` is smooth at `I_T` of dimension `d`, then `sympT z z' = 0` for `z`, `z'` in
`tcZero`. Let `W` be the tangent cone as a subspace (`exists_subspace_of_smoothAtDim`). There are
`f_1, …, f_r` in `unionIdeal` with linearly independent differentials at `0` that cut out `W` and
whose linear parts generate the tangent cone ideal (`SmoothLag.exists_localGens`), and a
polynomial `h` with `h(0) ≠ 0` and `h g ∈ (f_1, …, f_r)` for all `g ∈ unionIdeal`
(`SmoothLag.exists_unit_mul_mem_span`). The vectors `z`, `z'` extend to polynomial vector fields
`V`, `V'` with `D_p f_i (V(p)) = 0` at every `p` (`SmoothLag.exists_vectorField`). At a point `p`
of `unionSet` with `h(p) ≠ 0`, `V(p)` and `V'(p)` lie in the tangent space of `unionIdeal` at `p`
(`SmoothLag.mem_tanAt_of_localGens`), so `sympT (V(p)) (V'(p)) = 0`
(`SmoothLag.sympT_eq_zero_of_mem_unionSet`). So `h · sympPoly V V'` vanishes on `unionSet` and
lies in `unionIdeal`. Its value at `0` is `0` (`hon`), which is `h(0) sympT z z'`
(`eval_sympPoly`). -/
theorem sympT_tcZero (hs : lam.size = μ.size + ν.size) (hon : OnUnion μ ν lam) {d : ℕ}
    (h : SmoothAtDim (μ, ν, lam) d) {z z' : TVar μ ν lam → ℂ} (hz : z ∈ tcZero μ ν lam)
    (hz' : z' ∈ tcZero μ ν lam) : sympT μ ν lam z z' = 0 := by
  classical
  obtain ⟨W, -, -, hWI, hWz⟩ := exists_subspace_of_smoothAtDim h
  obtain ⟨r, f, hfJ, hli, hWf, htc⟩ := SmoothLag.exists_localGens W hWI
  obtain ⟨g, hg0, hgJ⟩ := SmoothLag.exists_unit_mul_mem_span hon f hfJ htc
  obtain ⟨V, hV0, hV⟩ := SmoothLag.exists_vectorField f hli ((hWf z).1 ((hWz z).1 hz))
  obtain ⟨V', hV0', hV'⟩ := SmoothLag.exists_vectorField f hli ((hWf z').1 ((hWz z').1 hz'))
  have hmem : g * sympPoly V V' ∈ unionIdeal μ ν lam := by
    rw [unionIdeal, mem_vanishingIdeal_iff]
    intro p hp
    show eval p (g * sympPoly V V') = 0
    rw [eval_mul, eval_sympPoly]
    by_cases hgp : eval p g = 0
    · rw [hgp, zero_mul]
    · have hJp : unionIdeal μ ν lam ≤ WGA.ptIdeal p := fun x hx => by
        rw [unionIdeal, mem_vanishingIdeal_iff] at hx
        exact WGA.mem_ptIdeal.mpr (hx p hp)
      rw [SmoothLag.sympT_eq_zero_of_mem_unionSet hs hp
        (SmoothLag.mem_tanAt_of_localGens hfJ hgJ hJp hgp (hV p))
        (SmoothLag.mem_tanAt_of_localGens hfJ hgJ hJp hgp (hV' p)), mul_zero]
  have h0 := hon _ hmem
  rw [← MvPolynomial.eval_zero, eval_mul, eval_sympPoly, hV0, hV0'] at h0
  exact (mul_eq_zero.mp h0).resolve_left hg0

/-- **3c. `d ≤ 2|λ|`.** Under the hypotheses of `sympT_tcZero`, with `W` the tangent cone as a
subspace of dimension `d` (`exists_subspace_of_smoothAtDim`): `W ⊆ V_T` (`tcZero_le_vT`), `sympT`
is nondegenerate on `V_T` (`sympT_nondeg`) and vanishes on `W` (`sympT_tcZero`), so
`d + d ≤ dim V_T = 2|μ| + 2|ν| + 2|λ| = 4|λ|` (`Isotropic.finrank_add_le_of_pairing`,
`finrank_vT`). -/
theorem le_two_mul_size_of_smoothAtDim (hs : lam.size = μ.size + ν.size)
    (hon : OnUnion μ ν lam) {d : ℕ} (h : SmoothAtDim (μ, ν, lam) d) : d ≤ 2 * lam.size := by
  obtain ⟨W, hWd, -, -, hWz⟩ := exists_subspace_of_smoothAtDim h
  have hWv : W ≤ vT μ ν lam := fun z hz => tcZero_le_vT ((hWz z).2 hz)
  have hle := Isotropic.finrank_add_le_of_pairing (sympL μ ν lam) (P := vT μ ν lam) (L₁ := W)
    (L₂ := W) (fun w hw h0 => sympT_nondeg (hWv hw) h0) hWv
    (fun v hv w hw => sympT_tcZero hs hon h ((hWz v).2 hv) ((hWz w).2 hw))
  rw [hWd, finrank_vT, hs] at hle
  omega

/-- **3d. `2|λ| ≤ d`.** Under the hypotheses of `sympT_tcZero`, with `W` the tangent cone as a
subspace of dimension `d`: `2|λ|` is at most the Krull dimension of the local ring
`WGA.LocQuot (unionIdeal μ ν lam) 0` (`unionDimLowerBound`), which is at most the dimension
of the tangent space `WGA.tanAt (unionIdeal μ ν lam) 0` (`SmoothLag.ringKrullDim_locQuot_le`),
and that tangent space is `W` (`SmoothLag.tanAt_zero_eq`). -/
theorem two_mul_size_le_of_smoothAtDim (hs : lam.size = μ.size + ν.size)
    (hon : OnUnion μ ν lam) {d : ℕ} (h : SmoothAtDim (μ, ν, lam) d) : 2 * lam.size ≤ d := by
  obtain ⟨W, hWd, -, hWI, -⟩ := exists_subspace_of_smoothAtDim h
  have hJ0 : unionIdeal μ ν lam ≤ WGA.ptIdeal 0 := fun g hg => by
    rw [WGA.mem_ptIdeal, MvPolynomial.eval_zero]
    exact hon g hg
  have h2 := SmoothLag.ringKrullDim_locQuot_le (unionIdeal μ ν lam) 0 hJ0
  rw [SmoothLag.tanAt_zero_eq hon W hWI, hWd] at h2
  have h3 := (unionDimLowerBound μ ν lam hs hon).trans h2
  exact_mod_cast h3

/-- **The tangent cone of `𝔏` at `I_T` is Lagrangian**, in the case where it is linearly an affine
space. If `|λ| = |μ| + |ν|`, `I_T ∈ 𝔏` and `𝔏` is smooth at `I_T` of dimension `d`
(`SmoothAtDim`), then `d = 2|λ|` and the form `sympT = ω_μ + ω_ν - ω_λ` vanishes on the tangent
cone `tcZero`. The isotropy is `sympT_tcZero`, and `d = 2|λ|` is `le_two_mul_size_of_smoothAtDim`
with `two_mul_size_le_of_smoothAtDim`. No `sorry` is reached.

*Published form.* This is the case of a smooth point of Grojnowski, p. 282, Lemma 1 ("If X is
symplectic, then Λ is Lagrangian", for the closure `Λ` of the triples `(A₁, A₂, A₃)` with an exact
sequence `0 → A₁ → A₂ → A₃ → 0` and `A₂` reduced, the sign of the form on the middle factor
changed, and `dim Λ = 2(a + b)` by item (iv) there), read with Stroppel–Wehrhan, Proposition 7.4
(the reduced tangent cone of a Lagrangian subvariety at a point is Lagrangian for the constant
form). The proof here uses neither. It proves the isotropy at the points of `unionSet`
(`SmoothLag.sympT_eq_zero_of_mem_unionSet`) and deduces it on the tangent cone from local
generators of `unionIdeal` at `0`. -/
theorem tangentCone_lagrangian (μ ν lam : YoungDiagram) (hs : lam.size = μ.size + ν.size)
    (hon : OnUnion μ ν lam) (d : ℕ) (h : SmoothAtDim (μ, ν, lam) d) :
    d = 2 * lam.size ∧
      ∀ z ∈ tcZero μ ν lam, ∀ z' ∈ tcZero μ ν lam, sympT μ ν lam z z' = 0 :=
  ⟨le_antisymm (le_two_mul_size_of_smoothAtDim hs hon h) (two_mul_size_le_of_smoothAtDim hs hon h),
    fun _ hz _ hz' => sympT_tcZero hs hon h hz hz'⟩

end Lagrangian

/-! ## The weights of the tangent cone -/

section Weights

variable {μ ν lam : YoungDiagram}

/-- **The tangent cone is Lagrangian, weight by weight.** At a smooth point, with `W` the tangent
cone as a subspace (`exists_subspace_of_smoothAtDim`),
`dim W_γ + dim W_{ε₁+ε₂-γ} = dim (V_T)_γ` for every weight `γ`. From `tangentCone_lagrangian`
(`d = 2|λ|` and `sympT = 0` on `W`), `dim V_T = 4|λ|` and
`Isotropic.finrank_piece_add_finrank_piece`. -/
theorem finrank_tc_piece (hs : lam.size = μ.size + ν.size) {d : ℕ}
    (h : SmoothAtDim (μ, ν, lam) d) {W : Submodule ℂ (TVar μ ν lam → ℂ)} (hWd : finrank ℂ W = d)
    (hWh : IsWtHom (wT μ ν lam) W) (hWz : ∀ z, z ∈ tcZero μ ν lam ↔ z ∈ W)
    (γ : TBasis →₀ ℤ) :
    finrank ℂ ↥(W ⊓ wtPiece (wT μ ν lam) γ) + finrank ℂ ↥(W ⊓ wtPiece (wT μ ν lam) (wt2 1 1 - γ)) =
      finrank ℂ ↥(vT μ ν lam ⊓ wtPiece (wT μ ν lam) γ) := by
  have hon : OnUnion μ ν lam := LinCone.onUnion_of_smoothAtDim h
  obtain ⟨hd2, hiso⟩ := tangentCone_lagrangian μ ν lam hs hon d h
  refine Isotropic.finrank_piece_add_finrank_piece (wT μ ν lam) (wt2 1 1) (sympL μ ν lam)
    (isWtHom_vT μ ν lam) hWh (fun z hz => tcZero_le_vT ((hWz z).2 hz))
    (fun γ₁ γ₂ x y hx hy hne => sympT_eq_zero_of_wt hx hy hne)
    (fun y hy h0 => sympT_nondeg hy h0)
    (fun x hx y hy => hiso x ((hWz x).2 hx) y ((hWz y).2 hy)) ?_ γ
  rw [hWd, hd2, finrank_vT, hs]
  ring

/-- **The multiplicity of a weight in a multiset with the character of the coordinates on `V`** is
the dimension of the piece of `V` of that weight. -/
theorem count_eq_finrank_of_char {ι : Type*} [Fintype ι] (wt : ι → TBasis →₀ ℤ)
    (V : Submodule ℂ (ι → ℂ)) (M : Multiset (TBasis →₀ ℤ)) (h : (M.map ex).sum = coordChar wt V)
    (γ : TBasis →₀ ℤ) : M.count γ = finrank ℂ ↥(V ⊓ wtPiece wt γ) := by
  classical
  have h1 := TSProof.sum_map_ex_apply M γ
  rw [h, coordChar_eq_sum wt V (insert γ (Finset.univ.image wt)) (Finset.subset_insert _ _),
    AddMonoidAlgebra.coeff_sum, map_sum] at h1
  have hterm : ∀ w, Finsupp.applyAddHom γ (AddMonoidAlgebra.coeff
      ((finrank ℂ ↥(V ⊓ wtPiece wt w) : ℤ) • ex w)) =
        if w = γ then (finrank ℂ ↥(V ⊓ wtPiece wt w) : ℤ) else 0 := by
    intro w
    rw [Finsupp.applyAddHom_apply, AddMonoidAlgebra.coeff_smul_apply, ex,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp
  simp only [hterm] at h1
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_insert_self _ _)] at h1
  exact_mod_cast h1.symm

theorem count_tangentWts (ρ : YoungDiagram) (γ : TBasis →₀ ℤ) :
    (tangentWts ρ).count γ = finrank ℂ ↥(tanSpace ρ ⊓ wtPiece (chartWt ρ) γ) :=
  count_eq_finrank_of_char _ _ _ (by rw [TSProof.tangentWts_char, coordChar_tanSpace]) γ

/-- The multiplicity of `γ` in `vtWts` is `dim (V_T)_γ`. -/
theorem count_vtWts (μ ν lam : YoungDiagram) (γ : TBasis →₀ ℤ) :
    (vtWts μ ν lam).count γ = finrank ℂ ↥(vT μ ν lam ⊓ wtPiece (wT μ ν lam) γ) := by
  rw [vtWts, Multiset.count_add, Multiset.count_add, count_tangentWts, count_tangentWts,
    count_tangentWts, finrank_vT_piece]

/-- `U_b + (-L_b) = ε₁ + ε₂`. -/
theorem boxU_add_neg_boxL (b : Box μ ν lam) : boxU b + -boxL b = wt2 1 1 := by
  rw [boxU, boxL, wt2_neg, wt2_add]
  congr 1 <;> ring

/-- The multiset `{U_c, -L_c : c ∈ ρ}` over the cells of `ρ`, as a sum over the subtype. -/
theorem tangentWts_eq_univ (ρ : YoungDiagram) :
    tangentWts ρ = (Finset.univ : Finset ρ.cells).val.map
        (fun c : ρ.cells => wt2 ((ρ.arm c.1 : ℤ) + 1) (-(ρ.leg c.1 : ℤ))) +
      (Finset.univ : Finset ρ.cells).val.map
        (fun c : ρ.cells => wt2 (-(ρ.arm c.1 : ℤ)) ((ρ.leg c.1 : ℤ) + 1)) := by
  have hb : ∀ (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → TBasis →₀ ℤ),
      (Finset.univ : Finset s).val.map (fun c : s => g c.1) = s.val.map g := by
    intro s g
    rw [Finset.univ_eq_attach, Finset.attach_val]
    exact Multiset.attach_map_val' s.val g
  rw [hb ρ.cells (fun c => wt2 ((ρ.arm c : ℤ) + 1) (-(ρ.leg c : ℤ))),
    hb ρ.cells (fun c => wt2 (-(ρ.arm c : ℤ)) ((ρ.leg c : ℤ) + 1)), tangentWts]
  rw [show (fun c : ℕ × ℕ => ({wt2 ((ρ.arm c : ℤ) + 1) (-(ρ.leg c : ℤ)),
      wt2 (-(ρ.arm c : ℤ)) ((ρ.leg c : ℤ) + 1)} : Multiset (TBasis →₀ ℤ))) =
      fun c => {wt2 ((ρ.arm c : ℤ) + 1) (-(ρ.leg c : ℤ))} +
        {wt2 (-(ρ.arm c : ℤ)) ((ρ.leg c : ℤ) + 1)} from
    funext fun c => (Multiset.singleton_add _ _).symm]
  rw [Multiset.bind_add, Multiset.bind_singleton, Multiset.bind_singleton]

/-- **`vtWts` is the multiset of the weights `U_b` and `-L_b` of the boxes.** -/
theorem vtWts_eq_boxes (μ ν lam : YoungDiagram) :
    vtWts μ ν lam = (Finset.univ : Finset (Box μ ν lam)).val.map boxU +
      (Finset.univ : Finset (Box μ ν lam)).val.map (fun b => -boxL b) := by
  have hsplit : ∀ F : Box μ ν lam → TBasis →₀ ℤ,
      (Finset.univ : Finset (Box μ ν lam)).val.map F =
        (Finset.univ : Finset μ.cells).val.map (fun c => F (Sum.inl c)) +
          ((Finset.univ : Finset ν.cells).val.map (fun c => F (Sum.inr (Sum.inl c))) +
            (Finset.univ : Finset lam.cells).val.map (fun c => F (Sum.inr (Sum.inr c)))) := by
    intro F
    have hF : F = Sum.elim (fun c => F (Sum.inl c))
        (Sum.elim (fun c => F (Sum.inr (Sum.inl c))) (fun c => F (Sum.inr (Sum.inr c)))) := by
      funext b
      rcases b with b | b | b <;> rfl
    conv_lhs => rw [hF]
    rw [TSProof.univ_val_map_sumElim, TSProof.univ_val_map_sumElim]
  have hL : ∀ (a l : ℕ), -wt2 (a : ℤ) (-(l : ℤ) - 1) = wt2 (-(a : ℤ)) ((l : ℤ) + 1) := by
    intro a l
    rw [wt2_neg]
    congr 1
    ring
  rw [hsplit, hsplit, vtWts, tangentWts_eq_univ, tangentWts_eq_univ, tangentWts_eq_univ]
  simp only [boxU, boxL, boxAL, hL]
  abel

end Weights

/-! ## `K`-polynomials -/

section KPoly

open Geo StairTC

/-- **The coordinate ring of a homogeneous subspace, with the character.** For a subspace `V`
homogeneous for the weights `wt` and the ideal `I` of the polynomials vanishing on `V`, `ℂ[ι]/I`
is presented as a polynomial ring in `dim V` variables of weights `L k` (refined by the total
degree `1`), the weights of a homogeneous basis of `V`: each `L k` is the weight of a coordinate,
and `Σ_k e^{L k}` is the character of the coordinates on `V`. This is
`LinCone.exists_isPres_vanishing` with the character of `Cor44.exists_wtBasis` kept. -/
theorem exists_isPres_vanishing_char {ι : Type} [Fintype ι] [DecidableEq ι]
    (wt : ι → TBasis →₀ ℤ) (V : Submodule ℂ (ι → ℂ)) (hV : IsWtHom wt V)
    (I : Ideal (MvPolynomial ι ℂ)) (hI : ∀ f, f ∈ I ↔ ∀ z ∈ V, eval z f = 0) :
    ∃ (N : ℕ) (L : Fin N → TBasis →₀ ℤ) (Φ : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial (Fin N) ℂ)
      (Ψ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial ι ℂ),
      TSProof.IsPres (refineW TBasis.deg wt) (refineW TBasis.deg L) I Φ Ψ ∧
        (∀ k, L k ∈ Finset.univ.image wt) ∧ ∑ k, ex (L k) = coordChar wt V := by
  obtain ⟨N, hN⟩ : ∃ N, Module.finrank ℂ V = N := ⟨_, rfl⟩
  obtain ⟨b, L, hbV, hbw, hLim, hli, hspan, hchar⟩ := WGA.Cor44.exists_wtBasis wt V hV N hN
  let B : (Fin N → ℂ) →ₗ[ℂ] (ι → ℂ) := Fintype.linearCombination ℂ b
  have hB : ∀ t, B t = ∑ k, t k • b k := fun t => Fintype.linearCombination_apply ℂ b t
  have hBV : ∀ t, B t ∈ V := fun t => by
    rw [hB]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hbV k)
  have hker : LinearMap.ker B = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro t ht
    exact hli t (by rw [← hB]; exact ht)
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective B hker
  have hψB : ∀ t, ψ (B t) = t := fun t => by
    have := LinearMap.congr_fun hψ t
    simpa using this
  let ℓ : Fin N → MvPolynomial ι ℂ := fun k =>
    ∑ v, C (ψ (fun j => if v = j then 1 else 0) k) * X v
  let Φ : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial (Fin N) ℂ := aeval fun v => ∑ k, C (b k v) * X k
  let Ψ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial ι ℂ := aeval ℓ
  have hℓ : ∀ k z, eval z (ℓ k) = ψ z k := by
    intro k z
    rw [LinearMap.pi_apply_eq_sum_univ ψ z]
    simp only [ℓ, map_sum, map_mul, eval_C, eval_X, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  have hΦev : ∀ t f, eval t (Φ f) = eval (B t) f := by
    intro t f
    have h : (eval t).comp (Φ : MvPolynomial ι ℂ →+* MvPolynomial (Fin N) ℂ) = eval (B t) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [Φ]
      · intro v
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom, Φ, aeval_X,
          map_sum, map_mul, eval_C, eval_X, hB, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    exact RingHom.congr_fun h f
  have hΨev : ∀ z g, eval z (Ψ g) = eval (ψ z) g := by
    intro z g
    have h : (eval z).comp (Ψ : MvPolynomial (Fin N) ℂ →+* MvPolynomial ι ℂ) = eval (ψ z) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [Ψ]
      · intro k
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom, Ψ, aeval_X,
          eval_X, hℓ]
    exact RingHom.congr_fun h g
  refine ⟨N, L, Φ, Ψ, ⟨?_, ?_, ?_, ?_⟩, hLim, hchar⟩
  · -- `Φ` sends a coordinate to a polynomial of the same weight
    intro v
    show IsWeightedHomogeneous _ (aeval _ (X v)) _
    rw [aeval_X]
    refine IsWeightedHomogeneous.sum _ _ _ fun k _ => ?_
    by_cases h0 : b k v = 0
    · rw [h0, C_0, zero_mul]
      exact isWeightedHomogeneous_zero _ _ _
    · have hw : wt v = L k := by
        by_contra hne
        exact h0 (hbw k v hne)
      have h := (isWeightedHomogeneous_C (refineW TBasis.deg L) (b k v)).mul
        (isWeightedHomogeneous_X ℂ (refineW TBasis.deg L) k)
      rw [zero_add] at h
      convert h using 1
      simp [refineW, hw]
  · -- `Φ` vanishes on `I`, since `B t ∈ V`
    intro f hf
    apply MvPolynomial.funext
    intro t
    rw [hΦev, map_zero]
    exact (hI f).1 hf _ (hBV t)
  · -- `Φ (Ψ t_k) = t_k`
    intro k
    apply MvPolynomial.funext
    intro t
    rw [hΦev]
    show eval (B t) (aeval ℓ (X k)) = _
    rw [aeval_X, hℓ, hψB, eval_X]
  · -- `z_v - Ψ (Φ z_v)` vanishes on `V`
    intro v
    rw [hI]
    intro z hz
    obtain ⟨c, rfl⟩ := hspan z hz
    rw [map_sub, eval_X, hΨev, hΦev, eval_X]
    have h : ψ (∑ k, c k • b k) = c := by
      rw [← hB]
      exact hψB c
    rw [h, hB, sub_self]

/-- **The `K`-polynomial of a presented quotient**: if `ℂ[σ]/I` is presented as the polynomial
ring `ℂ[τ]`, with all weights of total-degree coordinate `1`, then
`∏_{τ} (1 - e^{wτ}) 𝒦(ℂ[σ]/I) = ∏_{σ} (1 - e^{w})`. This is the first part of the proof of
`LinCone.kPoly_eq_altSumM_of_isPres`. -/
theorem altSumM_kPoly_of_isPres {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] {w : σ → TBasis →₀ ℤ} {wτ : τ → TBasis →₀ ℤ}
    (hw : ∀ v, w v TBasis.deg = 1) (hwτ : ∀ k, wτ k TBasis.deg = 1)
    {I : Ideal (MvPolynomial σ ℂ)}
    {Φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ} {Ψ : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial σ ℂ}
    (hP : TSProof.IsPres w wτ I Φ Ψ) :
    altSumM ((Finset.univ : Finset τ).val.map wτ) (kPoly w I) =
      altSumM ((Finset.univ : Finset σ).val.map w) delta0 := by
  have hh := TSProof.hilb_eq_of_isPres (fun v => LinCone.ne_zero_of_deg (hw v))
    (fun k => LinCone.ne_zero_of_deg (hwτ k)) hP
  have hk : kPoly w I =
      altSumM ((Finset.univ : Finset σ).val.map w) (fun γ => (hilb wτ ⊥ γ : ℤ)) := by
    rw [kPoly_eq_altSum, altSum_eq_altSumM, hh]
  have hbot : altSumM ((Finset.univ : Finset τ).val.map wτ) (fun γ => (hilb wτ ⊥ γ : ℤ)) =
      delta0 := by
    rw [← altSum_eq_altSumM, ← kPoly_eq_altSum]
    funext γ
    rw [FreeAux.kPoly_bot wτ (isPositive_of_deg wτ hwτ) γ]
    simp only [delta0]
    congr
  rw [hk, ← altSumM_add, add_comm, altSumM_add, hbot]

/-- At a smooth point the one-hook choice records all tangent multiplicities.
The tangent weights are U on the complement of the upper normal hooks and
−L on the upper normal hooks. This retains the weight data needed for the
row calculation in `notes/stanley_8_5/canonical_diagram/canonical_diagram.md` (6d4d077, §Proof). -/
theorem ktcLinear_with_tangent_counts {μ ν lam : YoungDiagram} (hs : lam.size = μ.size + ν.size)
    {d : ℕ} (h : KTT.SmoothAtDim (μ, ν, lam) d) :
    ∃ A : Finset (StanleySum.Box μ ν lam), KTCLinear μ ν lam A ∧
      ∀ γ, ((Aᶜ).val.map boxU + A.val.map (fun b => -boxL b)).count γ =
        finrank ℂ ↥(Submodule.span ℂ (tcZero μ ν lam) ⊓ wtPiece (wT μ ν lam) γ) := by
  obtain ⟨W, hWd, hWh, hWI, hWz⟩ := exists_subspace_of_smoothAtDim h
  have hpiece := finrank_tc_piece hs h hWd hWh hWz
  obtain ⟨n, L, Φ, Ψ, hP, hLim, hchar⟩ := exists_isPres_vanishing_char (wT μ ν lam) W hWh _ hWI
  set P : Multiset (TBasis →₀ ℤ) := (Finset.univ : Finset (Fin n)).val.map L with hPdef
  have hPchar : (P.map ex).sum = coordChar (wT μ ν lam) W := by
    rw [hPdef, Multiset.map_map, ← hchar]
    rfl
  have hcountP := count_eq_finrank_of_char _ _ _ hPchar
  have hcountV := count_vtWts μ ν lam
  rw [vtWts_eq_boxes] at hcountV
  obtain ⟨A, -, hchoice⟩ := Isotropic.exists_choice boxU (fun b => -boxL b) (wt2 1 1)
    boxU_add_neg_boxL Finset.univ P (fun γ => by rw [hcountP, hcountP, hcountV]; exact hpiece γ)
  refine ⟨A, ?_, fun γ => ?_⟩
  case refine_2 =>
    have he : tcZero μ ν lam = (W : Set _) := Set.ext hWz
    rw [Finset.compl_eq_univ_sdiff, ← hchoice, he, Submodule.span_eq, hcountP]
  have hA : P + (A.val.map boxU + (Finset.univ \ A).val.map (fun b => -boxL b)) =
      (Finset.univ : Finset (Box μ ν lam)).val.map boxU +
        (Finset.univ : Finset (Box μ ν lam)).val.map (fun b => -boxL b) := by
    have hs' : (Finset.univ : Finset (Box μ ν lam)).val = (Finset.univ \ A).val + A.val := by
      rw [Finset.sdiff_val, tsub_add_cancel_of_le (Finset.val_le_iff.mpr (Finset.subset_univ _))]
    rw [hchoice, hs', Multiset.map_add, Multiset.map_add]
    abel
  -- the weights of `W` and those of `normalWts A` are the weights of `V_T`
  have hM : P.map addDeg + normalWts A = (vtWts μ ν lam).map addDeg := by
    rw [vtWts_eq_boxes, ← hA, Multiset.map_add, normalWts, Finset.compl_eq_univ_sdiff,
      Multiset.map_add]
    simp only [Multiset.map_map]
    rfl
  -- the `K`-polynomials
  have hLdeg : ∀ k, L k TBasis.deg = 0 := by
    intro k
    obtain ⟨u, -, hu⟩ := Finset.mem_image.mp (hLim k)
    rw [← hu]
    exact wT_deg μ ν lam u
  have hwdeg : ∀ v, refineW TBasis.deg (wT μ ν lam) v TBasis.deg = 1 :=
    refineW_deg _ (wT_deg μ ν lam)
  have hTC : altSumM (P.map addDeg) (kTC μ ν lam) =
      altSumM ((Finset.univ : Finset (TVar μ ν lam)).val.map (wT' μ ν lam)) delta0 := by
    have h1 := altSumM_kPoly_of_isPres hwdeg (refineW_deg L hLdeg) hP
    rw [hPdef, Multiset.map_map]
    exact h1
  have heq : altSumM (P.map addDeg) (kTC μ ν lam) =
      altSumM (P.map addDeg) (altSumM (normalWts A) (kTS μ ν lam)) := by
    rw [hTC, ← tangentSpaceKPoly μ ν lam, ← hM, altSumM_add]
  have hne : ∀ v ∈ P.map addDeg, v ≠ 0 := by
    intro v hv
    obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.mp hv
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp hγ
    exact addDeg_ne_zero _ (hLdeg k)
  have hfinTC : (Function.support (kTC μ ν lam)).Finite :=
    kPoly_support_finite _ (isPositive_of_deg _ hwdeg) _ (LinCone.tc_homogeneous μ ν lam)
  have hfinTS : (Function.support (kTS μ ν lam)).Finite :=
    kPoly_support_finite _ (isPositive_of_deg _ hwdeg) _
      (isHomogeneousIdeal_tangentConeIdeal _ _ (wT_deg _ _ _) _ (chartIdealT_homogeneous _ _ _))
  exact Isotropic.altSumM_injective _ hne hfinTC (altSumM_support_finite _ _ hfinTS) heq

/-- **At a smooth point the tangent cone has one normal weight for each box.** If
`|λ| = |μ| + |ν|` and `𝔏` is smooth at `I_T` of dimension `d`, there is a set `A` of boxes with
`𝒦(TC_T) = 𝒦(V_T) ∏_{b∈A} (1 - e^{U_b + σ}) ∏_{b∉A} (1 - e^{-L_b + σ})`, with `σ` the weight of
the total degree. The proof is in the header of this file. It reaches no `sorry` (`#sorry_deps`,
9 December 2026). -/
theorem ktcLinear_of_lagrangian {μ ν lam : YoungDiagram} (hs : lam.size = μ.size + ν.size)
    {d : ℕ} (h : KTT.SmoothAtDim (μ, ν, lam) d) :
    ∃ A : Finset (StanleySum.Box μ ν lam), KTCLinear μ ν lam A := by
  obtain ⟨A, ha, -⟩ := ktcLinear_with_tangent_counts hs h
  exact ⟨A, ha⟩

end KPoly

end

end StanleySmooth

end UnionCorr
