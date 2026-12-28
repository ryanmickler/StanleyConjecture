import StanleyConj.UnionPsi

/-!
# Statement F through the classes `[𝔑_κ]`: proofs of the algebraic part

This file proves Statement F for the map `Ψ` of `UnionPsi.lean` from the stratum product in
Theorem A.2 (`costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes`).
The fixed-point version also uses the note's translation of Nakajima's theorem (Theorem A.6). With
`TangentSpaceNonzero` these give the Jack equality `UnionJack` (`unionJack_of_GrojnowskiProduct`).
Theorems A.2 and A.6 are hypotheses here. `UnionJackFromFK.lean` proves the Jack equality and
Statement F without them.

**Sources.**
* `union_correspondence_note.tex` (version of 7 December 2026), Appendix A, ours and unpublished:
  Theorem A.2, Corollaries A.3 and A.7, Theorem A.6. Theorem numbers without a file name in this
  file refer to it.
* H. Nakajima, arXiv:1401.6782v1, Theorem 3.18 and Corollary 3.20, through
  `nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi` (`UnionPsi.lean`).
* I. Grojnowski, Math. Res. Lett. 3 (1996), Theorem 2, and K. Costello and I. Grojnowski,
  arXiv:math/0310189v1, Theorems 6.1.1 and 6.1.2, give the Hopf algebra background.
  Theorem A.2 of the note gives the binomial identity used here.

Write `[𝔑_d] = NLoc d`, `c_d = ∏_k d_k!`, `J_λ = jackJ jackAlpha P λ`, `e_λ = eulerJ λ` (the Euler
class of the tangent space of the Hilbert scheme at `I_λ`, at `ε₁ = α`, `ε₂ = -1`).

* `psiMap_mul` (Corollary A.3 from Theorem A.2). `Ψ` is linear (`PsiProofs.psiLin`), and every
  `Ψ(f)` is supported on the partitions of size at most `N = max_{d ∈ supp f} |d|`. On functions
  supported in a fixed finite set `S`, `⋆` is the bilinear map `PsiProofs.corrBil S`. On
  monomials, Theorem A.2 and `c_d c_e ∏_k binom(d_k + e_k, d_k) = c_{d+e}`
  (`PsiProofs.factProd_mul`) give `Ψ(p_d) ⋆ Ψ(p_e) = Ψ(p_{d+e})`.
* `psiMap_one` (Corollary A.3, the unit). `Ψ(1) = [𝔑_∅]`. The chart `U_∅` has no coordinates,
  its only point lies in `𝔑°_∅`, so the ideal of `𝔑_∅` and the ideal of the chart are both `0`,
  and `[𝔑_∅]|_{I_∅} = 1 = e_∅`. Together: `statementFPsi_of_GrojnowskiProduct`.
* `statementFBasis_of_psi` (Corollary A.7 from Corollary A.3 and Theorem A.6). With
  `J'_λ = (-1)^{|λ|} ς(J_λ)` and `J_μ J_ν = Σ_{|κ| = |μ| + |ν|} g_κ J_κ`, the multiplicativity of
  `ς` gives `J'_μ J'_ν = Σ_κ g_κ J'_κ`, so `[I_μ] ⋆ [I_ν] = Σ_κ g_κ [I_κ]`. At `I_κ` this reads
  `[𝔏]|_{(μ,ν,κ)} = g_κ e_κ`.
* `statementF_of_GrojnowskiProduct`, `unionJack_of_GrojnowskiProduct`: with `statementFIffBasis`
  and `fImpliesUnionJack` of `UnionGrojnowskiProofs.lean`.

No `sorry` in this file. `psiMap_mul`, `psiMap_one` and `statementFPsi_of_GrojnowskiProduct` use
no `sorry`. `statementFBasis_of_psi`, `statementF_of_GrojnowskiProduct` and
`unionJack_of_GrojnowskiProduct` use only the Jack norm formula `SymFun.jackForm_jackJ_self`
(through `GrojProofs.eq_sum_J`, proved in `JackLimitMain.lean`), besides their hypotheses.
-/

open MvPolynomial SymFun

namespace UnionCorr

noncomputable section

namespace PsiProofs

open GrojProofs

/-! ## The map `Ψ` is linear -/

theorem NLoc_eq_zero {d : PowType} {κ : YoungDiagram} (h : κ.size ≠ PowType.size d) :
    NLoc d κ = 0 :=
  if_neg h

theorem psiMap_eq_sum (f : SymFun (RatFunc ℚ)) (T : Finset PowType) (hT : f.support ⊆ T)
    (κ : YoungDiagram) :
    psiMap f κ =
      ∑ d ∈ T, coeff d f * (d.prod fun _ m => (m.factorial : RatFunc ℚ)) * NLoc d κ := by
  unfold psiMap
  exact Finsupp.sum_of_support_subset (AddMonoidAlgebra.coeff f) hT _ (fun d _ => by simp)

/-- `Ψ` as a linear map. -/
def psiLin : SymFun (RatFunc ℚ) →ₗ[RatFunc ℚ] (YoungDiagram → RatFunc ℚ) where
  toFun := psiMap
  map_add' f g := by
    classical
    funext κ
    rw [Pi.add_apply, psiMap_eq_sum (f + g) (f.support ∪ g.support) support_add κ,
      psiMap_eq_sum f (f.support ∪ g.support) Finset.subset_union_left κ,
      psiMap_eq_sum g (f.support ∪ g.support) Finset.subset_union_right κ,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [coeff_add]
    ring
  map_smul' a f := by
    funext κ
    show psiMap (a • f) κ = a * psiMap f κ
    rw [psiMap_eq_sum (a • f) f.support support_smul κ, psiMap_eq_sum f f.support subset_rfl κ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [coeff_smul, smul_eq_mul]
    ring

/-- The linear map `psiLin` sends `f` to `Ψ(f) = psiMap f`. -/
theorem psiLin_apply (f : SymFun (RatFunc ℚ)) : psiLin f = psiMap f := rfl

theorem psiMap_monomial (d : PowType) (a : RatFunc ℚ) (κ : YoungDiagram) :
    psiMap (monomial d a) κ = a * (d.prod fun _ m => (m.factorial : RatFunc ℚ)) * NLoc d κ := by
  classical
  rw [psiMap_eq_sum _ {d} support_monomial_subset, Finset.sum_singleton, coeff_monomial,
    if_pos rfl]

/-! ## Supports -/

theorem NLoc_support (d : PowType) (N : ℕ) (hd : PowType.size d ≤ N) (κ : YoungDiagram)
    (h : NLoc d κ ≠ 0) : κ ∈ MacCongruence.sizeLE N := by
  rw [MacCongruence.mem_sizeLE]
  by_contra hκ
  exact h (NLoc_eq_zero fun e => hκ (by rw [e]; exact hd))

theorem psiMap_support (f : SymFun (RatFunc ℚ)) (N : ℕ)
    (hN : ∀ d ∈ f.support, PowType.size d ≤ N) (κ : YoungDiagram) (h : psiMap f κ ≠ 0) :
    κ ∈ MacCongruence.sizeLE N := by
  by_contra hκ
  apply h
  rw [psiMap_eq_sum f f.support subset_rfl]
  refine Finset.sum_eq_zero fun d hd => ?_
  by_cases h0 : NLoc d κ = 0
  · rw [h0, mul_zero]
  · exact absurd (NLoc_support d N (hN d hd) κ h0) hκ

/-! ## The product `⋆` on functions supported in a finite set -/

/-- `⋆` on the functions supported in `S`, a bilinear map. -/
def corrBil (S : Finset YoungDiagram) :
    (YoungDiagram → RatFunc ℚ) →ₗ[RatFunc ℚ] (YoungDiagram → RatFunc ℚ) →ₗ[RatFunc ℚ]
      (YoungDiagram → RatFunc ℚ) :=
  LinearMap.mk₂ (RatFunc ℚ)
    (fun ϑ₁ ϑ₂ lam =>
      ∑ μ ∈ S, ∑ ν ∈ S, corrRestr μ ν lam * ϑ₁ μ * ϑ₂ ν / (eulerJ μ * eulerJ ν))
    (fun _ _ _ => by
      funext lam
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    (fun _ _ _ => by
      funext lam
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    (fun _ _ _ => by
      funext lam
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    (fun _ _ _ => by
      funext lam
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

theorem corrProd_eq_corrBil (S : Finset YoungDiagram) (ϑ₁ ϑ₂ : YoungDiagram → RatFunc ℚ)
    (h1 : ∀ μ, ϑ₁ μ ≠ 0 → μ ∈ S) (h2 : ∀ ν, ϑ₂ ν ≠ 0 → ν ∈ S) :
    corrProd ϑ₁ ϑ₂ = corrBil S ϑ₁ ϑ₂ := by
  funext lam
  rw [corrProd_eq_sum ϑ₁ ϑ₂ S S h1 h2]
  rfl

/-! ## The factorial identity -/

/-- `c_d c_e ∏_k binom(d_k + e_k, d_k) = c_{d+e}`, with `c_d = ∏_k d_k!`. -/
theorem factProd_mul (d e : PowType) :
    (d.prod fun _ m => (m.factorial : RatFunc ℚ)) * (e.prod fun _ m => (m.factorial : RatFunc ℚ)) *
        ((d + e).prod fun k _ => ((d k + e k).choose (d k) : RatFunc ℚ)) =
      (d + e).prod fun _ m => (m.factorial : RatFunc ℚ) := by
  classical
  have hd : d.support ⊆ d.support ∪ e.support := Finset.subset_union_left
  have he : e.support ⊆ d.support ∪ e.support := Finset.subset_union_right
  have hde : (d + e).support ⊆ d.support ∪ e.support := Finsupp.support_add
  rw [Finsupp.prod_of_support_subset d hd (fun _ m => (m.factorial : RatFunc ℚ))
      (fun _ _ => by simp),
    Finsupp.prod_of_support_subset e he (fun _ m => (m.factorial : RatFunc ℚ))
      (fun _ _ => by simp),
    Finsupp.prod_of_support_subset (d + e) hde (fun _ m => (m.factorial : RatFunc ℚ))
      (fun _ _ => by simp),
    Finsupp.prod, Finset.prod_subset hde, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [Finsupp.add_apply]
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (d k) (e k))
    rw [Nat.add_sub_cancel_left] at h
    rw [← h]
    push_cast
    ring
  · intro k _ hk
    rw [Finsupp.notMem_support_iff, Finsupp.add_apply] at hk
    have h1 : d k = 0 := by omega
    have h2 : e k = 0 := by omega
    simp [h1, h2]

/-! ## The class `[𝔑_∅]` -/

instance : IsEmpty (Cell (⊥ : YoungDiagram)) :=
  ⟨fun c => YoungDiagram.notMem_bot c.1 ((YoungDiagram.mem_cells c.1).1 c.2)⟩

instance : IsEmpty (ChartVar (⊥ : YoungDiagram)) :=
  ⟨fun v => by unfold ChartVar at v; exact isEmptyElim v.1.2.1⟩

theorem hilb_bot_of_isEmpty {σ G : Type*} [Fintype σ] [DecidableEq σ] [IsEmpty σ]
    [DecidableEq G] (w : σ → G →₀ ℤ) (γ : G →₀ ℤ) :
    Geo.hilb w ⊥ γ = if γ = 0 then 1 else 0 := by
  have h0 : ∀ d : σ →₀ ℕ, d = 0 := fun d => Finsupp.ext fun x => isEmptyElim x
  unfold Geo.hilb
  have hc : ((⊥ : Ideal (MvPolynomial σ ℂ)).restrictScalars ℂ).comap
      (Geo.gradedPiece w γ).subtype = ⊥ := by
    rw [Submodule.restrictScalars_bot, Submodule.comap_bot, Submodule.ker_subtype]
  rw [hc, (Submodule.quotEquivOfEqBot _ rfl).finrank_eq]
  split_ifs with hγ
  · subst hγ
    have htop : Geo.gradedPiece w 0 = ⊤ := by
      rw [eq_top_iff]
      intro p _
      rw [Geo.gradedPiece, mem_weightedHomogeneousSubmodule]
      intro d _
      rw [h0 d, map_zero]
    rw [htop, finrank_top, (isEmptyAlgEquiv ℂ σ).toLinearEquiv.finrank_eq, Module.finrank_self]
  · have hbot : Geo.gradedPiece w γ = ⊥ := by
      rw [eq_bot_iff]
      intro p hp
      have hp' := (mem_weightedHomogeneousSubmodule _ _ _ _).mp hp
      have hc0 : coeff 0 p = 0 := by
        by_contra hne
        exact hγ ((hp' hne).symm.trans (map_zero _))
      rw [Submodule.mem_bot, eq_C_of_isEmpty p, hc0, map_zero]
    rw [hbot, finrank_bot]

theorem kPoly_bot_of_isEmpty {σ G : Type*} [Fintype σ] [DecidableEq σ] [IsEmpty σ]
    [DecidableEq G] (w : σ → G →₀ ℤ) (γ : G →₀ ℤ) :
    Geo.kPoly w ⊥ γ = if γ = 0 then 1 else 0 := by
  unfold Geo.kPoly
  rw [Finset.univ_eq_empty, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
    pow_zero, one_mul, Finset.sum_empty, sub_zero, hilb_bot_of_isEmpty]
  split_ifs <;> simp

/-- With no coordinates, the class of the whole space is `1`. -/
theorem mdeg_bot_of_isEmpty {σ G : Type*} [Fintype σ] [DecidableEq σ] [IsEmpty σ]
    (w : σ → G →₀ ℤ) : Geo.mdeg w ⊥ = 1 := by
  classical
  have hk : Geo.kMoment w ⊥ 0 = 1 := by
    unfold Geo.kMoment
    rw [finsum_eq_single _ 0]
    · rw [kPoly_bot_of_isEmpty, if_pos rfl]
      simp
    · intro γ hγ
      rw [kPoly_bot_of_isEmpty, if_neg hγ]
      simp
  rw [Geo.mdeg_eq_of_moments w ⊥ 0 (fun k hk => absurd hk (Nat.not_lt_zero k))
    (by rw [hk]; exact one_ne_zero), hk]
  simp

theorem tangentConeIdeal_bot {σ : Type*} :
    tangentConeIdeal (⊥ : Ideal (MvPolynomial σ ℂ)) = ⊥ := by
  unfold tangentConeIdeal
  rw [Ideal.span_eq_bot]
  rintro _ ⟨f, hf, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_bot] at hf
  subst hf
  simp [lowForm]

theorem chartIdeal_bot : chartIdeal ⊥ = ⊥ := by
  unfold chartIdeal
  rw [Ideal.span_eq_bot]
  rintro _ ⟨p, rfl⟩
  exact isEmptyElim p.1

/-- The only point of the chart `U_∅` is in `𝔑°_∅`. -/
theorem mem_NSet_zero_bot : (isEmptyElim : ChartVar ⊥ → ℂ) ∈ NSet 0 ⊥ := by
  refine ⟨Matrix.ext fun i _ => isEmptyElim i, 0, Fin.elim0, Fin.elim0, Fin.elim0,
    Function.injective_of_subsingleton _, fun k => by simp, fun i => Fin.elim0 i, ?_⟩
  have h : {f : Plane | evalPair (mulMat ⊥ (isEmptyElim : ChartVar ⊥ → ℂ) .x)
      (mulMat ⊥ (isEmptyElim : ChartVar ⊥ → ℂ) .y) f = 0} = Set.univ :=
    Set.eq_univ_of_forall fun f => Matrix.ext fun i _ => isEmptyElim i
  rw [pointIdeal, h, Ideal.span_univ, iInf_of_empty]

theorem vanishingIdeal_NSet_zero_bot : vanishingIdeal ℂ (NSet 0 ⊥) = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  have h := (mem_vanishingIdeal_iff.1 hp) _ mem_NSet_zero_bot
  rw [eq_C_of_isEmpty p, aeval_eq_eval, eval_C] at h
  rw [Ideal.mem_bot, eq_C_of_isEmpty p, h, map_zero]

end PsiProofs

open GrojProofs PsiProofs

/-! ## Corollary A.3 from Theorem A.2 -/

/-- **Corollary A.3**, the product part, from Theorem A.2: `Ψ(f g) = Ψ(f) ⋆ Ψ(g)`. -/
theorem psiMap_mul
    (h : costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes)
    (f g : SymFun (RatFunc ℚ)) :
    psiMap (f * g) = corrProd (psiMap f) (psiMap g) := by
  classical
  have hfN : ∀ d ∈ f.support, PowType.size d ≤
      f.support.sup PowType.size + g.support.sup PowType.size :=
    fun d hd => le_trans (Finset.le_sup (f := PowType.size) hd) (Nat.le_add_right _ _)
  have hgN : ∀ e ∈ g.support, PowType.size e ≤
      f.support.sup PowType.size + g.support.sup PowType.size :=
    fun e he => le_trans (Finset.le_sup (f := PowType.size) he) (Nat.le_add_left _ _)
  have hf : psiMap f = ∑ d ∈ f.support,
      (coeff d f * (d.prod fun _ m => (m.factorial : RatFunc ℚ))) • NLoc d := by
    funext κ
    rw [psiMap_eq_sum f _ subset_rfl, Finset.sum_apply]
    rfl
  have hg : psiMap g = ∑ e ∈ g.support,
      (coeff e g * (e.prod fun _ m => (m.factorial : RatFunc ℚ))) • NLoc e := by
    funext κ
    rw [psiMap_eq_sum g _ subset_rfl, Finset.sum_apply]
    rfl
  have hfg : f * g = ∑ d ∈ f.support, ∑ e ∈ g.support, monomial (d + e) (coeff d f * coeff e g) := by
    conv_lhs => rw [as_sum f, as_sum g]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [corrProd_eq_corrBil _ _ _ (psiMap_support f _ hfN) (psiMap_support g _ hgN), hf, hg,
    ← psiLin_apply, hfg]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
  rw [← corrProd_eq_corrBil _ _ _ (NLoc_support d _ (hfN d hd)) (NLoc_support e _ (hgN e he)),
    h d e]
  funext κ
  rw [psiLin_apply, psiMap_monomial, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ← factProd_mul d e]
  ring

/-- **Corollary A.3**, the unit part: `Ψ(1) = [H_0]`. -/
theorem psiMap_one : psiMap 1 = unitClass := by
  classical
  funext κ
  have h1 : (1 : SymFun (RatFunc ℚ)) = monomial 0 1 := by rw [← C_apply, C_1]
  rw [h1, psiMap_monomial, one_mul, Finsupp.prod_zero_index, one_mul]
  have hs : PowType.size 0 = 0 := Finsupp.sum_zero_index
  unfold NLoc unitClass fixedClass
  by_cases hκ : κ = ⊥
  · subst hκ
    have hb : (⊥ : YoungDiagram).size = 0 := by
      simp [YoungDiagram.size, YoungDiagram.cells_bot]
    rw [Pi.single_eq_same, if_pos (hb.trans hs.symm), localClass, vanishingIdeal_NSet_zero_bot,
      chartIdeal_bot, tangentConeIdeal_bot, mdeg_bot_of_isEmpty, map_one, div_one]
    simp [eulerJ, YoungDiagram.cells_bot]
  · rw [Pi.single_eq_of_ne hκ, if_neg]
    intro h
    apply hκ
    rw [hs, YoungDiagram.size, Finset.card_eq_zero] at h
    exact YoungDiagram.ext (h.trans YoungDiagram.cells_bot.symm)

/-- Corollary A.3 of `union_correspondence_note.tex`. The stratum product of Theorem A.2
gives `StatementFPsi` by `psiMap_mul` and `psiMap_one`. -/
theorem statementFPsi_of_GrojnowskiProduct
    (h : costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes) :
    StatementFPsi :=
  ⟨psiMap_mul h, psiMap_one⟩

/-! ## Corollary A.7 from Corollary A.3 and Theorem A.6 -/

/-- Proof of `StatementFBasis`, Statement F on the classes of the fixed points, from the product
part of Corollary A.3 and from Theorem A.6
(`nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi`). This is Corollary A.7 of
`union_correspondence_note.tex`. -/
theorem statementFBasis_of_psi
    (hmul : ∀ f g : SymFun (RatFunc ℚ), psiMap (f * g) = corrProd (psiMap f) (psiMap g))
    (hN : nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi) : StatementFBasis := by
  classical
  intro P hP μ ν
  have hμ : SymFun.IsHomogeneous (jackJ jackAlpha P μ) μ.size :=
    (weightedHomogeneousSubmodule (RatFunc ℚ) (fun k : ℕ+ => (k : ℕ)) μ.size).smul_mem _
      (IsOrthoTriangular.homogeneous hP μ)
  have hν : SymFun.IsHomogeneous (jackJ jackAlpha P ν) ν.size :=
    (weightedHomogeneousSubmodule (RatFunc ℚ) (fun k : ℕ+ => (k : ℕ)) ν.size).smul_mem _
      (IsOrthoTriangular.homogeneous hP ν)
  have hhom : SymFun.IsHomogeneous (jackJ jackAlpha P μ * jackJ jackAlpha P ν)
      (μ.size + ν.size) :=
    IsWeightedHomogeneous.mul hμ hν
  obtain ⟨c, hc⟩ : ∃ c : YoungDiagram → RatFunc ℚ,
      jackJ jackAlpha P μ * jackJ jackAlpha P ν =
        ∑ κ ∈ MacCongruence.sizeEq (μ.size + ν.size), c κ • jackJ jackAlpha P κ :=
    ⟨_, eq_sum_J hP hhom⟩
  have hJ : ((-1 : RatFunc ℚ) ^ μ.size • sigmaA (jackJ jackAlpha P μ)) *
      ((-1 : RatFunc ℚ) ^ ν.size • sigmaA (jackJ jackAlpha P ν)) =
        ∑ κ ∈ MacCongruence.sizeEq (μ.size + ν.size),
          c κ • ((-1 : RatFunc ℚ) ^ κ.size • sigmaA (jackJ jackAlpha P κ)) := by
    rw [smul_mul_smul_comm, ← pow_add, ← map_mul sigmaA, hc, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    rw [MacCongruence.mem_sizeEq.1 hκ, map_smul, smul_comm]
  have hpsi : corrProd (fixedClass μ) (fixedClass ν) =
      ∑ κ ∈ MacCongruence.sizeEq (μ.size + ν.size), c κ • fixedClass κ := by
    rw [← hN P hP μ, ← hN P hP ν, ← hmul, hJ, ← psiLin_apply, map_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [map_smul, psiLin_apply, hN P hP κ]
  rw [finsum_corr_eq_sum P μ ν (MacCongruence.sizeEq (μ.size + ν.size))
    (fun κ h => MacCongruence.mem_sizeEq.2 h), hc]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  congr 1
  have h1 := congrFun hpsi κ
  have h2 : (∑ κ' ∈ MacCongruence.sizeEq (μ.size + ν.size), c κ' • fixedClass κ') κ =
      c κ * eulerJ κ := by
    rw [Finset.sum_apply, Finset.sum_eq_single κ]
    · simp only [fixedClass, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    · intro b _ hb
      simp [fixedClass, Pi.single_eq_of_ne (Ne.symm hb)]
    · intro h
      exact absurd hκ h
  rw [corrProd_fixedClass, h2] at h1
  rw [h1, mul_div_assoc, div_self (eulerJ_ne_zero κ), mul_one]

/-! ## Statement F and the Jack equality from Theorems A.2 and A.6 -/

/-- Proof of `StatementF` from Theorems A.2 and A.6 of the union note, through
`statementFBasis_of_psi` and `statementFIffBasis`. -/
theorem statementF_of_GrojnowskiProduct
    (h : costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes)
    (hN : nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi) : StatementF :=
  statementFIffBasis.mpr (statementFBasis_of_psi (psiMap_mul h) hN)

/-- Proof of the Jack equality `UnionJack` (equation (2.1) of `union_correspondence_note.tex`)
from Theorem A.2, Theorem A.6 and `TangentSpaceNonzero`, through `fImpliesUnionJack`. -/
theorem unionJack_of_GrojnowskiProduct
    (h : costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes)
    (hN : nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi)
    (hT : TangentSpaceNonzero) :
    UnionJack :=
  fImpliesUnionJack hT (statementF_of_GrojnowskiProduct h hN)

end

end UnionCorr
