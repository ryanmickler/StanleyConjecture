import StanleyConj.GenGrMaps
import StanleyConj.GenLinearCone
import StanleyConj.WindowTools
import StanleyConj.GenWtCoords
import StanleyConj.GenLineality

/-!
# Cancelling free factors of graded maps between cone rings

Let `P : GrMaps (wσ ⊕ wS) (wY ⊕ wF) I^e J^e` be graded maps between `ℂ[σ ⊕ S]/I^e` and
`ℂ[Y ⊕ F]/J^e`, where `I^e` and `J^e` are the extensions of ideals `I ⊆ ℂ[σ]` and `J ⊆ ℂ[Y]` and
all the weights have total degree `1`. This file proves the facts used to cancel the free
coordinates `S` and `F` (`notes/inprogress/equivariant_core/progress.md`, steps 2 and 3).

* `isHomogeneous_one_of_isWeightedHomogeneous`: weights of total degree `1` make the maps linear.
* `GrMaps.fwd_bwd_X`: if `J` contains no nonzero linear form, `fwd ∘ bwd` is the identity.
* `noLinear_map_inl`: the extension of such an ideal by free variables contains no nonzero linear
  form.
* `pderiv_aeval`: the chain rule for partial derivatives of a substitution.
* `pderiv_mem_of_directional`: the derivative of the image under `bwd` in a free direction `s ∈ S`
  gives a directional derivative that maps `J` into `J`. With weights of the torus of `Y` that
  separate the coordinates, each coordinate direction it involves maps `J` into `J`.

The file is elementary and uses no external source.
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

namespace ConeCoords

variable {σ τ : Type*}

/-! ## Weights of total degree one -/

/-- A polynomial homogeneous for weights of total degree `1`, of a weight of total degree `1`, is
homogeneous of degree `1`. -/
theorem isHomogeneous_one_of_isWeightedHomogeneous {w : σ → TBasis →₀ ℤ}
    (hw : ∀ v, w v TBasis.deg = 1) {f : MvPolynomial σ ℂ} {γ : TBasis →₀ ℤ}
    (hf : IsWeightedHomogeneous w f γ) (hγ : γ TBasis.deg = 1) : f.IsHomogeneous 1 := by
  intro d hd
  have e : ((d.sum fun _ c => c : ℕ) : ℤ) = (Finsupp.weight w d) TBasis.deg := by
    rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finsupp.finsetSum_apply]
    simp [hw]
  rw [hf hd, hγ] at e
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact_mod_cast e

/-! ## No linear forms -/

/-- If `K` contains no nonzero linear form and `α` is nonempty, then the extension of `K` by free
variables contains no nonzero linear form. -/
theorem noLinear_map_inl {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (a₀ : α) (K : Ideal (MvPolynomial α ℂ)) (hK : ∀ g ∈ K, g.IsHomogeneous 1 → g = 0) :
    ∀ g ∈ K.map (rename (Sum.inl : α → α ⊕ β)), g.IsHomogeneous 1 → g = 0 := by
  intro g hg hg1
  -- the maps sending the free variables to constants
  let π : β → (β → ℂ) → MvPolynomial (α ⊕ β) ℂ →ₐ[ℂ] MvPolynomial α ℂ :=
    fun _ c => aeval (Sum.elim X fun b => C (c b))
  have hπK : ∀ c : β → ℂ, ∀ f ∈ K.map (rename (Sum.inl : α → α ⊕ β)),
      aeval (Sum.elim X fun b => C (c b)) f ∈ K := by
    intro c f hf
    have hle : K.map (rename (Sum.inl : α → α ⊕ β)) ≤
        K.comap (aeval (Sum.elim X fun b => C (c b)) : MvPolynomial (α ⊕ β) ℂ →ₐ[ℂ] _) := by
      rw [Ideal.map_le_iff_le_comap]
      intro k hk
      rw [Ideal.mem_comap, Ideal.mem_comap]
      have : (aeval (Sum.elim X fun b => C (c b)) : MvPolynomial (α ⊕ β) ℂ →ₐ[ℂ] _).comp
          (rename Sum.inl) = AlgHom.id ℂ _ := by
        apply MvPolynomial.algHom_ext; intro a; simp
      have h2 := AlgHom.congr_fun this k
      simp only [AlgHom.comp_apply, AlgHom.id_apply] at h2
      rw [h2]
      exact hk
    exact hle hf
  set c : α ⊕ β → ℂ := fun x => coeff (Finsupp.single x 1) g with hc
  have hg_eq : g = ∑ x, C (c x) * X x := LinCone.eq_sum_of_isHomogeneous_one hg1
  rw [hg_eq] at hg ⊢
  -- the value of the substitution
  have hval : ∀ d : β → ℂ, aeval (Sum.elim X fun b => C (d b))
      (∑ x, C (c x) * X x : MvPolynomial (α ⊕ β) ℂ) =
        (∑ a, C (c (Sum.inl a)) * X a) + C (∑ b, c (Sum.inr b) * d b) := by
    intro d
    rw [Fintype.sum_sum_type, map_add, map_sum, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [map_mul, aeval_C, aeval_X, Sum.elim_inl, algebraMap_eq]
    · refine Finset.sum_congr rfl fun b _ => ?_
      simp only [map_mul, aeval_C, aeval_X, Sum.elim_inr, algebraMap_eq, C_mul]
  -- the coefficients on `α` vanish
  have hα : ∀ a, c (Sum.inl a) = 0 := by
    have h0 := hπK 0 _ hg
    rw [hval] at h0
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, map_zero, add_zero] at h0
    have h1 : (∑ a, C (c (Sum.inl a)) * X a : MvPolynomial α ℂ).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ fun a _ => (isHomogeneous_C_mul_X _ a)
    have h2 := hK _ h0 h1
    intro a
    have := congrArg (coeff (Finsupp.single a 1)) h2
    simpa [coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff] using this
  -- the coefficients on `β` vanish
  have hβ : ∀ b, c (Sum.inr b) = 0 := by
    intro b
    have h0 := hπK (Pi.single b 1) _ hg
    rw [hval] at h0
    simp only [hα, map_zero, zero_mul, Finset.sum_const_zero, zero_add] at h0
    have h1 := hK _ (K.mul_mem_right (X a₀) h0) (isHomogeneous_C_mul_X _ a₀)
    have h2 := congrArg (coeff (Finsupp.single a₀ 1)) h1
    simp only [coeff_C_mul, coeff_X, ite_true, mul_one, coeff_zero] at h2
    simpa [Pi.single_apply] using h2
  refine Finset.sum_eq_zero fun x _ => ?_
  rcases x with a | b
  · simp only [hα a, map_zero, zero_mul]
  · simp only [hβ b, map_zero, zero_mul]

end ConeCoords

/-! ## The maps are inverse on the target -/

namespace GrMaps

variable {σ τ : Type*} {wσ : σ → TBasis →₀ ℤ} {wτ : τ → TBasis →₀ ℤ} {I : Ideal (MvPolynomial σ ℂ)}
  {J : Ideal (MvPolynomial τ ℂ)}

/-- **`fwd ∘ bwd` is the identity** when the weights of `τ` have total degree `1` and `J` contains
no nonzero linear form. -/
theorem fwd_bwd_X (P : GrMaps wσ wτ I J) (hτ : ∀ u, wτ u TBasis.deg = 1)
    (hJ : ∀ g ∈ J, g.IsHomogeneous 1 → g = 0) (u : τ) : P.fwd (P.bwd (X u)) = X u := by
  have h1 := StairTC.isWeightedHomogeneous_algHom P.fwd P.fwd_hom (P.bwd_hom u)
  have h2 := isWeightedHomogeneous_X ℂ wτ u
  exact sub_eq_zero.mp (hJ _ (P.fwd_bwd (X u))
    ((ConeCoords.isHomogeneous_one_of_isWeightedHomogeneous hτ h1 (hτ u)).sub
      (ConeCoords.isHomogeneous_one_of_isWeightedHomogeneous hτ h2 (hτ u))))

theorem fwd_comp_bwd (P : GrMaps wσ wτ I J) (hτ : ∀ u, wτ u TBasis.deg = 1)
    (hJ : ∀ g ∈ J, g.IsHomogeneous 1 → g = 0) : P.fwd.comp P.bwd = AlgHom.id ℂ _ :=
  MvPolynomial.algHom_ext fun u => P.fwd_bwd_X hτ hJ u

/-- The images of the coordinates under `bwd` are linear forms. -/
theorem bwd_X_isHomogeneous (P : GrMaps wσ wτ I J) (hσ : ∀ v, wσ v TBasis.deg = 1)
    (hτ : ∀ u, wτ u TBasis.deg = 1) (u : τ) : (P.bwd (X u)).IsHomogeneous 1 :=
  ConeCoords.isHomogeneous_one_of_isWeightedHomogeneous hσ (P.bwd_hom u) (hτ u)

end GrMaps

namespace ConeCoords

variable {σ τ : Type*}

/-! ## The chain rule -/

/-- **The chain rule** for a substitution:
`∂ₛ (g(h)) = ∑ₜ (∂ₜ g)(h) · ∂ₛ hₜ`. -/
theorem pderiv_aeval [Fintype τ] (h : τ → MvPolynomial σ ℂ) (s : σ) (g : MvPolynomial τ ℂ) :
    pderiv s (aeval h g) = ∑ t, aeval h (pderiv t g) * pderiv s (h t) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p t hp =>
    have key : ∀ t', aeval h (pderiv t' (p * X t)) * pderiv s (h t') =
        h t * (aeval h (pderiv t' p) * pderiv s (h t')) +
          (if t' = t then aeval h p * pderiv s (h t) else 0) := by
      intro t'
      rw [pderiv_mul, pderiv_X]
      by_cases ht : t' = t
      · subst ht
        simp only [Pi.single_eq_same, mul_one, map_add, map_mul, aeval_X, ite_true]
        ring
      · have ht' : ¬ t = t' := fun e => ht e.symm
        simp only [Pi.single_apply, ht', ht, ite_false, mul_zero, add_zero, map_mul, aeval_X]
        ring
    rw [Finset.sum_congr rfl (fun t' _ => key t'), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq' Finset.univ t]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    ring

/-! ## Derivatives of linear forms and of homogeneous polynomials -/

/-- The derivative of a linear form is its coefficient. -/
theorem pderiv_of_isHomogeneous_one [Fintype σ] [DecidableEq σ] {f : MvPolynomial σ ℂ}
    (hf : f.IsHomogeneous 1) (i : σ) : pderiv i f = C (coeff (Finsupp.single i 1) f) := by
  conv_lhs => rw [LinCone.eq_sum_of_isHomogeneous_one hf]
  simp only [map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The derivative of a homogeneous polynomial of weight `γ` along `i` is homogeneous of weight
`γ - w i`. -/
theorem isWeightedHomogeneous_pderiv {G : Type*} [AddCommGroup G] {w : σ → G}
    {f : MvPolynomial σ ℂ} {γ : G} (hf : IsWeightedHomogeneous w f γ) (i : σ) :
    IsWeightedHomogeneous w (pderiv i f) (γ - w i) := by
  classical
  intro m hm
  rw [coeff_pderiv] at hm
  have h1 : coeff (m + Finsupp.single i 1) f ≠ 0 := left_ne_zero_of_mul hm
  have h2 := hf h1
  have hs : Finsupp.weight w (Finsupp.single i 1) = w i := by
    simp [Finsupp.weight_apply]
  rw [map_add, hs] at h2
  rw [← h2]
  abel

/-- A linear form with no coefficient on the variables `inr s` is renamed from the left. -/
theorem eq_rename_inl_of_coeff_inr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {f : MvPolynomial (α ⊕ β) ℂ} (hf : f.IsHomogeneous 1)
    (h0 : ∀ b, coeff (Finsupp.single (Sum.inr b) 1) f = 0) :
    f = rename Sum.inl (∑ a, C (coeff (Finsupp.single (Sum.inl a) 1) f) * X a) := by
  conv_lhs => rw [LinCone.eq_sum_of_isHomogeneous_one hf]
  rw [Fintype.sum_sum_type, map_sum]
  simp only [h0, map_zero, zero_mul, Finset.sum_const_zero, add_zero, map_mul, rename_C,
    rename_X]

/-- Partial derivatives in the free variables preserve an extended ideal. -/
theorem pderiv_inr_mem_map_inl {α β : Type*} (K : Ideal (MvPolynomial α ℂ)) (b : β)
    {f : MvPolynomial (α ⊕ β) ℂ} (hf : f ∈ K.map (rename (Sum.inl : α → α ⊕ β))) :
    pderiv (Sum.inr b) f ∈ K.map (rename (Sum.inl : α → α ⊕ β)) := by
  classical
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, -, rfl⟩ := hx
    rw [pderiv_eq_zero_of_notMem_vars]
    · exact Ideal.zero_mem _
    · intro hb
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (vars_rename _ _ hb)
      exact Sum.inl_ne_inr ha
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul a x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx')

/-! ## Free directions -/

section Free

variable {S Y F : Type*} [Fintype σ] [DecidableEq σ] [Fintype S] [DecidableEq S]
  [Fintype Y] [DecidableEq Y] [Fintype F] [DecidableEq F]
  {wσ : σ → TBasis →₀ ℤ} {wS : S → TBasis →₀ ℤ} {wY : Y → TBasis →₀ ℤ} {wF : F → TBasis →₀ ℤ}
  {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial Y ℂ)}

/-- The coefficient of the free variable `s` in the image under `bwd` of the coordinate `x`. -/
def freeCoeff (P : GrMaps (Sum.elim wσ wS) (Sum.elim wY wF) (I.map (rename Sum.inl))
    (J.map (rename Sum.inl))) (s : S) (x : Y ⊕ F) : ℂ :=
  coeff (Finsupp.single (Sum.inr s) 1) (P.bwd (X x))

/-- **A free direction gives a directional derivative that preserves `J`.** For `g ∈ J` and a
free coordinate `s`, `∑_y a_{s,y} ∂_y g ∈ J`, where `a_{s,y}` is the coefficient of `s` in
`bwd(y)`. The proof differentiates `bwd(g) ∈ I^e` along `s` (`pderiv_inr_mem_map_inl`), uses the
chain rule and applies `fwd`, which inverts `bwd` (`GrMaps.fwd_bwd_X`). -/
theorem dirDeriv_mem (P : GrMaps (Sum.elim wσ wS) (Sum.elim wY wF) (I.map (rename Sum.inl))
    (J.map (rename Sum.inl)))
    (hL : ∀ x, Sum.elim wσ wS x TBasis.deg = 1) (hR : ∀ x, Sum.elim wY wF x TBasis.deg = 1)
    (y₀ : Y) (hJ : ∀ g ∈ J, g.IsHomogeneous 1 → g = 0) (s : S) {g : MvPolynomial Y ℂ}
    (hg : g ∈ J) : ∑ y, C (freeCoeff P s (Sum.inl y)) * pderiv y g ∈ J := by
  have hJe := noLinear_map_inl (β := F) y₀ J hJ
  have h1 := pderiv_inr_mem_map_inl I s (P.bwd_mem _ (Ideal.mem_map_of_mem (rename Sum.inl) hg))
  have h2 := P.fwd_mem _ h1
  have hlin : ∀ x, pderiv (Sum.inr s) (P.bwd (X x)) = C (freeCoeff P s x) := fun x =>
    pderiv_of_isHomogeneous_one (P.bwd_X_isHomogeneous hL hR x) _
  rw [MvPolynomial.aeval_unique P.bwd, pderiv_aeval, Fintype.sum_sum_type] at h2
  simp only [Function.comp_apply, hlin, pderiv_rename Sum.inl_injective] at h2
  have hz : ∀ f : F, pderiv (Sum.inr f) (rename (Sum.inl : Y → Y ⊕ F) g) = 0 := fun f =>
    pderiv_eq_zero_of_notMem_vars fun hv => by
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
      exact Sum.inl_ne_inr ha
  simp only [hz, map_zero, zero_mul, Finset.sum_const_zero, add_zero, map_sum, map_mul,
    algHom_C, algebraMap_eq] at h2
  have hfb : ∀ q, P.fwd (aeval (P.bwd ∘ X) q) = q := fun q => by
    have e : aeval (P.bwd ∘ X) q = P.bwd q :=
      congrArg (· q) (MvPolynomial.aeval_unique P.bwd).symm
    rw [e]
    exact AlgHom.congr_fun (P.fwd_comp_bwd hR hJe) q
  simp only [hfb] at h2
  have h3 : rename (Sum.inl : Y → Y ⊕ F) (∑ y, C (freeCoeff P s (Sum.inl y)) * pderiv y g) ∈
      J.map (rename Sum.inl) := by
    simpa only [map_sum, map_mul, rename_C, mul_comm] using h2
  have h4 := Ideal.mem_comap.mpr h3
  rwa [Window.comap_map_rename_inl] at h4

/-- **Each coordinate direction involved in a free direction preserves `J`**, when `J` is
homogeneous for weights `wT` that separate the coordinates of `Y`. If the free coordinate `s`
appears in `bwd(y₀)`, then `∂_{y₀}` maps `J` into `J`. -/
theorem pderiv_mem_of_freeCoeff_ne {H : Type*} (P : GrMaps (Sum.elim wσ wS) (Sum.elim wY wF)
    (I.map (rename Sum.inl)) (J.map (rename Sum.inl)))
    (hL : ∀ x, Sum.elim wσ wS x TBasis.deg = 1) (hR : ∀ x, Sum.elim wY wF x TBasis.deg = 1)
    (hJ : ∀ g ∈ J, g.IsHomogeneous 1 → g = 0) (wT : Y → H →₀ ℤ) (hinj : Function.Injective wT)
    (hJT : IsHomogeneousIdeal wT J) (s : S) (y₀ : Y) (hne : freeCoeff P s (Sum.inl y₀) ≠ 0)
    {g : MvPolynomial Y ℂ} (hg : g ∈ J) : pderiv y₀ g ∈ J := by
  -- the homogeneous components
  have hcomp : ∀ γ, pderiv y₀ (weightedHomogeneousComponent wT γ g) ∈ J := by
    intro γ
    set gγ := weightedHomogeneousComponent wT γ g
    have hgγ : IsWeightedHomogeneous wT gγ γ :=
      weightedHomogeneousComponent_isWeightedHomogeneous _ _
    have hd := dirDeriv_mem P hL hR y₀ hJ s (hJT g hg γ)
    have hc := hJT _ hd (γ - wT y₀)
    rw [map_sum, Finset.sum_eq_single y₀] at hc
    · rw [weightedHomogeneousComponent_C_mul,
        (isWeightedHomogeneous_pderiv hgγ y₀).weightedHomogeneousComponent_same] at hc
      have := J.mul_mem_left (C (freeCoeff P s (Sum.inl y₀))⁻¹) hc
      rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, C_1, one_mul] at this
    · intro y _ hy
      rw [weightedHomogeneousComponent_C_mul,
        (isWeightedHomogeneous_pderiv hgγ y).weightedHomogeneousComponent_ne _ (fun he =>
          hy (hinj (sub_right_injective he).symm)), mul_zero]
    · simp
  -- the sum of the components
  have hsum := sum_weightedHomogeneousComponent wT g
  rw [finsum_eq_sum_of_support_subset _ (Set.Finite.coe_toFinset
    (weightedHomogeneousComponent_finsupp g)).symm.subset] at hsum
  rw [← hsum, map_sum]
  exact Ideal.sum_mem _ fun γ _ => hcomp γ

/-! ## Setting the free coordinates to zero -/

/-- The substitution `S = 0`, from `ℂ[σ ⊕ S]` to `ℂ[σ]`. -/
def evalFree0 : MvPolynomial (σ ⊕ S) ℂ →ₐ[ℂ] MvPolynomial σ ℂ := aeval (Sum.elim X 0)

omit [Fintype σ] [DecidableEq σ] [Fintype S] [DecidableEq S] in
theorem evalFree0_comp_rename :
    (evalFree0 : MvPolynomial (σ ⊕ S) ℂ →ₐ[ℂ] _).comp (rename Sum.inl) = AlgHom.id ℂ _ :=
  MvPolynomial.algHom_ext fun v => by simp [evalFree0]

omit [Fintype σ] [DecidableEq σ] [Fintype S] [DecidableEq S] in
/-- Setting the free coordinates to zero maps an extended ideal back into the ideal. -/
theorem evalFree0_mem {f : MvPolynomial (σ ⊕ S) ℂ} (hf : f ∈ I.map (rename Sum.inl)) :
    evalFree0 f ∈ I := by
  have hle : I.map (rename (Sum.inl : σ → σ ⊕ S)) ≤ I.comap (evalFree0 : _ →ₐ[ℂ] _) := by
    rw [Ideal.map_le_iff_le_comap]
    intro k hk
    rw [Ideal.mem_comap, Ideal.mem_comap]
    have h2 := AlgHom.congr_fun (evalFree0_comp_rename (σ := σ) (S := S)) k
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at h2
    rw [h2]
    exact hk
  exact hle hf

omit [Fintype σ] [DecidableEq σ] [Fintype S] [DecidableEq S] in
/-- Setting the free coordinates to zero preserves homogeneity. -/
theorem isWeightedHomogeneous_evalFree0 {f : MvPolynomial (σ ⊕ S) ℂ} {γ : TBasis →₀ ℤ}
    (hf : IsWeightedHomogeneous (Sum.elim wσ wS) f γ) :
    IsWeightedHomogeneous wσ (evalFree0 f) γ := by
  refine StairTC.isWeightedHomogeneous_algHom _ (fun v => ?_) hf
  rcases v with v | s
  · simpa [evalFree0] using isWeightedHomogeneous_X ℂ wσ v
  · simpa [evalFree0] using isWeightedHomogeneous_zero ℂ wσ (wS s)

omit [Fintype σ] [DecidableEq σ] [Fintype S] [DecidableEq S] in
/-- Setting the free coordinates to zero maps a linear form to a linear form. -/
theorem isHomogeneous_evalFree0 {f : MvPolynomial (σ ⊕ S) ℂ} (hf : f.IsHomogeneous 1) :
    (evalFree0 f : MvPolynomial σ ℂ).IsHomogeneous 1 := by
  have h := StairTC.isWeightedHomogeneous_algHom (wσ := (1 : σ ⊕ S → ℕ))
    (wτ := (1 : σ → ℕ)) (evalFree0 : MvPolynomial (σ ⊕ S) ℂ →ₐ[ℂ] _) (fun v => by
      rcases v with v | s
      · simpa [evalFree0] using isWeightedHomogeneous_X ℂ (1 : σ → ℕ) v
      · simpa [evalFree0] using isWeightedHomogeneous_zero ℂ (1 : σ → ℕ) 1)
    (m := 1) hf
  exact h

/-- The form on `σ` of the coordinate `y`: the image of `y` under `bwd`, with the free
coordinates set to zero. -/
def coordForm (P : GrMaps (Sum.elim wσ wS) (Sum.elim wY wF) (I.map (rename Sum.inl))
    (J.map (rename Sum.inl))) (y : Y) : MvPolynomial σ ℂ :=
  evalFree0 (P.bwd (X (Sum.inl y)))

omit [Fintype σ] [DecidableEq σ] [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
  [Fintype F] [DecidableEq F] in
theorem aeval_coordForm (P : GrMaps (Sum.elim wσ wS) (Sum.elim wY wF) (I.map (rename Sum.inl))
    (J.map (rename Sum.inl))) :
    aeval (coordForm P) = evalFree0.comp (P.bwd.comp (rename Sum.inl)) :=
  MvPolynomial.algHom_ext fun y => by simp [coordForm]

omit [Fintype σ] [DecidableEq σ] [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
  [Fintype F] [DecidableEq F] in
/-- The form of a coordinate is homogeneous of the weight of the coordinate. -/
theorem coordForm_isWeightedHomogeneous (P : GrMaps (Sum.elim wσ wS) (Sum.elim wY wF)
    (I.map (rename Sum.inl)) (J.map (rename Sum.inl))) (y : Y) :
    IsWeightedHomogeneous wσ (coordForm P y) (wY y) :=
  isWeightedHomogeneous_evalFree0 (P.bwd_hom (Sum.inl y))

omit [Fintype σ] [DecidableEq σ] [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y]
  [Fintype F] [DecidableEq F] in
/-- **The ideal is generated by its linear forms and the image of `J`.** For graded maps
between `ℂ[σ ⊕ S]/I^e` and `ℂ[Y ⊕ F]/J^e` with weights of total degree `1`, `I` is generated by
the linear forms in `I` and by the polynomials `g(z)`, `g ∈ J`, where `z_y` is `coordForm P y`.
The proof writes `f ∈ I` as `(f - bwd(fwd f)) + bwd(fwd f)`. The first term lies in the ideal
generated by the linear forms of `I^e`, since `bwd ∘ fwd` moves each coordinate by a linear form of
`I^e`, and the second lies in the image of `J^e`. Setting `S = 0` then gives the claim. -/
theorem eq_span_linear_sup (P : GrMaps (Sum.elim wσ wS) (Sum.elim wY wF)
    (I.map (rename Sum.inl)) (J.map (rename Sum.inl)))
    (hL : ∀ x, Sum.elim wσ wS x TBasis.deg = 1) :
    I = Ideal.span {ℓ | ℓ ∈ I ∧ ℓ.IsHomogeneous 1} ⊔ J.map (aeval (coordForm P)) := by
  refine le_antisymm (fun f hf => ?_) (sup_le ?_ ?_)
  · obtain ⟨f', hf'def⟩ : ∃ f' : MvPolynomial (σ ⊕ S) ℂ, f' = rename Sum.inl f := ⟨_, rfl⟩
    have hf' : f' ∈ I.map (rename Sum.inl) := hf'def ▸ Ideal.mem_map_of_mem _ hf
    let Q : Ideal (MvPolynomial (σ ⊕ S) ℂ) :=
      Ideal.span {ℓ | ℓ ∈ I.map (rename Sum.inl) ∧ ℓ.IsHomogeneous 1}
    have hχ : (Ideal.Quotient.mkₐ ℂ Q).comp (P.bwd.comp P.fwd) = Ideal.Quotient.mkₐ ℂ Q := by
      apply MvPolynomial.algHom_ext
      intro v
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq]
      apply Ideal.subset_span
      refine ⟨P.bwd_fwd (X v), ?_⟩
      have h1 := StairTC.isWeightedHomogeneous_algHom P.bwd P.bwd_hom (P.fwd_hom v)
      have h2 := isWeightedHomogeneous_X ℂ (Sum.elim wσ wS) v
      exact (isHomogeneous_one_of_isWeightedHomogeneous hL h1 (hL v)).sub
        (isHomogeneous_one_of_isWeightedHomogeneous hL h2 (hL v))
    have hQ : f' - P.bwd (P.fwd f') ∈ Q := by
      have := AlgHom.congr_fun hχ f'
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
      exact Ideal.Quotient.eq.mp this.symm
    -- the first term
    have h1 : evalFree0 (f' - P.bwd (P.fwd f')) ∈
        Ideal.span {ℓ | ℓ ∈ I ∧ ℓ.IsHomogeneous 1} := by
      have hle : Q ≤ (Ideal.span {ℓ | ℓ ∈ I ∧ ℓ.IsHomogeneous 1}).comap
          (evalFree0 : MvPolynomial (σ ⊕ S) ℂ →ₐ[ℂ] _) := by
        rw [Ideal.span_le]
        rintro ℓ ⟨hℓ, hℓ1⟩
        exact Ideal.subset_span ⟨evalFree0_mem hℓ, isHomogeneous_evalFree0 hℓ1⟩
      exact hle hQ
    -- the second term
    have h2 : evalFree0 (P.bwd (P.fwd f')) ∈ J.map (aeval (coordForm P)) := by
      have hfw := P.fwd_mem _ hf'
      have hle : J.map (rename (Sum.inl : Y → Y ⊕ F)) ≤ (J.map (aeval (coordForm P))).comap
          ((evalFree0 : MvPolynomial (σ ⊕ S) ℂ →ₐ[ℂ] _).comp P.bwd) := by
        rw [Ideal.map_le_iff_le_comap]
        intro g hg
        rw [Ideal.mem_comap, Ideal.mem_comap]
        have : ((evalFree0 : MvPolynomial (σ ⊕ S) ℂ →ₐ[ℂ] _).comp P.bwd)
            (rename Sum.inl g) = aeval (coordForm P) g := by
          rw [aeval_coordForm]; rfl
        erw [this]
        exact Ideal.mem_map_of_mem _ hg
      exact hle hfw
    have hm := Ideal.add_mem _ (Ideal.mem_sup_left (T := J.map (aeval (coordForm P))) h1)
      (Ideal.mem_sup_right (S := Ideal.span {ℓ | ℓ ∈ I ∧ ℓ.IsHomogeneous 1}) h2)
    rw [← map_add, sub_add_cancel, hf'def] at hm
    have e := AlgHom.congr_fun (evalFree0_comp_rename (σ := σ) (S := S)) f
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at e
    rwa [e] at hm
  · rw [Ideal.span_le]
    exact fun ℓ hℓ => hℓ.1
  · rw [Ideal.map_le_iff_le_comap]
    intro g hg
    have : aeval (coordForm P) g = evalFree0 (P.bwd (rename Sum.inl g)) := by
      rw [aeval_coordForm]; rfl
    rw [Ideal.mem_comap]
    erw [this]
    exact evalFree0_mem (P.bwd_mem _ (Ideal.mem_map_of_mem _ hg))

omit [Fintype σ] [DecidableEq σ] [Fintype Y] [DecidableEq Y] [Fintype F] [DecidableEq F] in
/-- If no free coordinate appears in `bwd(y)`, then `bwd(y)` is the form of `y` on `σ`. -/
theorem rename_coordForm (P : GrMaps (Sum.elim wσ wS) (Sum.elim wY wF)
    (I.map (rename Sum.inl)) (J.map (rename Sum.inl)))
    (hL : ∀ x, Sum.elim wσ wS x TBasis.deg = 1) (hR : ∀ x, Sum.elim wY wF x TBasis.deg = 1)
    [Fintype σ] [DecidableEq σ] {y : Y} (hy : ∀ s, freeCoeff P s (Sum.inl y) = 0) :
    rename Sum.inl (coordForm P y) = P.bwd (X (Sum.inl y)) := by
  have h := eq_rename_inl_of_coeff_inr (P.bwd_X_isHomogeneous hL hR (Sum.inl y)) hy
  rw [coordForm, h, ← AlgHom.comp_apply (evalFree0 : MvPolynomial (σ ⊕ S) ℂ →ₐ[ℂ] _),
    evalFree0_comp_rename, AlgHom.id_apply]

/-- **The forms of the coordinates untouched by the free directions are independent modulo `I`.**
If `c` vanishes off the coordinates `y` with no free coordinate in `bwd(y)` and `∑ c_y z_y ∈ I`,
then `c = 0`. The image of `∑ c_y z_y` under `fwd` is `∑ c_y y`, a linear form in `J^e`. -/
theorem coordForm_linearIndependent (P : GrMaps (Sum.elim wσ wS) (Sum.elim wY wF)
    (I.map (rename Sum.inl)) (J.map (rename Sum.inl)))
    (hL : ∀ x, Sum.elim wσ wS x TBasis.deg = 1) (hR : ∀ x, Sum.elim wY wF x TBasis.deg = 1)
    (y₀ : Y) (hJ : ∀ g ∈ J, g.IsHomogeneous 1 → g = 0) (c : Y → ℂ)
    (hc : ∀ y, c y ≠ 0 → ∀ s, freeCoeff P s (Sum.inl y) = 0)
    (hmem : ∑ y, C (c y) * coordForm P y ∈ I) : c = 0 := by
  have hJe := noLinear_map_inl (β := F) y₀ J hJ
  have hterm : ∀ y, C (c y) * rename Sum.inl (coordForm P y) =
      C (c y) * P.bwd (X (Sum.inl y)) := by
    intro y
    by_cases h0 : c y = 0
    · simp [h0]
    · rw [rename_coordForm P hL hR (hc y h0)]
  have h1 : P.bwd (∑ y, C (c y) * X (Sum.inl y)) ∈ I.map (rename Sum.inl) := by
    have := Ideal.mem_map_of_mem (rename (Sum.inl : σ → σ ⊕ S)) hmem
    simp only [map_sum, map_mul, rename_C] at this
    simp only [map_sum, map_mul, algHom_C, algebraMap_eq]
    simpa only [hterm] using this
  have h2 := P.fwd_mem _ h1
  rw [← AlgHom.comp_apply, P.fwd_comp_bwd hR hJe, AlgHom.id_apply] at h2
  have h3 := hJe _ h2 (IsHomogeneous.sum _ _ _ fun y _ => isHomogeneous_C_mul_X _ _)
  funext y
  have := congrArg (coeff (Finsupp.single (Sum.inl y) 1)) h3
  simpa [coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff] using this

end Free

/-! ## New coordinates -/

section Coords

/-- The coefficient vector of the degree-one part of a polynomial. -/
def coeffVec [Fintype σ] (f : MvPolynomial σ ℂ) : σ → ℂ := fun v => coeff (Finsupp.single v 1) f

/-- `coeffVec` as a linear map. -/
def coeffVecₗ [Fintype σ] : MvPolynomial σ ℂ →ₗ[ℂ] (σ → ℂ) where
  toFun := coeffVec
  map_add' f g := by funext v; simp [coeffVec]
  map_smul' a f := by funext v; simp [coeffVec]

/-- The coefficient vector of a homogeneous polynomial is a weight vector of its weight. -/
theorem coeffVec_mem_wtPiece [Fintype σ] {w : σ → TBasis →₀ ℤ} {f : MvPolynomial σ ℂ}
    {γ : TBasis →₀ ℤ} (hf : IsWeightedHomogeneous w f γ) : coeffVec f ∈ WGA.wtPiece w γ := by
  intro v hv
  by_contra h
  apply hv
  have h2 := hf h
  simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using h2

theorem linForm_coeffVec [Fintype σ] [DecidableEq σ] {f : MvPolynomial σ ℂ}
    (hf : f.IsHomogeneous 1) : WtCoords.linForm (coeffVec f) = f :=
  WtCoords.linForm_coeff hf

/-- A vector in the span of the `e k` gives a linear form in the ideal generated by the linear
forms of the `e k`. -/
theorem linForm_mem_span [Fintype σ] {N : ℕ} (e : Fin N → σ → ℂ) {c : σ → ℂ}
    (hc : c ∈ Submodule.span ℂ (Set.range e)) :
    WtCoords.linForm c ∈ Ideal.span (Set.range fun k => WtCoords.linForm (e k)) := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact Ideal.subset_span ⟨k, rfl⟩
  | zero => simp [WtCoords.linForm]
  | add x y _ _ hx hy =>
    rw [← WtCoords.linFormₗ_apply, map_add]
    exact Ideal.add_mem _ hx hy
  | smul a x _ hx =>
    rw [← WtCoords.linFormₗ_apply, map_smul, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ hx

theorem univ_map_sumElim {α β M : Type*} [Fintype α] [Fintype β] (f : α → M) (g : β → M) :
    (Finset.univ : Finset (α ⊕ β)).val.map (Sum.elim f g) =
      (Finset.univ : Finset α).val.map f + (Finset.univ : Finset β).val.map g := by
  rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add,
    Multiset.map_map, Multiset.map_map]
  rfl

end Coords

section Split

variable {σ : Type} {S Y F : Type*} [Fintype σ] [DecidableEq σ] [Fintype S] [DecidableEq S]
  [Fintype Y] [DecidableEq Y] [Fintype F] [DecidableEq F]
  {wσ : σ → TBasis →₀ ℤ} {wS : S → TBasis →₀ ℤ} {wY : Y → TBasis →₀ ℤ} {wF : F → TBasis →₀ ℤ}
  {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial Y ℂ)}

/-- The map `fwd` sends linear forms to linear forms. -/
theorem fwd_isHomogeneous_one (P : GrMaps (Sum.elim wσ wS) (Sum.elim wY wF)
    (I.map (rename Sum.inl)) (J.map (rename Sum.inl)))
    (hL : ∀ x, Sum.elim wσ wS x TBasis.deg = 1) (hR : ∀ x, Sum.elim wY wF x TBasis.deg = 1)
    {ℓ : MvPolynomial (σ ⊕ S) ℂ} (hℓ : ℓ.IsHomogeneous 1) : (P.fwd ℓ).IsHomogeneous 1 := by
  rw [LinCone.eq_sum_of_isHomogeneous_one hℓ, map_sum]
  refine IsHomogeneous.sum _ _ _ fun v _ => ?_
  rw [map_mul, algHom_C, algebraMap_eq]
  have h := isHomogeneous_one_of_isWeightedHomogeneous hR (P.fwd_hom v) (hL v)
  simpa using (isHomogeneous_C (σ := Y ⊕ F) (coeff (Finsupp.single v 1) ℓ)).mul h

/-- A linear form of `I^e` involves no free coordinate and is renamed from a linear form of `I`,
when `J^e` contains no nonzero linear form. -/
theorem linear_mem_map_inl (P : GrMaps (Sum.elim wσ wS) (Sum.elim wY wF)
    (I.map (rename Sum.inl)) (J.map (rename Sum.inl)))
    (y₀ : Y) (hJ : ∀ g ∈ J, g.IsHomogeneous 1 → g = 0) {ℓ : MvPolynomial (σ ⊕ S) ℂ}
    (hℓ : ℓ ∈ I.map (rename Sum.inl)) (hℓ1 : ℓ.IsHomogeneous 1) :
    ∃ ℓ' : MvPolynomial σ ℂ, ℓ' ∈ I ∧ ℓ'.IsHomogeneous 1 ∧ ℓ = rename Sum.inl ℓ' := by
  have hJe := noLinear_map_inl (β := F) y₀ J hJ
  have hne : (1 : MvPolynomial (σ ⊕ S) ℂ) ∉ I.map (rename Sum.inl) := by
    intro h1
    have h2 := P.fwd_mem _ h1
    rw [map_one] at h2
    have h3 := hJe _ (Ideal.mul_mem_left _ (X (Sum.inl y₀)) h2)
      (by rw [mul_one]; exact isHomogeneous_X ℂ _)
    have h4 := congrArg (coeff (Finsupp.single (Sum.inl y₀) 1)) h3
    rw [mul_one, coeff_X, coeff_zero, if_pos rfl] at h4
    exact one_ne_zero h4
  have h0 : ∀ s, coeff (Finsupp.single (Sum.inr s) 1) ℓ = 0 := by
    intro s
    by_contra hs
    have h1 := pderiv_inr_mem_map_inl I s hℓ
    rw [pderiv_of_isHomogeneous_one hℓ1] at h1
    apply hne
    have := Ideal.mul_mem_left _ (C (coeff (Finsupp.single (Sum.inr s) 1) ℓ)⁻¹) h1
    rwa [← C_mul, inv_mul_cancel₀ hs, C_1] at this
  refine ⟨_, ?_, IsHomogeneous.sum _ _ _ fun a _ => isHomogeneous_C_mul_X _ a,
    eq_rename_inl_of_coeff_inr hℓ1 h0⟩
  have := Ideal.mem_comap.mpr (eq_rename_inl_of_coeff_inr hℓ1 h0 ▸ hℓ)
  rwa [Window.comap_map_rename_inl] at this

/-- **The weights balance.** For a basis of weight vectors `e_k` of weights `L k` of the linear
forms of `I`, the weights of the coordinates of `σ ⊕ S` are those of `Y ⊕ F` together with the
`L k`. The images under `bwd` of the coordinates of `Y ⊕ F` and the linear forms of the `e_k` form
a basis of weight vectors of the linear forms on `σ ⊕ S` (`WtCoords.map_weights_eq`). -/
theorem weights_balance (P : GrMaps (Sum.elim wσ wS) (Sum.elim wY wF)
    (I.map (rename Sum.inl)) (J.map (rename Sum.inl)))
    (hL : ∀ x, Sum.elim wσ wS x TBasis.deg = 1) (hR : ∀ x, Sum.elim wY wF x TBasis.deg = 1)
    (y₀ : Y) (hJ : ∀ g ∈ J, g.IsHomogeneous 1 → g = 0) {N : ℕ} (e : Fin N → σ → ℂ)
    (L : Fin N → TBasis →₀ ℤ) (heI : ∀ k, WtCoords.linForm (e k) ∈ I)
    (heL : ∀ k, e k ∈ WGA.wtPiece wσ (L k)) (heli : LinearIndependent ℂ e)
    (hespan : ∀ c : σ → ℂ, WtCoords.linForm c ∈ I → c ∈ Submodule.span ℂ (Set.range e)) :
    Finset.univ.val.map wσ + Finset.univ.val.map wS =
      Finset.univ.val.map wY + Finset.univ.val.map wF + Finset.univ.val.map L := by
  have hJe := noLinear_map_inl (β := F) y₀ J hJ
  let p : (Y ⊕ F) ⊕ Fin N → MvPolynomial (σ ⊕ S) ℂ :=
    Sum.elim (fun x => P.bwd (X x)) fun k => rename Sum.inl (WtCoords.linForm (e k))
  have hp1 : ∀ c, (p c).IsHomogeneous 1 := by
    rintro (x | k)
    · exact P.bwd_X_isHomogeneous hL hR x
    · have h := (WtCoords.linForm_isHomogeneous (e k)).rename_isHomogeneous
        (f := (Sum.inl : σ → σ ⊕ S))
      exact h
  let B : (Y ⊕ F) ⊕ Fin N → σ ⊕ S → ℂ := fun c => coeffVec (p c)
  have hBp : ∀ c, WtCoords.linForm (B c) = p c := fun c => linForm_coeffVec (hp1 c)
  have hlinI : ∀ g : Fin N → ℂ, WtCoords.linForm (∑ k, g k • e k) ∈ I := fun g => by
    rw [← WtCoords.linFormₗ_apply, map_sum]
    exact Ideal.sum_mem _ fun k _ => by
      rw [map_smul, smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ (heI k)
  -- linear independence
  have hBli : LinearIndependent ℂ B := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 := congrArg WtCoords.linFormₗ hg
    rw [map_sum, map_zero, Fintype.sum_sum_type] at h1
    simp only [map_smul, WtCoords.linFormₗ_apply, hBp, p, Sum.elim_inl, Sum.elim_inr] at h1
    have hE : ∑ k, g (Sum.inr k) • rename (Sum.inl : σ → σ ⊕ S) (WtCoords.linForm (e k)) =
        rename Sum.inl (WtCoords.linForm (∑ k, g (Sum.inr k) • e k)) := by
      rw [← WtCoords.linFormₗ_apply, map_sum, map_sum]
      simp only [map_smul, WtCoords.linFormₗ_apply]
    have hY : ∑ x, g (Sum.inl x) • P.bwd (X x) = P.bwd (∑ x, C (g (Sum.inl x)) * X x) := by
      simp only [map_sum, map_mul, algHom_C, algebraMap_eq, smul_eq_C_mul]
    rw [hE, hY] at h1
    have hfw : ∑ x, C (g (Sum.inl x)) * X x = -P.fwd (rename Sum.inl
        (WtCoords.linForm (∑ k, g (Sum.inr k) • e k))) := by
      have h2 := congrArg P.fwd h1
      rw [map_add, map_zero, ← AlgHom.comp_apply P.fwd P.bwd, P.fwd_comp_bwd hR hJe,
        AlgHom.id_apply] at h2
      exact eq_neg_of_add_eq_zero_left h2
    have hz : P.fwd (rename Sum.inl (WtCoords.linForm (∑ k, g (Sum.inr k) • e k))) = 0 :=
      hJe _ (P.fwd_mem _ (Ideal.mem_map_of_mem _ (hlinI _)))
        (fwd_isHomogeneous_one P hL hR
          ((WtCoords.linForm_isHomogeneous _).rename_isHomogeneous))
    rw [hz, neg_zero] at hfw
    have hgl : ∀ x, g (Sum.inl x) = 0 := fun x => by
      have h5 := congrArg (coeff (Finsupp.single x 1)) hfw
      rw [show (∑ x, C (g (Sum.inl x)) * X x : MvPolynomial (Y ⊕ F) ℂ) =
        WtCoords.linForm (fun x => g (Sum.inl x)) from rfl, WtCoords.coeff_linForm,
        coeff_zero] at h5
      exact h5
    have hgr : ∀ k, g (Sum.inr k) = 0 := by
      have h3 : rename (Sum.inl : σ → σ ⊕ S) (WtCoords.linForm (∑ k, g (Sum.inr k) • e k)) = 0 := by
        rw [← hY, Finset.sum_eq_zero (fun x _ => by rw [hgl x, zero_smul]), zero_add] at h1
        exact h1
      have h4 : ∑ k, g (Sum.inr k) • e k = 0 := WtCoords.linForm_injective (by
        rw [rename_injective _ Sum.inl_injective (h3.trans (map_zero _).symm)]
        simp [WtCoords.linForm])
      exact (Fintype.linearIndependent_iff.mp heli) _ h4
    rintro (x | k)
    · exact hgl x
    · exact hgr k
  -- spanning
  have hBsp : ⊤ ≤ Submodule.span ℂ (Set.range B) := by
    have hmem : ∀ q : MvPolynomial (σ ⊕ S) ℂ, q.IsHomogeneous 1 →
        (∃ c : (Y ⊕ F) ⊕ Fin N → ℂ, q = ∑ c', c c' • p c') → coeffVec q ∈
          Submodule.span ℂ (Set.range B) := by
      rintro q - ⟨c, rfl⟩
      change coeffVecₗ _ ∈ _
      rw [map_sum]
      exact Submodule.sum_mem _ fun c' _ => by
        rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c', rfl⟩)
    intro x _
    have hx : x = ∑ v, x v • coeffVec (X v : MvPolynomial (σ ⊕ S) ℂ) := by
      funext u
      simp [coeffVec, coeff_X', Finset.sum_apply, Finsupp.single_eq_single_iff]
    rw [hx]
    refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ ?_
    -- `X v = bwd (fwd X v) - ℓ` with `ℓ` a linear form of `I^e`
    have hℓ := P.bwd_fwd (X v)
    have hℓ1 : (P.bwd (P.fwd (X v)) - X v).IsHomogeneous 1 :=
      (isHomogeneous_one_of_isWeightedHomogeneous hL
        (StairTC.isWeightedHomogeneous_algHom P.bwd P.bwd_hom (P.fwd_hom v)) (hL v)).sub
        (isHomogeneous_X ℂ v)
    obtain ⟨ℓ', hℓ'I, hℓ'1, hℓ'⟩ := linear_mem_map_inl P y₀ hJ hℓ hℓ1
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
      (hespan (coeffVec ℓ') (by rw [linForm_coeffVec hℓ'1]; exact hℓ'I))
    have hfw1 := fwd_isHomogeneous_one P hL hR (isHomogeneous_X ℂ v)
    apply hmem _ (isHomogeneous_X ℂ v)
    refine ⟨Sum.elim (fun x => coeff (Finsupp.single x 1) (P.fwd (X v))) fun k => -d k, ?_⟩
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, p, neg_smul, Finset.sum_neg_distrib]
    have e1 : ∑ x, coeff (Finsupp.single x 1) (P.fwd (X v)) • P.bwd (X x) =
        P.bwd (P.fwd (X v)) := by
      conv_rhs => rw [LinCone.eq_sum_of_isHomogeneous_one hfw1]
      simp only [map_sum, map_mul, algHom_C, algebraMap_eq, smul_eq_C_mul]
    have e2 : ∑ k, d k • rename (Sum.inl : σ → σ ⊕ S) (WtCoords.linForm (e k)) =
        P.bwd (P.fwd (X v)) - X v := by
      rw [hℓ', ← linForm_coeffVec hℓ'1, ← hd, ← WtCoords.linFormₗ_apply, map_sum, map_sum]
      simp only [map_smul, WtCoords.linFormₗ_apply]
    rw [e1, e2]
    ring
  let bB := Module.Basis.mk hBli hBsp
  have hBw : ∀ c, bB c ∈ WGA.wtPiece (Sum.elim wσ wS) (Sum.elim (Sum.elim wY wF) L c) := by
    intro c
    rw [Module.Basis.mk_apply]
    rcases c with x | k
    · exact coeffVec_mem_wtPiece (P.bwd_hom x)
    · exact coeffVec_mem_wtPiece (GrMaps.isWeightedHomogeneous_rename_inl wS
        (WtCoords.isWeightedHomogeneous_linForm (heL k)))
  have h := WtCoords.map_weights_eq bB hBw
  rw [univ_map_sumElim, univ_map_sumElim, univ_map_sumElim] at h
  exact h.symm

open Classical in
/-- **The forms of the untouched coordinates are independent modulo `I`**, indexed by the
coordinates `y` of `Y` with no free coordinate in `bwd(y)`. -/
theorem coordForm_linearIndependent_sub (P : GrMaps (Sum.elim wσ wS) (Sum.elim wY wF)
    (I.map (rename Sum.inl)) (J.map (rename Sum.inl)))
    (hL : ∀ x, Sum.elim wσ wS x TBasis.deg = 1) (hR : ∀ x, Sum.elim wY wF x TBasis.deg = 1)
    (y₀ : Y) (hJ : ∀ g ∈ J, g.IsHomogeneous 1 → g = 0)
    (c : {y : Y // ∀ s, freeCoeff P s (Sum.inl y) = 0} → ℂ)
    (hmem : ∑ y, c y • coordForm P y.1 ∈ I) : c = 0 := by
  let p : Y → Prop := fun y => ∀ s, freeCoeff P s (Sum.inl y) = 0
  let c' : Y → ℂ := fun y => if h : p y then c ⟨y, h⟩ else 0
  have hc' : ∀ y, c' y ≠ 0 → ∀ s, freeCoeff P s (Sum.inl y) = 0 := by
    intro y hy
    by_contra h
    exact hy (dif_neg h)
  have hsum : ∑ y, C (c' y) * coordForm P y = ∑ y, c y • coordForm P y.1 := by
    rw [← Fintype.sum_subtype_add_sum_subtype p]
    have h2 : ∑ y : {y // ¬ p y}, C (c' y) * coordForm P y = 0 :=
      Finset.sum_eq_zero fun y _ => by simp [c', dif_neg y.2]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [c', dif_pos y.2, smul_eq_C_mul]
  have h := coordForm_linearIndependent P hL hR y₀ hJ c' hc' (hsum ▸ hmem)
  funext y
  have := congrFun h y.1
  rw [Pi.zero_apply] at this
  show c y = 0
  have e : c' y.1 = c y := dif_pos (show p y.1 from y.2)
  rw [← e]
  exact this

open Classical in
/-- **New coordinates for `I`.** Suppose that `J` is extended from the coordinates `Y₀` of `Y`
with no free coordinate in their images under `bwd`. Then there is a basis `b` of weight vectors
of the linear forms on `σ` consisting of the forms `z_y`, `y ∈ Y₀` (weights `wY y`), of
coordinate vectors `v ∈ W`, and of a basis `e_k` (weights `L k`) of the linear forms of `I`. In
the coordinates of `b`, `I` is generated by `J₀ = J ∩ ℂ[Y₀]` in the variables of the `z_y` and by
the variables of the `e_k`. The weights of the `e_k` balance the weights of the free coordinates
(`weights_balance`). -/
theorem exists_split_coords (P : GrMaps (Sum.elim wσ wS) (Sum.elim wY wF)
    (I.map (rename Sum.inl)) (J.map (rename Sum.inl)))
    (hL : ∀ x, Sum.elim wσ wS x TBasis.deg = 1) (hR : ∀ x, Sum.elim wY wF x TBasis.deg = 1)
    (hI : IsHomogeneousIdeal wσ I) (y₀ : Y) (hJ : ∀ g ∈ J, g.IsHomogeneous 1 → g = 0)
    (hJ0 : J = (J.comap (rename (Subtype.val :
      {y : Y // ∀ s, freeCoeff P s (Sum.inl y) = 0} → Y))).map (rename Subtype.val)) :
    ∃ (N : ℕ) (L : Fin N → TBasis →₀ ℤ) (W : Finset σ)
      (b : Module.Basis (({y : Y // ∀ s, freeCoeff P s (Sum.inl y) = 0} ⊕ W) ⊕ Fin N) ℂ
        (σ → ℂ)),
      (∀ c, b c ∈ WGA.wtPiece wσ (Sum.elim (Sum.elim (fun y => wY y.1) fun v => wσ v.1) L c)) ∧
      I.map (WtCoords.basisAlgEquiv b).symm.toAlgHom =
        ((J.comap (rename Subtype.val)).map (rename Sum.inl)).map (rename Sum.inl) ⊔
          Ideal.span (Set.range fun k => X (Sum.inr k)) ∧
      Finset.univ.val.map wσ + Finset.univ.val.map wS =
        Finset.univ.val.map wY + Finset.univ.val.map wF + Finset.univ.val.map L := by
  obtain ⟨N, e, L, heI, heL, heli, hespan⟩ := WtCoords.exists_linear_wtBasis wσ I hI
  have hform : ∀ y, (coordForm P y).IsHomogeneous 1 := fun y =>
    isHomogeneous_evalFree0 (P.bwd_X_isHomogeneous hL hR (Sum.inl y))
  let z : {y : Y // ∀ s, freeCoeff P s (Sum.inl y) = 0} → σ → ℂ :=
    fun y => coeffVec (coordForm P y.1)
  have hzlin : ∀ y, WtCoords.linForm (z y) = coordForm P y.1 := fun y =>
    linForm_coeffVec (hform y.1)
  have hzw : ∀ y, z y ∈ WGA.wtPiece wσ (wY y.1) := fun y =>
    coeffVec_mem_wtPiece (coordForm_isWeightedHomogeneous P y.1)
  let u := Sum.elim e z
  have hu : LinearIndependent ℂ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 := congrArg WtCoords.linFormₗ hg
    rw [map_sum, map_zero, Fintype.sum_sum_type] at h1
    simp only [map_smul, WtCoords.linFormₗ_apply, u, Sum.elim_inl, Sum.elim_inr, hzlin] at h1
    have hmem : ∑ y, g (Sum.inr y) • coordForm P y.1 ∈ I := by
      rw [eq_neg_of_add_eq_zero_right h1, Ideal.neg_mem_iff]
      exact Ideal.sum_mem _ fun k _ => by
        rw [smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ (heI k)
    have hgr := coordForm_linearIndependent_sub P hL hR y₀ hJ _ hmem
    have hgl : ∀ k, g (Sum.inl k) = 0 := by
      rw [Fintype.sum_sum_type] at hg
      have h2 : ∑ y, g (Sum.inr y) • u (Sum.inr y) = 0 :=
        Finset.sum_eq_zero fun y _ => by rw [congrFun hgr y, Pi.zero_apply, zero_smul]
      rw [h2, add_zero] at hg
      exact (Fintype.linearIndependent_iff.mp heli) _ hg
    rintro (k | y)
    · exact hgl k
    · exact congrFun hgr y
  obtain ⟨W, b₀, hbu, hbW⟩ := WtCoords.exists_basis_extend u hu
  let eqv : (Fin N ⊕ {y : Y // ∀ s, freeCoeff P s (Sum.inl y) = 0}) ⊕ W ≃
      ({y : Y // ∀ s, freeCoeff P s (Sum.inl y) = 0} ⊕ W) ⊕ Fin N :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumComm _ _)
  let b := b₀.reindex eqv
  have hbk : ∀ k, b (Sum.inr k) = e k := fun k => by
    rw [Module.Basis.reindex_apply]; exact hbu (Sum.inl k)
  have hby : ∀ y, b (Sum.inl (Sum.inl y)) = z y := fun y => by
    rw [Module.Basis.reindex_apply]; exact hbu (Sum.inr y)
  have hbv : ∀ v : W, b (Sum.inl (Sum.inr v)) = Pi.single (v : σ) 1 := fun v => by
    rw [Module.Basis.reindex_apply]; exact hbW v
  refine ⟨N, L, W, b, ?_, ?_, weights_balance P hL hR y₀ hJ e L heI heL heli hespan⟩
  · rintro ((y | v) | k)
    · rw [hby]; exact hzw y
    · rw [hbv]
      intro x hx
      have hxv : x ≠ v.1 := fun h => hx (by rw [h]; rfl)
      simp [hxv]
    · rw [hbk]; exact heL k
  · set θ := WtCoords.basisAlgEquiv b
    have hθk : ∀ k, θ.symm (WtCoords.linForm (e k)) = X (Sum.inr k) := fun k => by
      rw [← hbk k, ← WtCoords.basisAlgEquiv_X, AlgEquiv.symm_apply_apply]
    have hθy : ∀ y, θ.symm (coordForm P y.1) = X (Sum.inl (Sum.inl y)) := fun y => by
      rw [← hzlin y, ← hby y, ← WtCoords.basisAlgEquiv_X, AlgEquiv.symm_apply_apply]
    have hspan : Ideal.span {ℓ | ℓ ∈ I ∧ ℓ.IsHomogeneous 1} =
        Ideal.span (Set.range fun k => WtCoords.linForm (e k)) := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro ℓ ⟨hℓ, hℓ1⟩
        rw [← linForm_coeffVec hℓ1]
        exact linForm_mem_span e (hespan _ (by rw [linForm_coeffVec hℓ1]; exact hℓ))
      · rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        exact Ideal.subset_span ⟨heI k, WtCoords.linForm_isHomogeneous _⟩
    have hJmap : J.map (aeval (coordForm P)) =
        (J.comap (rename Subtype.val)).map
          (aeval fun y : {y : Y // ∀ s, freeCoeff P s (Sum.inl y) = 0} => coordForm P y.1) := by
      refine (congrArg (Ideal.map (aeval (coordForm P))) hJ0).trans ?_
      rw [Ideal.map_mapₐ]
      congr 1
      exact MvPolynomial.algHom_ext fun y => by simp
    rw [congrArg (Ideal.map θ.symm.toAlgHom) (eq_span_linear_sup P hL), hspan, hJmap,
      Ideal.map_sup, Ideal.map_span, Ideal.map_mapₐ, Ideal.map_mapₐ, sup_comm]
    congr 1
    · congr 1
      exact MvPolynomial.algHom_ext fun y => by
        rw [AlgHom.comp_apply, aeval_X, AlgHom.comp_apply, rename_X, rename_X]
        exact hθy y
    · congr 1
      ext q
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, (hθk k).symm⟩
      · rintro ⟨k, rfl⟩
        exact ⟨_, ⟨k, rfl⟩, hθk k⟩

end Split

/-- **Splitting off the variables in which an ideal is translation invariant** (open in Lean;
`notes/inprogress/equivariant_core/progress.md`). If the partial derivatives in the variables
outside `p` map an ideal `J` of `ℂ[Y]` into itself, then `J` is generated by its elements in the
variables of `p`. The expected proof uses the Taylor formula
`g(x, 0) = ∑_β (-y)^β / β! · ∂_y^β g(x, y)` in characteristic zero: it shows that `J` contains the
coefficients `f_α ∈ ℂ[x]` of `f = ∑_α y^α f_α ∈ J`. -/
def PderivSplitting : Prop :=
  ∀ (Y : Type) (p : Y → Prop) (J : Ideal (MvPolynomial Y ℂ)),
    (∀ y, ¬ p y → ∀ f ∈ J, pderiv y f ∈ J) →
      J = (J.comap (rename (Subtype.val : {y // p y} → Y))).map (rename Subtype.val)

/-- **`PderivSplitting` holds.** Order the variables as `{y // p y} ⊕ {y // ¬ p y}`
(`Equiv.sumCompl`) and apply `Lineality.eq_map_comap_of_pderiv_mem` to the renamed ideal; the
derivatives commute with the renaming (`MvPolynomial.pderiv_rename`). -/
theorem pderivSplitting : PderivSplitting := by
  intro Y p J hJ
  classical
  set e := Equiv.sumCompl p
  set J' := J.comap (rename e)
  have hJ' : ∀ t, ∀ f ∈ J', pderiv (Sum.inr t) f ∈ J' := by
    intro t f hf
    rw [Ideal.mem_comap, ← pderiv_rename e.injective]
    exact hJ (e (Sum.inr t)) t.2 _ hf
  have hsplit := Lineality.eq_map_comap_of_pderiv_mem J' hJ'
  have hval : (rename (Subtype.val : {y // p y} → Y) : MvPolynomial _ ℂ →ₐ[ℂ] _) =
      (rename e).comp (rename Sum.inl) := by
    rw [rename_comp_rename]
    rfl
  have hJe : J = J'.map (rename e) :=
    (Ideal.map_comap_of_surjective _ (renameEquiv ℂ e).surjective J).symm
  have hcomap : J'.comap (rename Sum.inl) = J.comap (rename (Subtype.val : {y // p y} → Y)) := by
    rw [hval, ← Ideal.comap_comapₐ]
  calc J = J'.map (rename e) := hJe
    _ = ((J'.comap (rename Sum.inl)).map (rename Sum.inl)).map (rename e) := by
        rw [← hsplit]
    _ = (J.comap (rename Subtype.val)).map (rename Subtype.val) := by
        rw [Ideal.map_mapₐ, ← hval, hcomap]

end ConeCoords

end

end UnionCorr
