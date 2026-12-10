import StanleyConj.WindowTools

/-!
# The multidegree under a permutation of the coordinates that preserves the ideal

This file holds the tools for `S6Symmetry.lean`, for any set of coordinates `σ` with weights `w` in
`G →₀ ℤ` and any ideal `I`. The statements are elementary and no source is used.

* `hilb_eq_of_maps`: two mutually inverse algebra maps that preserve `I` and exchange the gradings
  `w₁`, `w₂` give `hilb w₁ I = hilb w₂ I`.
* `mdeg_twist`: let `e` be a permutation of the coordinates with `hilb (w ∘ e) I = hilb w I`, let
  `L` be a subgroup that contains the weights, and let `c` be a bijection of `G →₀ ℤ` that preserves
  `L` and its complement, with `c 0 = 0` and `c (γ - w m) = c γ - w (e m)` on `L`. If an injective
  algebra map `F` of `ℚ[G]` sends `lin γ` to `lin (c γ)` for `γ ∈ L`, then `F` fixes `mdeg w I`.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace S6

noncomputable section

variable {σ G : Type*} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
/-- Two mutually inverse algebra maps that preserve `I` and exchange the gradings `w₁`, `w₂` give
equal Hilbert functions. -/
theorem hilb_eq_of_maps (w₁ w₂ : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ))
    (Φ Ψ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ)
    (hΦ : ∀ v, IsWeightedHomogeneous w₂ (Φ (X v)) (w₁ v))
    (hΨ : ∀ v, IsWeightedHomogeneous w₁ (Ψ (X v)) (w₂ v))
    (hΦI : ∀ f ∈ I, Φ f ∈ I) (hΨI : ∀ f ∈ I, Ψ f ∈ I)
    (hΨΦ : ∀ f, Ψ (Φ f) = f) (hΦΨ : ∀ f, Φ (Ψ f) = f) :
    hilb w₁ I = hilb w₂ I := by
  funext γ
  unfold hilb
  refine (LinearEquiv.ofLinear (Window.ToolsAux.gradedMap w₁ w₂ I I Φ hΦ hΦI γ)
    (Window.ToolsAux.gradedMap w₂ w₁ I I Ψ hΨ hΨI γ) ?_ ?_).finrank_eq
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun g => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply,
      Window.ToolsAux.gradedMap_mk]
    congr 1
    exact Subtype.ext (hΦΨ g)
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun f => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply,
      Window.ToolsAux.gradedMap_mk]
    congr 1
    exact Subtype.ext (hΨΦ f)

omit [Fintype σ] [DecidableEq σ] in
/-- The Hilbert function vanishes at a degree that is the weight of no monomial. -/
theorem hilb_eq_zero (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) (γ : G →₀ ℤ)
    (h : ∀ d : σ →₀ ℕ, Finsupp.weight w d ≠ γ) : hilb w I γ = 0 := by
  unfold hilb
  have hz : ∀ a : gradedPiece w γ, a = 0 := by
    intro a
    apply Subtype.ext
    have ha : IsWeightedHomogeneous w a.1 γ := (mem_weightedHomogeneousSubmodule ℂ w γ a.1).1 a.2
    ext d
    by_contra hne
    exact h d (ha hne)
  have : Subsingleton (gradedPiece w γ) := ⟨fun a b => by rw [hz a, hz b]⟩
  have : Subsingleton (gradedPiece w γ ⧸ (I.restrictScalars ℂ).comap (gradedPiece w γ).subtype) :=
    Function.Surjective.subsingleton (Submodule.mkQ_surjective _)
  exact Module.finrank_zero_of_subsingleton

omit [Fintype σ] [DecidableEq σ] in
/-- Two gradings with the same monomials in the degrees `γ₁`, `γ₂` have the same graded piece. -/
theorem gradedPiece_eq (w₁ w₂ : σ → G →₀ ℤ) (γ₁ γ₂ : G →₀ ℤ)
    (h : ∀ d : σ →₀ ℕ, Finsupp.weight w₁ d = γ₁ ↔ Finsupp.weight w₂ d = γ₂) :
    gradedPiece w₁ γ₁ = gradedPiece w₂ γ₂ := by
  ext f
  rw [mem_weightedHomogeneousSubmodule, mem_weightedHomogeneousSubmodule]
  exact ⟨fun hf d hd => (h d).1 (hf hd), fun hf d hd => (h d).2 (hf hd)⟩

omit [Fintype σ] [DecidableEq σ] in
/-- If every weight `w m` lies in the subgroup `L`, then the weight of every monomial lies in
`L`. -/
theorem weight_mem (w : σ → G →₀ ℤ) (L : AddSubgroup (G →₀ ℤ)) (hw : ∀ m, w m ∈ L)
    (d : σ →₀ ℕ) : Finsupp.weight w d ∈ L := by
  rw [Finsupp.weight_apply]
  exact L.sum_mem fun m _ => L.nsmul_mem (hw m) _

omit [Fintype σ] [DecidableEq σ] in
/-- The weight for `w ∘ e` is the image under `c` of the weight for `w`. -/
theorem weight_twist (w : σ → G →₀ ℤ) (e : σ ≃ σ) (L : AddSubgroup (G →₀ ℤ))
    (hw : ∀ m, w m ∈ L) (c : (G →₀ ℤ) → (G →₀ ℤ)) (hc0 : c 0 = 0)
    (hcw : ∀ γ ∈ L, ∀ m, c (γ - w m) = c γ - w (e m)) (d : σ →₀ ℕ) :
    Finsupp.weight (fun m => w (e m)) d = c (Finsupp.weight w d) := by
  have hadd : ∀ γ ∈ L, ∀ m, c (γ + w m) = c γ + w (e m) := by
    intro γ hγ m
    have h := hcw (γ + w m) (L.add_mem hγ (hw m)) m
    rw [add_sub_cancel_right] at h
    rw [h, sub_add_cancel]
  have key : ∀ d : σ →₀ ℕ, ∀ γ ∈ L,
      c (γ + Finsupp.weight w d) = c γ + Finsupp.weight (fun m => w (e m)) d := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero =>
      intro γ _
      simp
    | add d₁ d₂ h₁ h₂ =>
      intro γ hγ
      rw [map_add, map_add, ← add_assoc, h₂ _ (L.add_mem hγ (weight_mem w L hw d₁)), h₁ γ hγ,
        add_assoc]
    | single m n =>
      intro γ hγ
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : Finsupp.weight w (Finsupp.single m n) ∈ L := weight_mem w L hw _
        rw [Finsupp.single_add, map_add, map_add, ← add_assoc, ← add_assoc, ← ih]
        have h2 : Finsupp.weight w (Finsupp.single m 1) = w m := by
          simp [Finsupp.weight_apply]
        have h3 : Finsupp.weight (fun m => w (e m)) (Finsupp.single m 1) = w (e m) := by
          simp [Finsupp.weight_apply]
        rw [h2, h3]
        exact hadd _ (L.add_mem hγ h1) m
  have h := key d 0 L.zero_mem
  rw [zero_add, hc0, zero_add] at h
  exact h.symm

/-- **The multidegree under a permutation of the coordinates that preserves the Hilbert
function.** Let `e` be a permutation of the coordinates with `hilb (w ∘ e) I = hilb w I`, let `L`
be a subgroup that contains every weight `w m`, and let `c` be a bijection of `G →₀ ℤ` with
`c γ ∈ L ↔ γ ∈ L`, `c 0 = 0` and `c (γ - w m) = c γ - w (e m)` for `γ ∈ L`. If an injective
algebra map `F` of `ℚ[G]` sends `lin γ` to `lin (c γ)` for every `γ ∈ L`, then
`F (mdeg w I) = mdeg w I`. -/
theorem mdeg_twist (w : σ → G →₀ ℤ) (e : σ ≃ σ) (I : Ideal (MvPolynomial σ ℂ))
    (hh : hilb (fun m => w (e m)) I = hilb w I)
    (L : AddSubgroup (G →₀ ℤ)) (hw : ∀ m, w m ∈ L)
    (c : (G →₀ ℤ) → (G →₀ ℤ)) (hc : Function.Bijective c) (hcL : ∀ γ, c γ ∈ L ↔ γ ∈ L)
    (hc0 : c 0 = 0) (hcw : ∀ γ ∈ L, ∀ m, c (γ - w m) = c γ - w (e m))
    (F : MvPolynomial G ℚ →ₐ[ℚ] MvPolynomial G ℚ) (hF : Function.Injective F)
    (hFl : ∀ γ ∈ L, F (lin γ) = lin (c γ)) :
    F (mdeg w I) = mdeg w I := by
  classical
  -- the Hilbert function is `c`-invariant on `L` and vanishes outside `L`
  have hL0 : ∀ γ ∉ L, hilb w I γ = 0 := fun γ hγ =>
    hilb_eq_zero w I γ fun d hd => hγ (hd ▸ weight_mem w L hw d)
  have hinv : ∀ γ ∈ L, hilb w I (c γ) = hilb w I γ := by
    intro γ _
    rw [← congrFun hh (c γ)]
    unfold hilb
    refine StairTC.finrank_quot_comap_congr (gradedPiece_eq _ _ _ _ fun d => ?_) _
    rw [weight_twist w e L hw c hc0 hcw d]
    exact hc.1.eq_iff
  -- `c (γ - ∑_T w) = c γ - ∑_T w ∘ e`
  have hsum : ∀ T : Finset σ, ∀ γ ∈ L,
      c (γ - ∑ m ∈ T, w m) = c γ - ∑ m ∈ T, w (e m) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro γ _
      simp
    | insert _ _ ha ih =>
      intro γ hγ
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← sub_sub, ih _ (L.sub_mem hγ (hw _)),
        hcw γ hγ, sub_sub]
  -- the `K`-polynomial is `c`-invariant on `L` and vanishes outside `L`
  have hk0 : ∀ γ ∉ L, kPoly w I γ = 0 := by
    intro γ hγ
    unfold kPoly
    refine Finset.sum_eq_zero fun T _ => ?_
    rw [hL0, Nat.cast_zero, mul_zero]
    intro h
    apply hγ
    have := L.add_mem h (L.sum_mem fun m (_ : m ∈ T) => hw m)
    rwa [sub_add_cancel] at this
  have hkinv : ∀ γ ∈ L, kPoly w I (c γ) = kPoly w I γ := by
    intro γ hγ
    unfold kPoly
    rw [Finset.powerset_univ]
    refine (Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun T => ?_).symm
    have hTL : γ - ∑ m ∈ T, w m ∈ L := L.sub_mem hγ (L.sum_mem fun m _ => hw m)
    rw [Equiv.finsetCongr_apply, Finset.card_map, Finset.sum_map, Equiv.coe_toEmbedding,
      ← hsum T γ hγ, hinv _ hTL]
  -- the moments
  have hmom : ∀ k, F (kMoment w I k) = kMoment w I k := by
    intro k
    unfold kMoment
    have h1 := AddMonoidHom.map_finsum_of_injective (F : MvPolynomial G ℚ →+ MvPolynomial G ℚ) hF
      (fun γ => (kPoly w I γ : ℚ) • lin γ ^ k)
    refine h1.trans ?_
    refine finsum_eq_of_bijective c hc fun γ => ?_
    by_cases hγ : γ ∈ L
    · show F ((kPoly w I γ : ℚ) • lin γ ^ k) = _
      rw [map_smul, map_pow, hFl γ hγ, hkinv γ hγ]
    · show F ((kPoly w I γ : ℚ) • lin γ ^ k) = _
      rw [hk0 γ hγ, hk0 (c γ) (fun h => hγ ((hcL γ).1 h))]
      simp
  unfold mdeg
  split_ifs with h
  · rw [map_smul, hmom]
  · exact map_zero F

end

end S6

end UnionCorr
