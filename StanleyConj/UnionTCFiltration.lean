import StanleyConj.GenTangentConeDefs

/-!
# The Hilbert function of a tangent cone from the truncations `ℂ[z]/(I + 𝔪^k)`

For an ideal `I` of `ℂ[z]` homogeneous for torus weights `w` (no positivity), the tangent cone
ideal `tangentConeIdeal I` (the span of the forms of lowest degree) is homogeneous for the weights
refined by the total degree, and its Hilbert function in torus degree `γ` and total degree `k` is
`dim (ℂ[z]/(I + 𝔪^{k+1}))_γ - dim (ℂ[z]/(I + 𝔪^k))_γ`. Here `𝔪` is the ideal of the origin and
`degGe k` is the ideal `𝔪^k` of the polynomials with no monomial of total degree below `k`. The
file is used by `GenTangentCone.lean`, `SmoothLagLocal.lean` and `UnionStaircaseTC.lean`. It is
elementary and uses no external source.

* `mem_degGe_iff`: `f ∈ degGe k` iff the components of `f` of degree `< k` vanish.
* `mem_tangentConeIdeal_iff`: `f ∈ tangentConeIdeal I` iff for every `k` the degree-`k` component
  of `f` is the degree-`k` component of an element of `I ∩ degGe k`. No homogeneity is needed.
* `isHomogeneousIdeal_tangentConeIdeal`: homogeneity for `refineW d w`.
* `hilb_tangentCone_add_truncDim`: the formula above, as a sum.
* `hilb_refineW_eq_zero`: the Hilbert function vanishes in negative total degree.
* `truncDim_zero`: `truncDim w I γ 0 = 0`.
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

namespace StairTC

variable {σ G : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq G]

/-! ## The ideals `degGe k` -/

omit [Fintype σ] [DecidableEq σ] in
/-- `f ∈ degGe k` iff the coefficients of `f` at monomials of degree `< k` vanish. -/
theorem mem_degGe_iff_coeff (k : ℕ) (f : MvPolynomial σ ℂ) :
    f ∈ (degGe k : Ideal (MvPolynomial σ ℂ)) ↔ ∀ e : σ →₀ ℕ, e.degree < k → coeff e f = 0 := by
  show (∀ e ∈ f.support, k ≤ e.degree) ↔ _
  constructor
  · intro h e he
    by_contra hne
    exact absurd (h e (mem_support_iff.mpr hne)) (not_le.mpr he)
  · intro h e he
    by_contra hlt
    exact mem_support_iff.mp he (h e (not_le.mp hlt))

/-- `f ∈ degGe k` exactly when the homogeneous components of `f` of total degree `j < k`
vanish. -/
theorem mem_degGe_iff (k : ℕ) (f : MvPolynomial σ ℂ) :
    f ∈ (degGe k : Ideal (MvPolynomial σ ℂ)) ↔ ∀ j < k, homogeneousComponent j f = 0 := by
  rw [mem_degGe_iff_coeff]
  constructor
  · intro h j hj
    ext e
    rw [coeff_homogeneousComponent, coeff_zero]
    split_ifs with he
    · exact h e (he ▸ hj)
    · rfl
  · intro h e he
    have := congrArg (coeff e) (h _ he)
    rwa [coeff_homogeneousComponent, if_pos rfl, coeff_zero] at this

omit [Fintype σ] [DecidableEq σ] in
/-- For `j ≤ k`, `degGe k ⊆ degGe j`: a polynomial whose monomials all have total degree at least
`k` has them of total degree at least `j`. -/
theorem degGe_mono {j k : ℕ} (h : j ≤ k) :
    (degGe k : Ideal (MvPolynomial σ ℂ)) ≤ degGe j :=
  fun _ hf e he => le_trans h (hf e he)

omit [Fintype σ] [DecidableEq σ] in
/-- The monomials of a polynomial homogeneous of degree `k` have total degree `k`. -/
theorem degree_eq_of_isHomogeneous {k : ℕ} {f : MvPolynomial σ ℂ} (hf : f.IsHomogeneous k)
    {e : σ →₀ ℕ} (he : coeff e f ≠ 0) : e.degree = k := by
  rw [Finsupp.degree_eq_weight_one]; exact hf he

omit [Fintype σ] [DecidableEq σ] in
/-- A polynomial homogeneous of degree `k` lies in `degGe k`. -/
theorem mem_degGe_of_isHomogeneous {k : ℕ} {f : MvPolynomial σ ℂ} (hf : f.IsHomogeneous k) :
    f ∈ (degGe k : Ideal (MvPolynomial σ ℂ)) :=
  fun _ he => le_of_eq (degree_eq_of_isHomogeneous hf (mem_support_iff.mp he)).symm

omit [Fintype σ] [DecidableEq σ] in
/-- Removing its degree-`k` component from an element of `degGe k` gives an element of
`degGe (k + 1)`. -/
theorem sub_homogeneousComponent_mem {k : ℕ} {f : MvPolynomial σ ℂ}
    (hf : f ∈ (degGe k : Ideal (MvPolynomial σ ℂ))) :
    f - homogeneousComponent k f ∈ (degGe (k + 1) : Ideal (MvPolynomial σ ℂ)) := by
  rw [mem_degGe_iff_coeff] at hf ⊢
  intro e he
  rw [coeff_sub, coeff_homogeneousComponent]
  split_ifs with h
  · exact sub_self _
  · rw [hf e (by omega), sub_zero]

omit [Fintype σ] [DecidableEq σ] in
/-- Every monomial of `f` has total degree at least `lowDeg f`. -/
theorem mem_degGe_lowDeg (f : MvPolynomial σ ℂ) :
    f ∈ (degGe (lowDeg f) : Ideal (MvPolynomial σ ℂ)) := by
  intro e he
  have hne : f.support.Nonempty := ⟨e, he⟩
  unfold lowDeg
  rw [dif_pos hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ he)

omit [Fintype σ] [DecidableEq σ] in
/-- If `f ∈ degGe k` has a nonzero degree-`k` component, then `lowDeg f = k`. -/
theorem lowDeg_eq_of_mem {k : ℕ} {f : MvPolynomial σ ℂ}
    (hf : f ∈ (degGe k : Ideal (MvPolynomial σ ℂ))) (hk : homogeneousComponent k f ≠ 0) :
    lowDeg f = k := by
  obtain ⟨e, he⟩ : ∃ e, coeff e (homogeneousComponent k f) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hk (MvPolynomial.ext _ _ fun e => by rw [h e, coeff_zero])
  rw [coeff_homogeneousComponent] at he
  by_cases hdeg : e.degree = k
  · rw [if_pos hdeg] at he
    have hmem : e ∈ f.support := mem_support_iff.mpr he
    have hne : f.support.Nonempty := ⟨e, hmem⟩
    unfold lowDeg
    rw [dif_pos hne]
    apply le_antisymm
    · rw [← hdeg]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
    · apply Finset.le_min'
      intro y hy
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hy
      exact hf e' he'
  · rw [if_neg hdeg] at he
    exact absurd rfl he

omit [Fintype σ] in
/-- Multiplying by a variable raises the degree of each homogeneous component by one. -/
theorem homogeneousComponent_succ_X_mul (n : σ) (j : ℕ) (f : MvPolynomial σ ℂ) :
    homogeneousComponent (j + 1) (X n * f) = X n * homogeneousComponent j f := by
  ext e
  rw [coeff_homogeneousComponent, coeff_X_mul', coeff_X_mul', coeff_homogeneousComponent]
  by_cases hn : n ∈ e.support
  · rw [if_pos hn, if_pos hn]
    have h1 : (e - Finsupp.single n 1).degree + 1 = e.degree := by
      have := Finsupp.weight_sub_single_add (w := (1 : σ → ℕ)) (Finsupp.mem_support_iff.mp hn)
      rw [Finsupp.degree_eq_weight_one]
      exact this
    by_cases h : e.degree = j + 1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  · rw [if_neg hn, if_neg hn, ite_self]

omit [Fintype σ] in
/-- The degree-`0` component of `X n * f` vanishes. -/
theorem homogeneousComponent_zero_X_mul (n : σ) (f : MvPolynomial σ ℂ) :
    homogeneousComponent 0 (X n * f) = 0 := by
  rw [homogeneousComponent_zero, coeff_X_mul', if_neg (by simp), C_0]

/-- The tangent cone ideal in degree `k` consists of the degree-`k` components of the elements of
`I ∩ 𝔪^k`. -/
theorem mem_tangentConeIdeal_iff (I : Ideal (MvPolynomial σ ℂ)) (f : MvPolynomial σ ℂ) :
    f ∈ tangentConeIdeal I ↔ ∀ k : ℕ, ∃ a ∈ I, a ∈ (degGe k : Ideal (MvPolynomial σ ℂ)) ∧
      homogeneousComponent k a = homogeneousComponent k f := by
  let P : MvPolynomial σ ℂ → Prop := fun f => ∀ k : ℕ, ∃ a ∈ I,
    a ∈ (degGe k : Ideal (MvPolynomial σ ℂ)) ∧ homogeneousComponent k a = homogeneousComponent k f
  have hadd : ∀ f g, P f → P g → P (f + g) := by
    intro f g hf hg k
    obtain ⟨a, haI, haD, ha⟩ := hf k
    obtain ⟨b, hbI, hbD, hb⟩ := hg k
    exact ⟨a + b, I.add_mem haI hbI, Ideal.add_mem _ haD hbD, by rw [map_add, map_add, ha, hb]⟩
  have hzero : P 0 := fun k => ⟨0, I.zero_mem, Ideal.zero_mem _, rfl⟩
  have hC : ∀ (c : ℂ) f, P f → P (C c * f) := by
    intro c f hf k
    obtain ⟨a, haI, haD, ha⟩ := hf k
    exact ⟨C c * a, I.mul_mem_left _ haI, Ideal.mul_mem_left _ _ haD, by
      rw [homogeneousComponent_C_mul, homogeneousComponent_C_mul, ha]⟩
  have hX : ∀ (n : σ) f, P f → P (X n * f) := by
    intro n f hf k
    cases k with
    | zero =>
      exact ⟨0, I.zero_mem, Ideal.zero_mem _, by rw [homogeneousComponent_zero_X_mul, map_zero]⟩
    | succ j =>
      obtain ⟨a, haI, haD, ha⟩ := hf j
      refine ⟨X n * a, I.mul_mem_left _ haI, ?_, by
        rw [homogeneousComponent_succ_X_mul, homogeneousComponent_succ_X_mul, ha]⟩
      rw [mem_degGe_iff] at haD ⊢
      intro i hi
      cases i with
      | zero => exact homogeneousComponent_zero_X_mul n a
      | succ i => rw [homogeneousComponent_succ_X_mul, haD i (by omega), mul_zero]
  have hmul : ∀ c f, P f → P (c * f) := by
    intro c
    refine MvPolynomial.induction_on (motive := fun c => ∀ f, P f → P (c * f)) c
      (fun a => hC a) ?_ ?_
    · intro p q hp hq f hf
      rw [add_mul]
      exact hadd _ _ (hp f hf) (hq f hf)
    · intro p n hp f hf
      rw [mul_assoc]
      exact hp _ (hX n f hf)
  have hlow : ∀ g ∈ I, P (lowForm g) := by
    intro g hg k
    by_cases hk : k = lowDeg g
    · rw [hk]
      refine ⟨g, hg, mem_degGe_lowDeg g, ?_⟩
      rw [lowForm, homogeneousComponent_of_mem (homogeneousComponent_mem _ _), if_pos rfl]
    · refine ⟨0, I.zero_mem, Ideal.zero_mem _, ?_⟩
      rw [lowForm, homogeneousComponent_of_mem (homogeneousComponent_mem _ _), if_neg hk,
        map_zero]
  constructor
  · intro hf
    refine Submodule.span_induction (p := fun x _ => P x) ?_ hzero
      (fun x y _ _ => hadd x y) ?_ hf
    · rintro x ⟨g, hg, rfl⟩
      exact hlow g hg
    · intro c x _ hx
      exact hmul c x hx
  · intro hf
    rw [← sum_homogeneousComponent f]
    refine Ideal.sum_mem _ fun k _ => ?_
    obtain ⟨a, haI, haD, ha⟩ := hf k
    rw [← ha]
    by_cases h0 : homogeneousComponent k a = 0
    · rw [h0]
      exact Ideal.zero_mem _
    · have hlf : lowForm a = homogeneousComponent k a := by
        rw [lowForm, lowDeg_eq_of_mem haD h0]
      rw [← hlf]
      exact Ideal.subset_span ⟨a, haI, rfl⟩

/-! ## Weights refined by the total degree -/

omit [Fintype σ] [DecidableEq σ] in
/-- Homogeneous components for the total degree and for a weight commute. -/
theorem homogeneousComponent_comm {M : Type*} [AddCommMonoid M] [DecidableEq M] (v : σ → M)
    (γ : M) (k : ℕ) (f : MvPolynomial σ ℂ) :
    homogeneousComponent k (weightedHomogeneousComponent v γ f) =
      weightedHomogeneousComponent v γ (homogeneousComponent k f) := by
  ext e
  rw [coeff_homogeneousComponent, coeff_weightedHomogeneousComponent,
    coeff_weightedHomogeneousComponent, coeff_homogeneousComponent]
  split_ifs <;> rfl

omit [Fintype σ] [DecidableEq σ] in
/-- A weighted homogeneous component of an element of `degGe k` lies in `degGe k`. -/
theorem weightedHomogeneousComponent_mem_degGe {M : Type*} [AddCommMonoid M] [DecidableEq M]
    (v : σ → M) (γ : M) {k : ℕ} {f : MvPolynomial σ ℂ}
    (hf : f ∈ (degGe k : Ideal (MvPolynomial σ ℂ))) :
    weightedHomogeneousComponent v γ f ∈ (degGe k : Ideal (MvPolynomial σ ℂ)) := by
  rw [mem_degGe_iff_coeff] at hf ⊢
  intro e he
  rw [coeff_weightedHomogeneousComponent, hf e he, ite_self]

omit [Fintype σ] [DecidableEq σ] [DecidableEq G] in
/-- The `refineW d w`-weight of a monomial is its `w`-weight plus its total degree times
`single d 1`. -/
theorem weight_refineW (d : G) (w : σ → G →₀ ℤ) (e : σ →₀ ℕ) :
    Finsupp.weight (refineW d w) e =
      Finsupp.weight w e + (e.degree : ℤ) • Finsupp.single d 1 := by
  simp only [Finsupp.weight_apply, refineW, Finsupp.sum, smul_add, Finset.sum_add_distrib,
    Finsupp.degree_apply, Nat.cast_sum, Finset.sum_smul, natCast_zsmul]

omit [Fintype σ] [DecidableEq σ] [DecidableEq G] in
/-- If every `w m` has `d`-coefficient `0`, the `refineW d w`-weight of a monomial has
`d`-coefficient its total degree. -/
theorem weight_refineW_apply (d : G) (w : σ → G →₀ ℤ) (hw0 : ∀ m, w m d = 0) (e : σ →₀ ℕ) :
    Finsupp.weight (refineW d w) e d = e.degree := by
  rw [weight_refineW, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
    mul_one, add_eq_right, Finsupp.weight_apply, Finsupp.sum, Finsupp.finset_sum_apply]
  exact Finset.sum_eq_zero fun m _ => by rw [Finsupp.smul_apply, hw0, smul_zero]

omit [Fintype σ] [DecidableEq σ] in
/-- The degree-`k` part of the `refineW d w`-component at `δ` is the degree-`k` part of the
`w`-component at `δ - k • single d 1`. -/
theorem homogeneousComponent_refineW (d : G) (w : σ → G →₀ ℤ) (δ : G →₀ ℤ) (k : ℕ)
    (f : MvPolynomial σ ℂ) :
    homogeneousComponent k (weightedHomogeneousComponent (refineW d w) δ f) =
      homogeneousComponent k
        (weightedHomogeneousComponent w (δ - (k : ℤ) • Finsupp.single d 1) f) := by
  ext e
  rw [coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_weightedHomogeneousComponent,
    coeff_weightedHomogeneousComponent]
  by_cases hk : e.degree = k
  · rw [if_pos hk, if_pos hk]
    have hiff : Finsupp.weight (refineW d w) e = δ ↔
        Finsupp.weight w e = δ - (k : ℤ) • Finsupp.single d 1 := by
      rw [weight_refineW, hk, eq_sub_iff_add_eq]
    by_cases h : Finsupp.weight w e = δ - (k : ℤ) • Finsupp.single d 1
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  · rw [if_neg hk, if_neg hk]

/-- The tangent cone ideal of an ideal homogeneous for `w` is homogeneous for `w` refined by the
total degree. -/
theorem isHomogeneousIdeal_tangentConeIdeal (d : G) (w : σ → G →₀ ℤ) (hw0 : ∀ m, w m d = 0)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) :
    IsHomogeneousIdeal (refineW d w) (tangentConeIdeal I) := by
  intro f hf δ
  rw [mem_tangentConeIdeal_iff] at hf ⊢
  intro k
  obtain ⟨a, haI, haD, ha⟩ := hf k
  refine ⟨weightedHomogeneousComponent w (δ - (k : ℤ) • Finsupp.single d 1) a, hI a haI _,
    weightedHomogeneousComponent_mem_degGe _ _ haD, ?_⟩
  rw [homogeneousComponent_refineW, homogeneousComponent_comm, homogeneousComponent_comm, ha]

/-! ## The truncations -/

omit [DecidableEq σ] [DecidableEq G] in
/-- `(ℂ[z]/(I + degGe m))_γ` is finite-dimensional. -/
theorem finiteDimensional_trunc (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) (γ : G →₀ ℤ)
    (m : ℕ) : FiniteDimensional ℂ (gradedPiece w γ ⧸
      ((I ⊔ degGe m).restrictScalars ℂ).comap (gradedPiece w γ).subtype) := by
  have hS : {e : σ →₀ ℕ | e.degree ≤ m}.Finite := Finsupp.finite_of_degree_le m
  haveI : Finite {e : σ →₀ ℕ | e.degree ≤ m} := hS.to_subtype
  let φ : gradedPiece w γ →ₗ[ℂ] ({e : σ →₀ ℕ | e.degree ≤ m} → ℂ) :=
    LinearMap.pi fun e => (lcoeff ℂ e.1).comp (gradedPiece w γ).subtype
  have hker : LinearMap.ker φ ≤
      ((I ⊔ degGe m).restrictScalars ℂ).comap (gradedPiece w γ).subtype := by
    intro f hf
    have hf' : ∀ e : {e : σ →₀ ℕ | e.degree ≤ m}, coeff e.1 (f : MvPolynomial σ ℂ) = 0 := by
      intro e
      have := congrFun (LinearMap.mem_ker.mp hf) e
      simpa [φ] using this
    show (f : MvPolynomial σ ℂ) ∈ I ⊔ degGe m
    refine Ideal.mem_sup_right ?_
    rw [mem_degGe_iff_coeff]
    intro e he
    exact hf' ⟨e, le_of_lt he⟩
  haveI : FiniteDimensional ℂ (gradedPiece w γ ⧸ LinearMap.ker φ) :=
    LinearEquiv.finiteDimensional φ.quotKerEquivRange.symm
  exact LinearEquiv.finiteDimensional (Submodule.quotientQuotientEquivQuotient _ _ hker)

/-- A polynomial `b` homogeneous of degree `k` lies in `I + degGe (k + 1)` iff it lies in the
tangent cone ideal of `I`. -/
theorem mem_sup_degGe_succ_iff (I : Ideal (MvPolynomial σ ℂ)) {k : ℕ} {b : MvPolynomial σ ℂ}
    (hb : b.IsHomogeneous k) :
    b ∈ I ⊔ degGe (k + 1) ↔ b ∈ tangentConeIdeal I := by
  have hbk : homogeneousComponent k b = b := by
    rw [homogeneousComponent_of_mem hb, if_pos rfl]
  rw [mem_tangentConeIdeal_iff]
  constructor
  · intro h j
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h
    by_cases hj : j = k
    · rw [hj]
      refine ⟨y, hy, ?_, ?_⟩
      · have hy' : y = b - z := by rw [← hyz]; ring
        rw [hy']
        exact Ideal.sub_mem _ (mem_degGe_of_isHomogeneous hb) (degGe_mono (Nat.le_succ k) hz)
      · rw [← hyz, map_add, (mem_degGe_iff _ _).mp hz k (Nat.lt_succ_self k), add_zero]
    · refine ⟨0, I.zero_mem, Ideal.zero_mem _, ?_⟩
      rw [map_zero, homogeneousComponent_of_mem hb, if_neg hj]
  · intro h
    obtain ⟨a, haI, haD, ha⟩ := h k
    rw [hbk] at ha
    refine Submodule.mem_sup.mpr ⟨a, haI, homogeneousComponent k a - a, ?_, by rw [ha]; ring⟩
    rw [← neg_sub]
    exact (Ideal.neg_mem_iff _).mpr (sub_homogeneousComponent_mem haD)

/-- Let `I` be homogeneous for `w`, where no `w m` has a `d`-coefficient, and let `γ d = 0`. The
Hilbert function of the tangent cone ideal of `I` for `refineW d w` in degree
`γ + k • single d 1` (torus degree `γ`, total degree `k`), plus `dim (ℂ[z]/(I + 𝔪^k))_γ`, is
`dim (ℂ[z]/(I + 𝔪^{k+1}))_γ`. -/
theorem hilb_tangentCone_add_truncDim (d : G) (w : σ → G →₀ ℤ) (hw0 : ∀ m, w m d = 0)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) (γ : G →₀ ℤ) (hγ : γ d = 0)
    (k : ℕ) :
    hilb (refineW d w) (tangentConeIdeal I) (γ + (k : ℤ) • Finsupp.single d 1) +
        truncDim w I γ k = truncDim w I γ (k + 1) := by
  -- the degree-`γ` piece `V`, the subspaces `Q m = V ∩ (I + degGe m)`, and the piece `V'` of
  -- total degree `k`
  set V := gradedPiece w γ with hV
  set V' := gradedPiece (refineW d w) (γ + (k : ℤ) • Finsupp.single d 1) with hV'
  set Q : ℕ → Submodule ℂ V := fun m => ((I ⊔ degGe m).restrictScalars ℂ).comap V.subtype
    with hQ
  have hdeg : ∀ b ∈ V', b.IsHomogeneous k := by
    intro b hb e he
    have h1 := congrArg (fun x => x d) (hb he)
    simp only [weight_refineW_apply d w hw0, Finsupp.add_apply, hγ, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, zero_add, Nat.cast_inj] at h1
    rw [Finsupp.degree_eq_weight_one] at h1
    exact h1
  have hV'V : V' ≤ V := by
    intro b hb e he
    have h1 := hb he
    rw [weight_refineW, degree_eq_of_isHomogeneous (hdeg b hb) he] at h1
    exact add_right_cancel h1
  have hmemV' : ∀ b, b ∈ V → b.IsHomogeneous k → b ∈ V' := by
    intro b hbV hbk e he
    rw [weight_refineW, degree_eq_of_isHomogeneous hbk he, hbV he]
  have hle : Q (k + 1) ≤ Q k := fun x hx =>
    (sup_le_sup_left (degGe_mono (Nat.le_succ k)) I : I ⊔ degGe (k + 1) ≤ I ⊔ degGe k) hx
  haveI : FiniteDimensional ℂ (V ⧸ Q (k + 1)) := finiteDimensional_trunc w I γ (k + 1)
  let ψ : V' →ₗ[ℂ] V ⧸ Q (k + 1) := (Q (k + 1)).mkQ ∘ₗ Submodule.inclusion hV'V
  have hker : LinearMap.ker ψ = ((tangentConeIdeal I).restrictScalars ℂ).comap V'.subtype := by
    ext b
    rw [LinearMap.mem_ker]
    simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact mem_sup_degGe_succ_iff I (hdeg b b.2)
  have hrange : LinearMap.range ψ = (Q k).map (Q (k + 1)).mkQ := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨Submodule.inclusion hV'V b, ?_, rfl⟩
      show (b : MvPolynomial σ ℂ) ∈ I ⊔ degGe k
      exact Ideal.mem_sup_right (mem_degGe_of_isHomogeneous (hdeg b b.2))
    · rintro ⟨q, hq, rfl⟩
      have hq' : (q : MvPolynomial σ ℂ) ∈ I ⊔ degGe k := hq
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hq'
      have hbV : weightedHomogeneousComponent w γ (homogeneousComponent k z) ∈ V :=
        weightedHomogeneousComponent_mem _ _ _
      have hbk : (weightedHomogeneousComponent w γ (homogeneousComponent k z)).IsHomogeneous k := by
        rw [← homogeneousComponent_comm]
        exact homogeneousComponent_isHomogeneous _ _
      refine ⟨⟨_, hmemV' _ hbV hbk⟩, ?_⟩
      simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply]
      rw [Submodule.Quotient.eq]
      have hqγ : (q : MvPolynomial σ ℂ) =
          weightedHomogeneousComponent w γ y + weightedHomogeneousComponent w γ z := by
        rw [← map_add, hyz, weightedHomogeneousComponent_of_mem q.2, if_pos rfl]
      show weightedHomogeneousComponent w γ (homogeneousComponent k z) - (q : MvPolynomial σ ℂ) ∈
        I ⊔ degGe (k + 1)
      refine Submodule.mem_sup.mpr ⟨-weightedHomogeneousComponent w γ y, I.neg_mem (hI y hy γ),
        -weightedHomogeneousComponent w γ (z - homogeneousComponent k z),
        (Ideal.neg_mem_iff _).mpr (weightedHomogeneousComponent_mem_degGe _ _
          (sub_homogeneousComponent_mem hz)), ?_⟩
      rw [hqγ, map_sub]
      abel
  have h1 := Submodule.finrank_quotient_add_finrank ((Q k).map (Q (k + 1)).mkQ)
  rw [(Submodule.quotientQuotientEquivQuotient _ _ hle).finrank_eq, ← hrange,
    ← ψ.quotKerEquivRange.finrank_eq, hker] at h1
  exact (add_comm _ _).trans h1

/-- If `w m d = 0` for every `m` (no weight has a `d`-component), the Hilbert function of any ideal
`J` for the weights `refineW d w` vanishes in every degree `δ` with `δ d < 0`. -/
theorem hilb_refineW_eq_zero (d : G) (w : σ → G →₀ ℤ) (hw0 : ∀ m, w m d = 0)
    (J : Ideal (MvPolynomial σ ℂ)) (δ : G →₀ ℤ) (hδ : δ d < 0) :
    hilb (refineW d w) J δ = 0 := by
  have h0 : ∀ b ∈ gradedPiece (refineW d w) δ, b = 0 := by
    intro b hb
    ext e
    rw [coeff_zero]
    by_contra he
    have h1 := congrArg (fun x => x d) (hb he)
    simp only [weight_refineW_apply d w hw0] at h1
    omega
  haveI : Subsingleton (gradedPiece (refineW d w) δ) :=
    ⟨fun a b => Subtype.ext ((h0 a a.2).trans (h0 b b.2).symm)⟩
  haveI : Subsingleton (gradedPiece (refineW d w) δ ⧸
      (J.restrictScalars ℂ).comap (gradedPiece (refineW d w) δ).subtype) :=
    ⟨fun x y => by
      induction x using Submodule.Quotient.induction_on with
      | H a =>
        induction y using Submodule.Quotient.induction_on with
        | H b => rw [Subsingleton.elim a b]⟩
  unfold hilb
  exact Module.finrank_zero_of_subsingleton

/-- `dim (ℂ[z]/(I + 𝔪^0))_γ = 0`: since `𝔪^0 = degGe 0` is the whole ring, the truncation of
order `0` is zero in every degree `γ`. -/
theorem truncDim_zero (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) (γ : G →₀ ℤ) :
    truncDim w I γ 0 = 0 := by
  have h : ∀ x : gradedPiece w γ ⧸
      ((I ⊔ degGe 0).restrictScalars ℂ).comap (gradedPiece w γ).subtype, x = 0 := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      rw [Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_sup_right (fun e _ => Nat.zero_le e.degree)
  haveI : Subsingleton (gradedPiece w γ ⧸
      ((I ⊔ degGe 0).restrictScalars ℂ).comap (gradedPiece w γ).subtype) :=
    ⟨fun a b => (h a).trans (h b).symm⟩
  unfold truncDim
  exact Module.finrank_zero_of_subsingleton

end StairTC

end

end UnionCorr
