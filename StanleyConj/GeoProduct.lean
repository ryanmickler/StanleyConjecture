import StanleyConj.GeoExternal

/-!
# The class of a product

Proves that the multidegree of a product of varieties in complementary subspaces is the product of
the multidegrees: for `Z₊ ⊆ 𝕍⁺` and `Z₋ ⊆ 𝕍⁻`, `𝒞(Z₊ × Z₋) = 𝒞(Z₊) 𝒞(Z₋)` in `𝕍 = 𝕍⁺ ⊕ 𝕍⁻`
(the theorem `mdeg_extSum`, in `GeoProductMdeg.lean`). This file has the convolution of Hilbert
functions and of `K`-polynomials, and the lowest moments of a product.

**Sources.** `geo_section_draft.tex` (version of 5 December 2026), Proposition `geo:prop:class`
(C4), with the proof there by the tensor product of free resolutions, which is ours and
unpublished. The multidegree and the `K`-polynomial are those of Knutson–Miller,
arXiv:math/0110058v3, Definitions 1.2.2 and 1.2.3 (see `GeoMultidegree.lean`).

Proof here: the degree-`γ` piece of `ℂ[𝕍]/extSum I₊ I₋ = ℂ[𝕍⁺]/I₊ ⊗_ℂ ℂ[𝕍⁻]/I₋` is the direct sum
of the tensor products of the pieces of degrees `γ₊ + γ₋ = γ`, so the Hilbert function is a
convolution, and the `K`-polynomials multiply. The lowest nonzero moment of a product is the
product of the lowest nonzero moments, with the binomial coefficient that the factor `1/c!` of
`mdeg` absorbs, because `ℚ[G]` is a domain.

In Lean (namespace `ProductAux`): homogeneous bases of `ℂ[𝕍⁺]` and `ℂ[𝕍⁻]` are chosen so that some
of their vectors span `I₊` and `I₋` (`exists_adapted_basis`). The products of their vectors form a
basis of `ℂ[𝕍]`, and those products with a factor in `I₊` or `I₋` span `extSum I₊ I₋`
(`extSum_eq_span`). Counting the basis vectors of degree `γ` outside the ideals gives the
convolution of Hilbert functions (`hilb_extSum_conv`). The theorem `mdeg_extSum` itself is in
`GeoProductMdeg.lean`, after the proof of `kPoly_support_finite` that it uses.
-/

open MvPolynomial

namespace Geo

namespace ProductAux

open TensorProduct

/-- For a basis `b`, a subspace `U` spanned by the basis vectors indexed by a finite set `T`, and a
subspace `W` such that `W ⊓ U` is spanned by those indexed by `T ∩ T'`,
`dim U/(W ∩ U) = |T \ T'|`. -/
theorem finrank_quot_span {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : Module.Basis ι K V) (U W : Submodule K V) (T T' : Set ι) (hT : T.Finite)
    (hU : U = Submodule.span K (b '' T)) (hW : W ⊓ U = Submodule.span K (b '' (T ∩ T'))) :
    Module.finrank K (U ⧸ W.comap U.subtype) = (T \ T').ncard := by
  classical
  have key : ∀ (A : Set ι) (hA : A.Finite),
      Module.finrank K (Submodule.span K (b '' A)) = A.ncard := by
    intro A hA
    haveI : Fintype A := hA.fintype
    have hli : LinearIndependent K (b ∘ (Subtype.val : A → ι)) :=
      b.linearIndependent.comp _ Subtype.val_injective
    have := finrank_span_eq_card hli
    rw [Set.range_comp, Subtype.range_coe] at this
    rw [this, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have hUfin : FiniteDimensional K U := by
    rw [hU]; exact FiniteDimensional.span_of_finite K (hT.image _)
  have h1 := Submodule.finrank_quotient_add_finrank (W.comap U.subtype)
  have h2 : Module.finrank K (W.comap U.subtype) = (T ∩ T').ncard := by
    have e := Submodule.equivMapOfInjective U.subtype U.injective_subtype (W.comap U.subtype)
    rw [e.finrank_eq, Submodule.map_comap_subtype, inf_comm, hW, key _ (hT.inter_of_left _)]
  have h3 : Module.finrank K U = T.ncard := by rw [hU, key _ hT]
  have h4 : (T ∩ T').ncard + (T \ T').ncard = T.ncard := by
    rw [← Set.ncard_union_eq (by
      exact Set.disjoint_left.mpr fun x hx hx' => hx'.2 hx.2) (hT.inter_of_left _)
      hT.diff, Set.inter_union_diff]
  omega

/-- For a positive grading, finitely many monomials have a given degree. -/
theorem finite_weight_fiber {τ G : Type*} [Fintype τ] (w : τ → G →₀ ℤ)
    (hw : IsPositiveGrading w) (γ : G →₀ ℤ) :
    {d : τ →₀ ℕ | Finsupp.weight w d = γ}.Finite := by
  obtain ⟨χ, hχ⟩ := hw
  set N := (χ γ).toNat
  have hbound : ∀ d : τ →₀ ℕ, Finsupp.weight w d = γ → ∀ m, d m ≤ N := by
    intro d hd m
    have hsum : χ γ = ∑ i, (d i : ℤ) * χ (w i) := by
      rw [← hd, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), map_sum]
      simp [map_nsmul]
    have hle : (d m : ℤ) * χ (w m) ≤ ∑ i, (d i : ℤ) * χ (w i) :=
      Finset.single_le_sum (f := fun i => (d i : ℤ) * χ (w i))
        (fun i _ => mul_nonneg (by positivity) (hχ i).le) (Finset.mem_univ m)
    have h1 : (d m : ℤ) ≤ (d m : ℤ) * χ (w m) :=
      le_mul_of_one_le_right (by positivity) (hχ m)
    have : (d m : ℤ) ≤ χ γ := by linarith
    omega
  apply Set.Finite.subset (Set.finite_range
    (fun f : τ → Fin (N + 1) => Finsupp.equivFunOnFinite.symm fun m => (f m : ℕ)))
  intro d hd
  refine ⟨fun m => ⟨d m, Nat.lt_succ_of_le (hbound d hd m)⟩, ?_⟩
  ext m
  simp

/-- For a positive grading, every graded piece of `ℂ[z]` is finite-dimensional. -/
theorem gradedPiece_finite {τ G : Type*} [Fintype τ] (w : τ → G →₀ ℤ)
    (hw : IsPositiveGrading w) (γ : G →₀ ℤ) :
    Module.Finite ℂ (gradedPiece w γ) := by
  rw [gradedPiece, weightedHomogeneousSubmodule_eq_finsupp_supported]
  haveI : Finite {d : τ →₀ ℕ | Finsupp.weight w d = γ} :=
    (finite_weight_fiber w hw γ).to_subtype
  exact Module.Finite.equiv (AddMonoidAlgebra.supportedEquivFinsupp _).symm

/-- For homogeneous polynomials `a x` of degrees `d x`, the degree-`γ` component of an element of
the span of the `a x`, `x ∈ S`, lies in the span of the `a x` with `x ∈ S` and `d x = γ`. -/
theorem component_mem_span {τ ι M : Type*} [AddCommMonoid M] (wt : τ → M)
    (a : ι → MvPolynomial τ ℂ) (d : ι → M)
    (ha : ∀ x, a x ∈ weightedHomogeneousSubmodule ℂ wt (d x)) (S : Set ι)
    {f : MvPolynomial τ ℂ} (hf : f ∈ Submodule.span ℂ (a '' S)) (γ : M) :
    weightedHomogeneousComponent wt γ f ∈ Submodule.span ℂ (a '' (S ∩ {x | d x = γ})) := by
  classical
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [weightedHomogeneousComponent_of_mem (ha i)]
    split_ifs with h
    · exact Submodule.subset_span ⟨i, ⟨hi, h.symm⟩, rfl⟩
    · exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- If `p` is homogeneous of degree `m` for the weights `w ∘ f`, then `rename f p` is homogeneous
of degree `m` for the weights `w`. -/
theorem isWeightedHomogeneous_rename {τ τ' M : Type*} [AddCommMonoid M] (w : τ' → M)
    (f : τ → τ') {p : MvPolynomial τ ℂ} {m : M}
    (hp : IsWeightedHomogeneous (w ∘ f) p m) : IsWeightedHomogeneous w (rename f p) m := by
  classical
  rw [p.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro d hd
  rw [rename_monomial]
  apply isWeightedHomogeneous_monomial
  rw [← hp (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl

/-- A homogeneous ideal has a basis of homogeneous polynomials, part of which spans the ideal. -/
theorem exists_adapted_basis.{u, v} {τ : Type u} {G : Type v} (wt : τ → G →₀ ℤ)
    (I : Ideal (MvPolynomial τ ℂ)) (hI : IsHomogeneousIdeal wt I) :
    ∃ (ι : Type (max u v)) (a : Module.Basis ι ℂ (MvPolynomial τ ℂ)) (d : ι → G →₀ ℤ) (S : Set ι),
      (∀ x, a x ∈ gradedPiece wt (d x)) ∧
        I.restrictScalars ℂ = Submodule.span ℂ (a '' S) := by
  classical
  let A : (G →₀ ℤ) → Submodule ℂ (MvPolynomial τ ℂ) := fun α => gradedPiece wt α
  let W : ∀ α, Submodule ℂ (A α) := fun α => (I.restrictScalars ℂ).comap (A α).subtype
  have hb : ∀ α, ∃ b ⊆ ((W α : Set (A α))), Submodule.span ℂ b = W α ∧
      LinearIndepOn ℂ id b := by
    intro α
    obtain ⟨b, hb1, hb2, hb3⟩ := exists_linearIndependent ℂ (W α : Set (A α))
    exact ⟨b, hb1, by rw [hb2, Submodule.span_eq], hb3⟩
  choose bs hbs1 hbs2 hbs3 using hb
  let E : ∀ α, Module.Basis ((hbs3 α).extend (Set.subset_univ (bs α))) ℂ (A α) :=
    fun α => Module.Basis.extend (hbs3 α)
  haveI : DirectSum.Decomposition A := weightedDecomposition ℂ wt
  have hint : DirectSum.IsInternal A := DirectSum.Decomposition.isInternal A
  let a := hint.collectedBasis E
  refine ⟨_, a, fun x => x.1, {x | (x.2 : A x.1) ∈ bs x.1}, ?_, ?_⟩
  · intro x
    exact hint.collectedBasis_mem E x
  · apply le_antisymm
    · intro f hf
      rw [← finsum_weightedHomogeneousComponent wt f,
        finsum_eq_sum _ (weightedHomogeneousComponent_finsupp f)]
      refine Submodule.sum_mem _ fun α _ => ?_
      have hmem : (⟨weightedHomogeneousComponent wt α f,
          weightedHomogeneousComponent_mem wt f α⟩ : A α) ∈ W α := hI f hf α
      rw [← hbs2 α] at hmem
      have := Submodule.mem_map_of_mem (f := (A α).subtype) hmem
      rw [Submodule.map_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨⟨α, ⟨y, (hbs3 α).subset_extend _ hy⟩⟩, hy, ?_⟩
      simp [a, E]
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have h1 : (x.2 : A x.1) ∈ W x.1 := hbs1 x.1 hx
      simpa [a, E, W] using h1

/-- For a positive grading and a basis of homogeneous polynomials, finitely many basis vectors
have a given degree. -/
theorem fiber_finite {τ G ι : Type*} [Fintype τ] (wt : τ → G →₀ ℤ) (hw : IsPositiveGrading wt)
    (a : Module.Basis ι ℂ (MvPolynomial τ ℂ)) (d : ι → G →₀ ℤ)
    (ha : ∀ x, a x ∈ gradedPiece wt (d x)) (γ : G →₀ ℤ) : {x | d x = γ}.Finite := by
  haveI := gradedPiece_finite wt hw γ
  let v : {x // d x = γ} → gradedPiece wt γ :=
    fun x => ⟨a x, by have h := ha x.1; rwa [x.2] at h⟩
  have hv : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp (gradedPiece wt γ).subtype
    exact a.linearIndependent.comp _ Subtype.val_injective
  exact Set.finite_coe_iff.mp (by exact hv.finite_of_isNoetherian)

/-- For a basis of homogeneous polynomials, the degree-`γ` piece is spanned by the basis vectors of
degree `γ`. -/
theorem gradedPiece_eq_span {τ G ι : Type*} (wt : τ → G →₀ ℤ)
    (a : Module.Basis ι ℂ (MvPolynomial τ ℂ)) (d : ι → G →₀ ℤ)
    (ha : ∀ x, a x ∈ gradedPiece wt (d x)) (γ : G →₀ ℤ) :
    gradedPiece wt γ = Submodule.span ℂ (a '' {x | d x = γ}) := by
  apply le_antisymm
  · intro f hf
    have := component_mem_span wt a d ha Set.univ (f := f)
      (by rw [Set.image_univ, a.span_eq]; trivial) γ
    rwa [Set.univ_inter, ((mem_weightedHomogeneousSubmodule _ _ _ _).mp
      hf).weightedHomogeneousComponent_same] at this
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact (show d x = γ from hx) ▸ ha x

/-- For a positive grading and a basis of homogeneous polynomials such that the basis vectors
indexed by `S` span `I`, `hilb wt I γ` is the number of basis vectors of degree `γ` outside `S`. -/
theorem hilb_eq_ncard {τ G ι : Type*} [Fintype τ] (wt : τ → G →₀ ℤ) (hw : IsPositiveGrading wt)
    (I : Ideal (MvPolynomial τ ℂ)) (a : Module.Basis ι ℂ (MvPolynomial τ ℂ)) (d : ι → G →₀ ℤ)
    (S : Set ι) (ha : ∀ x, a x ∈ gradedPiece wt (d x))
    (hS : I.restrictScalars ℂ = Submodule.span ℂ (a '' S)) (γ : G →₀ ℤ) :
    hilb wt I γ = ({x | d x = γ} \ S).ncard := by
  have hU := gradedPiece_eq_span wt a d ha γ
  apply finrank_quot_span a _ _ _ S (fiber_finite wt hw a d ha γ) hU
  apply le_antisymm
  · rintro f ⟨hf1, hf2⟩
    have := component_mem_span wt a d ha S (f := f) (hS ▸ hf1) γ
    rwa [Set.inter_comm, ((mem_weightedHomogeneousSubmodule _ _ _ _).mp
      hf2).weightedHomogeneousComponent_same] at this
  · apply le_inf
    · rw [hS]; exact Submodule.span_mono (Set.image_mono Set.inter_subset_right)
    · rw [hU]; exact Submodule.span_mono (Set.image_mono Set.inter_subset_left)

/-- `|s × t| = |s| |t|` for `Set.ncard`, which is `0` on infinite sets. -/
theorem ncard_prod' {α β : Type*} (s : Set α) (t : Set β) :
    (s ×ˢ t).ncard = s.ncard * t.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (Equiv.Set.prod s t), Nat.card_prod]

/-- The number of pairs `(x, y)` with `dA x + dB y = γ`, `x ∉ SA` and `y ∉ SB`, counted by the
degree `α = dA x`. The sum over `α` has finitely many nonzero terms. -/
theorem ncard_conv {ιA ιB D : Type*} [AddCommGroup D] (dA : ιA → D) (dB : ιB → D)
    (SA : Set ιA) (SB : Set ιB) (γ : D)
    (hF : ({p : ιA × ιB | dA p.1 + dB p.2 = γ} \ {p | p.1 ∈ SA ∨ p.2 ∈ SB}).Finite) :
    ({p : ιA × ιB | dA p.1 + dB p.2 = γ} \ {p | p.1 ∈ SA ∨ p.2 ∈ SB}).ncard =
      ∑ᶠ α, ({x | dA x = α} \ SA).ncard * ({y | dB y = γ - α} \ SB).ncard ∧
    (Function.support fun α =>
      ({x | dA x = α} \ SA).ncard * ({y | dB y = γ - α} \ SB).ncard).Finite := by
  classical
  set F := {p : ιA × ιB | dA p.1 + dB p.2 = γ} \ {p | p.1 ∈ SA ∨ p.2 ∈ SB} with hFdef
  set FF := hF.toFinset
  have hslice : ∀ α, (FF.filter (fun p => dA p.1 = α)).card =
      ({x | dA x = α} \ SA).ncard * ({y | dB y = γ - α} \ SB).ncard := by
    intro α
    have : (↑(FF.filter (fun p => dA p.1 = α)) : Set (ιA × ιB)) =
        ({x | dA x = α} \ SA) ×ˢ ({y | dB y = γ - α} \ SB) := by
      ext ⟨x, y⟩
      simp only [FF, F, Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_diff,
        Set.mem_setOf_eq, not_or, Set.mem_prod]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        refine ⟨⟨h4, h2⟩, ?_, h3⟩
        rw [← h4]; exact eq_sub_of_add_eq' h1
      · rintro ⟨⟨h4, h2⟩, h5, h3⟩
        refine ⟨⟨?_, h2, h3⟩, h4⟩
        rw [h4, h5]; abel
    rw [← Set.ncard_coe_finset, this, ncard_prod']
  have hsupp : (Function.support fun α =>
      ({x | dA x = α} \ SA).ncard * ({y | dB y = γ - α} \ SB).ncard) ⊆
        ↑(FF.image (fun p => dA p.1)) := by
    intro α hα
    have h1 : ({x | dA x = α} \ SA).ncard ≠ 0 := left_ne_zero_of_mul hα
    have h2 : ({y | dB y = γ - α} \ SB).ncard ≠ 0 := right_ne_zero_of_mul hα
    obtain ⟨x, hx1, hx2⟩ := Set.nonempty_of_ncard_ne_zero h1
    obtain ⟨y, hy1, hy2⟩ := Set.nonempty_of_ncard_ne_zero h2
    simp only [Set.mem_setOf_eq] at hx1 hy1
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.Finite.mem_toFinset, FF]
    refine ⟨(x, y), ⟨?_, ?_⟩, hx1⟩
    · show dA x + dB y = γ
      rw [hx1, hy1]; abel
    · simp [hx2, hy2]
  constructor
  · rw [Set.ncard_eq_toFinset_card F hF, finsum_eq_sum_of_support_subset _ hsupp,
      Finset.card_eq_sum_card_image (fun p => dA p.1) FF]
    exact Finset.sum_congr rfl (fun α _ => hslice α)
  · exact (FF.image _).finite_toSet.subset hsupp

section Split

variable {σ : Type*} (pos : σ → Bool)

/-- `ℂ[𝕍⁺] ⊗ ℂ[𝕍⁻] ≅ ℂ[𝕍]`, `p ⊗ q ↦ p q`. -/
noncomputable def splitEquiv :
    MvPolynomial (PlusC pos) ℂ ⊗[ℂ] MvPolynomial (MinusC pos) ℂ ≃ₐ[ℂ] MvPolynomial σ ℂ :=
  AlgEquiv.ofAlgHom (Algebra.TensorProduct.productMap (inclPlus pos) (inclMinus pos))
    (aeval fun m => if h : pos m = true then X ⟨m, h⟩ ⊗ₜ 1
      else 1 ⊗ₜ X ⟨m, by simpa using h⟩)
    (by
      apply MvPolynomial.algHom_ext
      intro m
      by_cases h : pos m = true
      · simp [h, inclPlus, inclMinus]
      · simp [h, inclPlus, inclMinus])
    (by
      apply Algebra.TensorProduct.ext
      · apply MvPolynomial.algHom_ext
        intro p
        simp [inclPlus, inclMinus, p.2]
      · apply MvPolynomial.algHom_ext
        intro q
        have : ¬ pos q.1 = true := by simp [q.2]
        simp [inclPlus, inclMinus, this])

/-- `splitEquiv pos (p ⊗ q) = p q`. -/
theorem splitEquiv_tmul (p : MvPolynomial (PlusC pos) ℂ) (q : MvPolynomial (MinusC pos) ℂ) :
    splitEquiv pos (p ⊗ₜ q) = inclPlus pos p * inclMinus pos q := rfl

end Split

section Product

variable {σ : Type*} (pos : σ → Bool) {ιA ιB : Type*}
  (a : Module.Basis ιA ℂ (MvPolynomial (PlusC pos) ℂ)) (b : Module.Basis ιB ℂ (MvPolynomial (MinusC pos) ℂ))

/-- The products `a x · b y`, a basis of `ℂ[𝕍]`. -/
noncomputable def prodBasis : Module.Basis (ιA × ιB) ℂ (MvPolynomial σ ℂ) :=
  (a.tensorProduct b).map (splitEquiv pos).toLinearEquiv

/-- `prodBasis pos a b (x, y) = a x · b y`. -/
theorem prodBasis_apply (x : ιA) (y : ιB) :
    prodBasis pos a b (x, y) = inclPlus pos (a x) * inclMinus pos (b y) := by
  simp [prodBasis, Module.Basis.tensorProduct_apply, splitEquiv_tmul]

/-- If `p` lies in the span of the `a x`, `x ∈ S₁`, and `q` in the span of the `b y`, `y ∈ S₂`,
then `p q` lies in the span of the products indexed by `S₁ × S₂`. -/
theorem mul_mem_span_prodBasis (S₁ : Set ιA) (S₂ : Set ιB) {p : MvPolynomial (PlusC pos) ℂ}
    {q : MvPolynomial (MinusC pos) ℂ} (hp : p ∈ Submodule.span ℂ (a '' S₁))
    (hq : q ∈ Submodule.span ℂ (b '' S₂)) :
    inclPlus pos p * inclMinus pos q ∈ Submodule.span ℂ (prodBasis pos a b '' (S₁ ×ˢ S₂)) := by
  let μ : MvPolynomial (PlusC pos) ℂ →ₗ[ℂ] MvPolynomial (MinusC pos) ℂ →ₗ[ℂ] MvPolynomial σ ℂ :=
    (LinearMap.mul ℂ (MvPolynomial σ ℂ)).compl₁₂ (inclPlus pos).toLinearMap
      (inclMinus pos).toLinearMap
  have h := Submodule.apply_mem_map₂ μ hp hq
  rw [Submodule.map₂_span_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  exact ⟨(x, y), ⟨hx, hy⟩, by simp [μ, prodBasis_apply]⟩

/-- If the `a x`, `x ∈ SA`, span `I₊` and the `b y`, `y ∈ SB`, span `I₋`, then the products
`a x · b y` with `x ∈ SA` or `y ∈ SB` span `extSum pos I₊ I₋`. -/
theorem extSum_eq_span (Ip : Ideal (MvPolynomial (PlusC pos) ℂ))
    (Im : Ideal (MvPolynomial (MinusC pos) ℂ)) (SA : Set ιA) (SB : Set ιB)
    (hA : Ip.restrictScalars ℂ = Submodule.span ℂ (a '' SA))
    (hB : Im.restrictScalars ℂ = Submodule.span ℂ (b '' SB)) :
    (extSum pos Ip Im).restrictScalars ℂ =
      Submodule.span ℂ (prodBasis pos a b '' {p | p.1 ∈ SA ∨ p.2 ∈ SB}) := by
  set T := Submodule.span ℂ (prodBasis pos a b '' {p | p.1 ∈ SA ∨ p.2 ∈ SB})
  have hmA : ∀ p, p ∈ Ip ↔ p ∈ Submodule.span ℂ (a '' SA) := fun p => by
    rw [← hA]; rfl
  have hmB : ∀ q, q ∈ Im ↔ q ∈ Submodule.span ℂ (b '' SB) := fun q => by
    rw [← hB]; rfl
  have htopA : ∀ p, p ∈ Submodule.span ℂ (a '' Set.univ) := fun p => by
    rw [Set.image_univ, a.span_eq]; trivial
  have htopB : ∀ q, q ∈ Submodule.span ℂ (b '' Set.univ) := fun q => by
    rw [Set.image_univ, b.span_eq]; trivial
  have hsubA : SA ×ˢ (Set.univ : Set ιB) ⊆ {p | p.1 ∈ SA ∨ p.2 ∈ SB} :=
    fun p hp => Or.inl hp.1
  have hsubB : (Set.univ : Set ιA) ×ˢ SB ⊆ {p | p.1 ∈ SA ∨ p.2 ∈ SB} :=
    fun p hp => Or.inr hp.2
  -- `T` is an ideal
  have hideal : ∀ c t, t ∈ T → c * t ∈ T := by
    intro c t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := ht
      have hc : c ∈ Submodule.span ℂ (Set.range (prodBasis pos a b)) := by
        rw [(prodBasis pos a b).span_eq]; trivial
      induction hc using Submodule.span_induction with
      | mem c hc =>
        obtain ⟨⟨x', y'⟩, rfl⟩ := hc
        have heq : prodBasis pos a b (x', y') * prodBasis pos a b (x, y) =
            inclPlus pos (a x' * a x) * inclMinus pos (b y' * b y) := by
          simp only [prodBasis_apply, map_mul]; ring
        rw [heq]
        rcases hxy with hx | hy
        · refine Submodule.span_mono (Set.image_mono hsubA)
            (mul_mem_span_prodBasis pos a b _ _ ?_ (htopB _))
          rw [← hmA]
          exact Ip.mul_mem_left _ ((hmA _).mpr (Submodule.subset_span ⟨x, hx, rfl⟩))
        · refine Submodule.span_mono (Set.image_mono hsubB)
            (mul_mem_span_prodBasis pos a b _ _ (htopA _) ?_)
          rw [← hmB]
          exact Im.mul_mem_left _ ((hmB _).mpr (Submodule.subset_span ⟨y, hy, rfl⟩))
      | zero => simp
      | add c₁ c₂ _ _ h₁ h₂ => rw [add_mul]; exact T.add_mem h₁ h₂
      | smul r c _ h => rw [smul_mul_assoc]; exact T.smul_mem r h
    | zero => simp
    | add t₁ t₂ _ _ h₁ h₂ => rw [mul_add]; exact T.add_mem h₁ h₂
    | smul r t _ h => rw [mul_smul_comm]; exact T.smul_mem r h
  let J : Ideal (MvPolynomial σ ℂ) :=
    { carrier := T
      add_mem' := T.add_mem
      zero_mem' := T.zero_mem
      smul_mem' := fun c t ht => hideal c t ht }
  apply le_antisymm
  · have hle : extSum pos Ip Im ≤ J := by
      apply sup_le
      · rw [Ideal.map_le_iff_le_comap]
        intro p hp
        have := mul_mem_span_prodBasis pos a b SA Set.univ ((hmA p).mp hp) (htopB 1)
        rw [map_one, mul_one] at this
        exact Submodule.span_mono (Set.image_mono hsubA) this
      · rw [Ideal.map_le_iff_le_comap]
        intro q hq
        have := mul_mem_span_prodBasis pos a b Set.univ SB (htopA 1) ((hmB q).mp hq)
        rw [map_one, one_mul] at this
        exact Submodule.span_mono (Set.image_mono hsubB) this
    exact hle
  · rw [Submodule.span_le]
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    show prodBasis pos a b (x, y) ∈ extSum pos Ip Im
    rw [prodBasis_apply]
    rcases hxy with hx | hy
    · apply Ideal.mul_mem_right
      apply Ideal.mem_sup_left
      exact Ideal.mem_map_of_mem _ ((hmA _).mpr (Submodule.subset_span ⟨x, hx, rfl⟩))
    · apply Ideal.mul_mem_left
      apply Ideal.mem_sup_right
      exact Ideal.mem_map_of_mem _ ((hmB _).mpr (Submodule.subset_span ⟨y, hy, rfl⟩))

end Product

/-- The Hilbert function of `extSum pos I₊ I₋` is the convolution of the Hilbert functions of `I₊`
and `I₋`. The sum has finitely many nonzero terms. -/
theorem hilb_extSum_conv {σ G : Type*} [Fintype σ] [DecidableEq σ] (w : σ → G →₀ ℤ)
    (hw : IsPositiveGrading w) (pos : σ → Bool)
    (Ip : Ideal (MvPolynomial (PlusC pos) ℂ)) (Im : Ideal (MvPolynomial (MinusC pos) ℂ))
    (hIp : IsHomogeneousIdeal (fun m : PlusC pos => w m.1) Ip)
    (hIm : IsHomogeneousIdeal (fun m : MinusC pos => w m.1) Im) (γ : G →₀ ℤ) :
    hilb w (extSum pos Ip Im) γ = ∑ᶠ α, hilb (fun m : PlusC pos => w m.1) Ip α *
        hilb (fun m : MinusC pos => w m.1) Im (γ - α) ∧
      (Function.support fun α => hilb (fun m : PlusC pos => w m.1) Ip α *
        hilb (fun m : MinusC pos => w m.1) Im (γ - α)).Finite := by
  obtain ⟨ιA, a, dA, SA, ha, hSA⟩ := exists_adapted_basis (fun m : PlusC pos => w m.1) Ip hIp
  obtain ⟨ιB, b, dB, SB, hb, hSB⟩ := exists_adapted_basis (fun m : MinusC pos => w m.1) Im hIm
  obtain ⟨χ, hχ⟩ := hw
  have hwP : IsPositiveGrading (fun m : PlusC pos => w m.1) := ⟨χ, fun m => hχ m.1⟩
  have hwM : IsPositiveGrading (fun m : MinusC pos => w m.1) := ⟨χ, fun m => hχ m.1⟩
  have hR : ∀ p : ιA × ιB, prodBasis pos a b p ∈ gradedPiece w (dA p.1 + dB p.2) := by
    rintro ⟨x, y⟩
    rw [prodBasis_apply]
    exact (isWeightedHomogeneous_rename w Subtype.val (ha x)).mul
      (isWeightedHomogeneous_rename w Subtype.val (hb y))
  have hE := extSum_eq_span pos a b Ip Im SA SB hSA hSB
  rw [hilb_eq_ncard w ⟨χ, hχ⟩ _ (prodBasis pos a b) (fun p => dA p.1 + dB p.2) _ hR hE γ]
  simp_rw [hilb_eq_ncard _ hwP _ a dA SA ha hSA, hilb_eq_ncard _ hwM _ b dB SB hb hSB]
  exact ncard_conv dA dB SA SB γ (fiber_finite w ⟨χ, hχ⟩ _ _ hR γ).diff

/-- A sum over the subsets `T ⊆ σ` as a double sum over the subsets `T₊` of the positive and `T₋`
of the negative coordinates, with `T = T₊ ∪ T₋`. -/
theorem sum_powerset_split {σ : Type*} [Fintype σ] [DecidableEq σ] (pos : σ → Bool)
    {M : Type*} [AddCommMonoid M] (F : Finset σ → M) :
    ∑ T ∈ (Finset.univ : Finset σ).powerset, F T =
      ∑ Tp ∈ (Finset.univ : Finset (PlusC pos)).powerset,
        ∑ Tm ∈ (Finset.univ : Finset (MinusC pos)).powerset,
          F (Tp.map (Function.Embedding.subtype _) ∪ Tm.map (Function.Embedding.subtype _)) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun T => (T.subtype (fun m => pos m = true),
      T.subtype (fun m => pos m = false)))
    (fun P => P.1.map (Function.Embedding.subtype _) ∪ P.2.map (Function.Embedding.subtype _))
    (by simp) (by simp) ?_ ?_ ?_
  · intro T _
    ext m
    cases h : pos m <;> simp [h]
  · rintro ⟨Tp, Tm⟩ _
    ext ⟨m, hm⟩
    · simp only [Finset.mem_subtype, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coe_subtype]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact hx
        · exact absurd hm (by simp [x.2])
      · intro h; exact Or.inl ⟨_, h, rfl⟩
    · simp only [Finset.mem_subtype, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coe_subtype]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact absurd hm (by simp [x.2])
        · exact hx
      · intro h; exact Or.inr ⟨_, h, rfl⟩
  · intro T _
    congr 1
    ext m
    cases h : pos m <;> simp [h]

/-- `|T₊ ∪ T₋| = |T₊| + |T₋|`. -/
theorem card_union_split {σ : Type*} [DecidableEq σ] (pos : σ → Bool)
    (Tp : Finset (PlusC pos)) (Tm : Finset (MinusC pos)) :
    (Tp.map (Function.Embedding.subtype _) ∪ Tm.map (Function.Embedding.subtype _)).card =
      Tp.card + Tm.card := by
  rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  rintro _ h1 h2
  simp only [Finset.mem_map, Function.Embedding.coe_subtype] at h1 h2
  obtain ⟨x, _, rfl⟩ := h1
  obtain ⟨y, _, hy⟩ := h2
  have := x.2; have := y.2; rw [hy] at *; simp_all

/-- `∑_{m ∈ T₊ ∪ T₋} f m = ∑_{m ∈ T₊} f m + ∑_{m ∈ T₋} f m`. -/
theorem sum_union_split {σ : Type*} [DecidableEq σ] (pos : σ → Bool) {M : Type*}
    [AddCommMonoid M] (f : σ → M) (Tp : Finset (PlusC pos)) (Tm : Finset (MinusC pos)) :
    ∑ m ∈ Tp.map (Function.Embedding.subtype _) ∪ Tm.map (Function.Embedding.subtype _), f m =
      ∑ m ∈ Tp, f m.1 + ∑ m ∈ Tm, f m.1 := by
  rw [Finset.sum_union, Finset.sum_map, Finset.sum_map]
  · rfl
  rw [Finset.disjoint_left]
  rintro _ h1 h2
  simp only [Finset.mem_map, Function.Embedding.coe_subtype] at h1 h2
  obtain ⟨x, _, rfl⟩ := h1
  obtain ⟨y, _, hy⟩ := h2
  have := x.2; have := y.2; rw [hy] at *; simp_all

/-- If `f` has finite support, so has `α ↦ c f(α - a)`. -/
theorem support_shift_finite {G' R : Type*} [AddCommGroup G'] [Semiring R] {f : G' → R}
    (hf : (Function.support f).Finite) (c : R) (a : G') :
    (Function.support fun α => c * f (α - a)).Finite := by
  apply Set.Finite.subset (hf.preimage (f := fun α => α - a) (sub_left_injective.injOn))
  intro α hα
  exact right_ne_zero_of_mul hα

/-- If the Hilbert function of `E` is the convolution of the Hilbert functions of `I₊` and `I₋`,
then the `K`-polynomial of `E` is the convolution of their `K`-polynomials. -/
theorem kPoly_conv_of_hilb {σ G : Type*} [Fintype σ] [DecidableEq σ] (w : σ → G →₀ ℤ)
    (pos : σ → Bool) (E : Ideal (MvPolynomial σ ℂ))
    (Ip : Ideal (MvPolynomial (PlusC pos) ℂ)) (Im : Ideal (MvPolynomial (MinusC pos) ℂ))
    (hconv : ∀ δ, hilb w E δ = ∑ᶠ α, hilb (fun m : PlusC pos => w m.1) Ip α *
        hilb (fun m : MinusC pos => w m.1) Im (δ - α))
    (hfin : ∀ δ, (Function.support fun α => hilb (fun m : PlusC pos => w m.1) Ip α *
        hilb (fun m : MinusC pos => w m.1) Im (δ - α)).Finite) (γ : G →₀ ℤ) :
    kPoly w E γ = ∑ᶠ α, kPoly (fun m : PlusC pos => w m.1) Ip α *
      kPoly (fun m : MinusC pos => w m.1) Im (γ - α) := by
  set hp := hilb (fun m : PlusC pos => w m.1) Ip
  set hm := hilb (fun m : MinusC pos => w m.1) Im
  -- the integer form of the convolution
  have hconvZ : ∀ δ, (hilb w E δ : ℤ) = ∑ᶠ α, (hp α : ℤ) * (hm (δ - α) : ℤ) := by
    intro δ
    rw [hconv δ]
    have := (Nat.castAddMonoidHom ℤ).map_finsum (hfin δ)
    simpa using this
  have hfinZ : ∀ δ, (Function.support fun α => (hp α : ℤ) * (hm (δ - α) : ℤ)).Finite := by
    intro δ
    refine (hfin δ).subset ?_
    intro α hα
    simp only [Function.mem_support, ne_eq] at hα ⊢
    exact_mod_cast hα
  -- pointwise form of the product of the two `K`-polynomials
  set f : (G →₀ ℤ) → (G →₀ ℤ) → ℤ := fun δ α => (hp α : ℤ) * (hm (δ - α) : ℤ)
  have hterm : ∀ (Tp : Finset (PlusC pos)) (Tm : Finset (MinusC pos)) α,
      (-1) ^ Tp.card * (hp (α - ∑ m ∈ Tp, w m.1) : ℤ) *
        ((-1) ^ Tm.card * (hm (γ - α - ∑ m ∈ Tm, w m.1) : ℤ)) =
      ((-1) ^ Tp.card * (-1) ^ Tm.card) *
        f (γ - (∑ m ∈ Tp, w m.1 + ∑ m ∈ Tm, w m.1)) (α - ∑ m ∈ Tp, w m.1) := by
    intro Tp Tm α
    simp only [f]
    rw [show γ - (∑ m ∈ Tp, w m.1 + ∑ m ∈ Tm, w m.1) - (α - ∑ m ∈ Tp, w m.1) =
      γ - α - ∑ m ∈ Tm, w m.1 by abel]
    ring
  -- left side
  have hL : kPoly w E γ = ∑ Tp ∈ (Finset.univ : Finset (PlusC pos)).powerset,
      ∑ Tm ∈ (Finset.univ : Finset (MinusC pos)).powerset,
        ((-1) ^ Tp.card * (-1) ^ Tm.card) *
          ∑ᶠ α, f (γ - (∑ m ∈ Tp, w m.1 + ∑ m ∈ Tm, w m.1)) α := by
    rw [kPoly, sum_powerset_split pos]
    refine Finset.sum_congr rfl fun Tp _ => Finset.sum_congr rfl fun Tm _ => ?_
    rw [card_union_split, sum_union_split, pow_add, hconvZ]
  -- right side
  have hR : ∑ᶠ α, kPoly (fun m : PlusC pos => w m.1) Ip α *
      kPoly (fun m : MinusC pos => w m.1) Im (γ - α) =
      ∑ Tp ∈ (Finset.univ : Finset (PlusC pos)).powerset,
        ∑ Tm ∈ (Finset.univ : Finset (MinusC pos)).powerset,
          ((-1) ^ Tp.card * (-1) ^ Tm.card) *
            ∑ᶠ α, f (γ - (∑ m ∈ Tp, w m.1 + ∑ m ∈ Tm, w m.1)) α := by
    simp only [kPoly, Finset.sum_mul_sum]
    simp_rw [← Finset.sum_product']
    rw [finsum_sum_comm]
    · refine Finset.sum_congr rfl fun P _ => ?_
      rw [show hilb (fun m : PlusC pos => w m.1) Ip = hp from rfl,
        show hilb (fun m : MinusC pos => w m.1) Im = hm from rfl]
      simp_rw [hterm]
      rw [← mul_finsum]
      congr 1
      exact finsum_comp_equiv (Equiv.subRight (∑ m ∈ P.1, w m.1))
    · intro P _
      rw [show hilb (fun m : PlusC pos => w m.1) Ip = hp from rfl,
        show hilb (fun m : MinusC pos => w m.1) Im = hm from rfl]
      simp_rw [hterm]
      exact support_shift_finite (hfinZ _) _ _
  rw [hL, hR]

/-- `lin (α + β) = lin α + lin β`. -/
theorem lin_add {G : Type*} (α β : G →₀ ℤ) : lin (α + β) = lin α + lin β := by
  unfold lin
  rw [Finsupp.sum_add_index']
  · intro b; simp
  · intro b k₁ k₂; push_cast; rw [map_add]; ring

open Classical in
/-- The value of `mdeg` as a function of the sequence of moments. -/
noncomputable def mdegOf {G : Type*} (M : ℕ → MvPolynomial G ℚ) : MvPolynomial G ℚ :=
  if h : ∃ k, M k ≠ 0 then ((-1 : ℚ) ^ Nat.find h / (Nat.find h).factorial) • M (Nat.find h)
  else 0

/-- `mdeg w I` is `mdegOf` of the moments of `I`. -/
theorem mdeg_eq_mdegOf {σ G : Type*} [Fintype σ] [DecidableEq σ] (w : σ → G →₀ ℤ)
    (I : Ideal (MvPolynomial σ ℂ)) : mdeg w I = mdegOf (kMoment w I) := rfl

/-- If `M k = ∑_j C(k, j) M₊(j) M₋(k - j)` for every `k`, then
`mdegOf M = mdegOf M₊ · mdegOf M₋`. -/
theorem mdegOf_conv {G : Type*} (M Mp Mm : ℕ → MvPolynomial G ℚ)
    (hM : ∀ k, M k = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) • (Mp j * Mm (k - j))) :
    mdegOf M = mdegOf Mp * mdegOf Mm := by
  by_cases hp : ∃ k, Mp k ≠ 0
  · by_cases hm : ∃ k, Mm k ≠ 0
    · classical
      set cp := Nat.find hp with hcp
      set cm := Nat.find hm with hcm
      have hlowp : ∀ j < cp, Mp j = 0 := fun j hj => by simpa using Nat.find_min hp hj
      have hlowm : ∀ j < cm, Mm j = 0 := fun j hj => by simpa using Nat.find_min hm hj
      have hzero : ∀ k < cp + cm, M k = 0 := by
        intro k hk
        rw [hM]
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_range] at hj
        by_cases hjp : j < cp
        · rw [hlowp j hjp]; simp
        · rw [hlowm (k - j) (by omega)]; simp
      have htop : M (cp + cm) = ((cp + cm).choose cp : ℚ) • (Mp cp * Mm cm) := by
        rw [hM, Finset.sum_eq_single cp]
        · rw [Nat.add_sub_cancel_left]
        · intro j hj hne
          rw [Finset.mem_range] at hj
          rcases lt_or_gt_of_ne hne with h | h
          · rw [hlowp j h]; simp
          · rw [hlowm (cp + cm - j) (by omega)]; simp
        · intro h; exfalso; rw [Finset.mem_range] at h; omega
      have hne : M (cp + cm) ≠ 0 := by
        rw [htop]
        refine smul_ne_zero ?_ (mul_ne_zero (Nat.find_spec hp) (Nat.find_spec hm))
        exact Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right _ _)).ne'
      have hex : ∃ k, M k ≠ 0 := ⟨_, hne⟩
      have hfind : Nat.find hex = cp + cm := by
        rw [Nat.find_eq_iff]
        exact ⟨hne, fun n hn => by simpa using hzero n hn⟩
      rw [mdegOf, dif_pos hex, mdegOf, dif_pos hp, mdegOf, dif_pos hm, hfind, htop, smul_smul,
        smul_mul_smul_comm, ← hcp, ← hcm]
      congr 1
      have hfac := Nat.add_choose_mul_factorial_mul_factorial cm cp
      rw [add_comm cm cp] at hfac
      have hfacQ : ((cp + cm).choose cp : ℚ) * (cm.factorial : ℚ) * (cp.factorial : ℚ) =
          ((cp + cm).factorial : ℚ) := by exact_mod_cast hfac
      have h1 : (cp.factorial : ℚ) ≠ 0 := by positivity
      have h2 : (cm.factorial : ℚ) ≠ 0 := by positivity
      have h4 : ((cp + cm).choose cp : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right _ _)).ne'
      rw [← hfacQ, pow_add]
      field_simp
    · push_neg at hm
      have h0 : ∀ k, M k = 0 := by
        intro k; rw [hM]; exact Finset.sum_eq_zero fun j _ => by rw [hm]; simp
      have hM0 : ¬ ∃ k, M k ≠ 0 := by push_neg; exact h0
      have hm0 : ¬ ∃ k, Mm k ≠ 0 := by push_neg; exact hm
      simp only [mdegOf, dif_neg hM0, dif_neg hm0, mul_zero]
  · push_neg at hp
    have h0 : ∀ k, M k = 0 := by
      intro k; rw [hM]; exact Finset.sum_eq_zero fun j _ => by rw [hp]; simp
    have hM0 : ¬ ∃ k, M k ≠ 0 := by push_neg; exact h0
    have hp0 : ¬ ∃ k, Mp k ≠ 0 := by push_neg; exact hp
    simp only [mdegOf, dif_neg hM0, dif_neg hp0, zero_mul]

/-- The moments of `I` as sums over a finite set containing the support of the `K`-polynomial. -/
theorem kMoment_eq_sum {σ G : Type*} [Fintype σ] [DecidableEq σ] (w : σ → G →₀ ℤ)
    (I : Ideal (MvPolynomial σ ℂ)) (S : Finset (G →₀ ℤ))
    (hS : Function.support (kPoly w I) ⊆ ↑S) (k : ℕ) :
    kMoment w I k = ∑ α ∈ S, (kPoly w I α : ℚ) • lin α ^ k := by
  rw [kMoment, finsum_eq_sum_of_support_subset]
  intro α hα
  apply hS
  intro h
  apply hα
  simp [h]

/-- If the `K`-polynomial of `E` is the convolution of the finitely supported `K`-polynomials of
`I₊` and `I₋`, then `M_E(k) = ∑_j C(k, j) M₊(j) M₋(k - j)` for the moments. -/
theorem kMoment_conv {σ σp σm G : Type*} [Fintype σ] [DecidableEq σ] [Fintype σp]
    [DecidableEq σp] [Fintype σm] [DecidableEq σm]
    (w : σ → G →₀ ℤ) (wp : σp → G →₀ ℤ) (wm : σm → G →₀ ℤ) (E : Ideal (MvPolynomial σ ℂ))
    (Ip : Ideal (MvPolynomial σp ℂ)) (Im : Ideal (MvPolynomial σm ℂ))
    (hK : ∀ γ, kPoly w E γ = ∑ᶠ α, kPoly wp Ip α * kPoly wm Im (γ - α))
    (hfp : (Function.support (kPoly wp Ip)).Finite)
    (hfm : (Function.support (kPoly wm Im)).Finite) (k : ℕ) :
    kMoment w E k = ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℚ) • (kMoment wp Ip j * kMoment wm Im (k - j)) := by
  classical
  set Kp := kPoly wp Ip
  set Km := kPoly wm Im
  set Sp := hfp.toFinset
  set Sm := hfm.toFinset
  have hSp : Function.support Kp ⊆ ↑Sp := by simp [Sp]
  have hSm : Function.support Km ⊆ ↑Sm := by simp [Sm]
  have hKfin : ∀ γ, kPoly w E γ = ∑ α ∈ Sp, Kp α * Km (γ - α) := by
    intro γ
    rw [hK, finsum_eq_sum_of_support_subset]
    intro α hα
    exact hSp (left_ne_zero_of_mul hα)
  set Sg := (Sp ×ˢ Sm).image (fun p => p.1 + p.2)
  have hmemSg : ∀ α β, α ∈ Sp → β ∈ Sm → α + β ∈ Sg := fun α β hα hβ =>
    Finset.mem_image.mpr ⟨(α, β), Finset.mem_product.mpr ⟨hα, hβ⟩, rfl⟩
  have hSg : Function.support (kPoly w E) ⊆ ↑Sg := by
    intro γ hγ
    rw [Function.mem_support, hKfin] at hγ
    obtain ⟨α, hα, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
    have h2 : γ - α ∈ Sm := hSm (right_ne_zero_of_mul hne)
    have := hmemSg α (γ - α) hα h2
    rwa [add_sub_cancel] at this
  -- the moment of the product as a double sum
  have hdouble : kMoment w E k =
      ∑ α ∈ Sp, ∑ β ∈ Sm, ((Kp α : ℚ) * Km β) • (lin α + lin β) ^ k := by
    rw [kMoment_eq_sum w E Sg hSg]
    simp_rw [hKfin, Int.cast_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α hα => ?_
    set g : (G →₀ ℤ) → MvPolynomial G ℚ :=
      fun γ => ((Kp α * Km (γ - α) : ℤ) : ℚ) • lin γ ^ k
    have hg1 : Function.support g ⊆ ↑Sg := by
      intro γ hγ
      have hne : Km (γ - α) ≠ 0 := by
        intro h; apply hγ; simp [g, h]
      have := hmemSg α (γ - α) hα (hSm hne)
      rwa [add_sub_cancel] at this
    have hg2 : Function.support (fun β => g (α + β)) ⊆ ↑Sm := by
      intro β hβ
      apply hSm
      intro h; apply hβ; simp [g, h]
    rw [← finsum_eq_sum_of_support_subset g hg1, ← finsum_comp_equiv (Equiv.addLeft α)]
    simp only [Equiv.coe_addLeft]
    rw [finsum_eq_sum_of_support_subset _ hg2]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp [g, lin_add]
  rw [hdouble]
  simp_rw [kMoment_eq_sum wp Ip Sp hSp, kMoment_eq_sum wm Im Sm hSm]
  simp_rw [Finset.sum_mul_sum, Finset.smul_sum, add_pow, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_eq_C_mul, map_mul, map_natCast]
  ring

end ProductAux

end Geo
