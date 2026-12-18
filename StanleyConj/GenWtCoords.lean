import StanleyConj.WGAGraded
import StanleyConj.WGACor44Basis
import StanleyConj.GenLinearCone

/-!
# Changes of coordinates given by bases of weight vectors

A linear form on `ℂ^σ` is written `linForm c = ∑_v c_v X_v` for its coefficient vector
`c : σ → ℂ`. A coordinate `v` has the weight `w v`, and `c` is a weight vector of weight `γ` when it
lies in `WGA.wtPiece w γ`. This file proves the linear algebra used to change the coordinates of a
tangent space (step 3 of the construction in `notes/geometric_symmetries/equivariant_macdonald.md`, §6.3).

* `basisAlgEquiv`: a basis `b` of `ℂ^σ` gives the algebra isomorphism `ℂ[κ] ≅ ℂ[σ]` sending the
  variable `k` to `linForm (b k)`. For a basis of weight vectors it and its inverse send each
  variable to a homogeneous linear form (`basisAlgEquiv_hom`, `basisAlgEquiv_symm_hom`).
* `exists_basis_extend`: a linearly independent family extends to a basis by coordinate vectors.
* `map_weights_eq`: the weights of a basis of weight vectors are the weights of the coordinates,
  with multiplicity.
* `exists_linear_wtBasis`: the linear forms of a homogeneous ideal have a basis of weight vectors.

The file is elementary and uses no external source.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace WtCoords

noncomputable section

set_option linter.unusedSectionVars false

variable {σ κ : Type*}

/-! ## Linear forms -/

/-- The linear form `∑_v c_v X_v` with coefficient vector `c`. -/
def linForm [Fintype σ] (c : σ → ℂ) : MvPolynomial σ ℂ := ∑ v, C (c v) * X v

/-- `linForm` as a linear map. -/
def linFormₗ [Fintype σ] : (σ → ℂ) →ₗ[ℂ] MvPolynomial σ ℂ where
  toFun := linForm
  map_add' c d := by
    simp only [linForm, Pi.add_apply, C_add, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [linForm, Pi.smul_apply, smul_eq_mul, C_mul, RingHom.id_apply, Finset.smul_sum,
      smul_eq_C_mul, mul_assoc]

theorem linFormₗ_apply [Fintype σ] (c : σ → ℂ) : linFormₗ c = linForm c := rfl

theorem linForm_single [Fintype σ] [DecidableEq σ] (v : σ) :
    linForm (Pi.single v (1 : ℂ)) = X v := by
  rw [linForm, Finset.sum_eq_single v]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

theorem coeff_linForm [Fintype σ] [DecidableEq σ] (c : σ → ℂ) (v : σ) :
    coeff (Finsupp.single v 1) (linForm c) = c v := by
  simp only [linForm, coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff]
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

theorem linForm_isHomogeneous [Fintype σ] (c : σ → ℂ) : (linForm c).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun v _ => isHomogeneous_C_mul_X _ v

/-- Every linear form is `linForm` of its coefficients. -/
theorem linForm_coeff [Fintype σ] [DecidableEq σ] {f : MvPolynomial σ ℂ} (hf : f.IsHomogeneous 1) :
    linForm (fun v => coeff (Finsupp.single v 1) f) = f :=
  (LinCone.eq_sum_of_isHomogeneous_one hf).symm

theorem linForm_injective [Fintype σ] [DecidableEq σ] :
    Function.Injective (linForm : (σ → ℂ) → MvPolynomial σ ℂ) := fun c d h => by
  funext v
  rw [← coeff_linForm c v, h, coeff_linForm]

/-- The linear form of a weight vector is homogeneous. -/
theorem isWeightedHomogeneous_linForm [Fintype σ] {w : σ → TBasis →₀ ℤ} {γ : TBasis →₀ ℤ}
    {c : σ → ℂ} (hc : c ∈ WGA.wtPiece w γ) : IsWeightedHomogeneous w (linForm c) γ := by
  refine IsWeightedHomogeneous.sum _ _ _ fun v _ => ?_
  by_cases hv : w v = γ
  · have h := (isWeightedHomogeneous_C w (c v)).mul (isWeightedHomogeneous_X ℂ w v)
    rwa [zero_add, hv] at h
  · rw [hc v hv, C_0, zero_mul]
    exact isWeightedHomogeneous_zero _ _ _

/-- A substitution of linear forms into a linear form. -/
theorem aeval_linForm [Fintype σ] [Fintype κ] (u : κ → σ → ℂ) (c : κ → ℂ) :
    aeval (fun k => linForm (u k)) (linForm c) = linForm (∑ k, c k • u k) := by
  rw [← linFormₗ_apply (∑ k, c k • u k), map_sum]
  simp only [linForm, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, map_smul,
    linFormₗ_apply, smul_eq_C_mul]

/-! ## The change of coordinates of a basis -/

variable [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

/-- **The change of coordinates of a basis** `b` of `ℂ^σ`: the algebra isomorphism `ℂ[κ] ≅ ℂ[σ]`
sending the variable `k` to `linForm (b k)`. Its inverse sends `X_v` to the linear form of the
coordinates of the basis vector `e_v` in `b`. -/
def basisAlgEquiv (b : Module.Basis κ ℂ (σ → ℂ)) : MvPolynomial κ ℂ ≃ₐ[ℂ] MvPolynomial σ ℂ :=
  AlgEquiv.ofAlgHom (aeval fun k => linForm (b k))
    (aeval fun v => linForm (b.repr (Pi.single v 1) : κ → ℂ))
    (MvPolynomial.algHom_ext fun v => by
      rw [AlgHom.comp_apply, aeval_X, aeval_linForm, b.sum_repr, linForm_single,
        AlgHom.id_apply])
    (MvPolynomial.algHom_ext fun k => by
      rw [AlgHom.comp_apply, aeval_X, aeval_linForm, AlgHom.id_apply]
      have h : ∑ v, b k v • (b.repr (Pi.single v 1) : κ → ℂ) = Pi.single k 1 := by
        have e : ∑ v, b k v • (b.repr (Pi.single v 1) : κ → ℂ) =
            (b.repr (∑ v, b k v • Pi.single v (1 : ℂ)) : κ → ℂ) := by
          rw [map_sum]
          simp only [map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul]
        have e2 : ∑ v, b k v • Pi.single v (1 : ℂ) = b k := by
          funext u
          simp [Finset.sum_apply, Pi.single_apply]
        rw [e, e2, b.repr_self]
        funext j
        simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
      rw [h, linForm_single])

theorem basisAlgEquiv_X (b : Module.Basis κ ℂ (σ → ℂ)) (k : κ) :
    basisAlgEquiv b (X k) = linForm (b k) := by
  simp [basisAlgEquiv]

theorem basisAlgEquiv_symm_X (b : Module.Basis κ ℂ (σ → ℂ)) (v : σ) :
    (basisAlgEquiv b).symm (X v) = linForm (b.repr (Pi.single v 1) : κ → ℂ) := by
  simp [basisAlgEquiv]

variable {w : σ → TBasis →₀ ℤ} {w' : κ → TBasis →₀ ℤ}

/-- For a basis of weight vectors, the change of coordinates sends the variable `k` to a linear
form of the weight `w' k`. -/
theorem basisAlgEquiv_hom (b : Module.Basis κ ℂ (σ → ℂ)) (hb : ∀ k, b k ∈ WGA.wtPiece w (w' k))
    (k : κ) : IsWeightedHomogeneous w (basisAlgEquiv b (X k)) (w' k) := by
  rw [basisAlgEquiv_X]
  exact isWeightedHomogeneous_linForm (hb k)

/-- The coordinates in a basis of weight vectors of a vector of weight `γ` vanish off the basis
vectors of weight `γ`. -/
theorem repr_eq_zero_of_ne (b : Module.Basis κ ℂ (σ → ℂ)) (hb : ∀ k, b k ∈ WGA.wtPiece w (w' k))
    {γ : TBasis →₀ ℤ} {x : σ → ℂ} (hx : x ∈ WGA.wtPiece w γ) {k : κ} (hk : w' k ≠ γ) :
    b.repr x k = 0 := by
  have hsum : ∑ j, (if w' j = γ then b.repr x j else 0) • b j = x := by
    have h := congrArg (WGA.wtProj w γ) (b.sum_repr x)
    rw [WGA.wtProj_of_mem hx, map_sum] at h
    calc _ = ∑ j, WGA.wtProj w γ (b.repr x j • b j) := Finset.sum_congr rfl fun j _ => by
          rw [map_smul]
          split_ifs with hj
          · rw [WGA.wtProj_of_mem (by rw [← hj]; exact hb j)]
          · rw [WGA.wtProj_of_mem_ne (hb j) hj, smul_zero, zero_smul]
      _ = x := h
  have h := congrArg (fun y => (b.repr y : κ → ℂ) k) hsum
  simp only [b.repr_sum_self] at h
  rw [← h, ite_eq_right_of_eq_false _ _ (eq_false hk)]

/-- For a basis of weight vectors, the inverse change of coordinates sends the variable `v` to a
linear form of the weight `w v`. -/
theorem basisAlgEquiv_symm_hom (b : Module.Basis κ ℂ (σ → ℂ))
    (hb : ∀ k, b k ∈ WGA.wtPiece w (w' k)) (v : σ) :
    IsWeightedHomogeneous w' ((basisAlgEquiv b).symm (X v)) (w v) := by
  rw [basisAlgEquiv_symm_X]
  refine isWeightedHomogeneous_linForm fun k hk => ?_
  refine repr_eq_zero_of_ne b hb (γ := w v) (fun u hu => ?_) hk
  have huv : u ≠ v := fun h => hu (by rw [h])
  simp [huv]

/-! ## Weights of a basis of weight vectors -/

/-- The basis vectors of weight `γ` span the vectors of weight `γ`. -/
theorem span_wt_eq (b : Module.Basis κ ℂ (σ → ℂ)) (hb : ∀ k, b k ∈ WGA.wtPiece w (w' k))
    (γ : TBasis →₀ ℤ) :
    Submodule.span ℂ (Set.range fun k : {k // w' k = γ} => b k) = WGA.wtPiece w γ := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx => ?_
  · rintro _ ⟨⟨k, hk⟩, rfl⟩
    subst hk
    exact hb k
  · have hx' : x = ∑ k : {k // w' k = γ}, b.repr x k • b k := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun k => w' k = γ) (by simp)
        (fun k => b.repr x k • b k), Finset.sum_filter]
      conv_lhs => rw [← b.sum_repr x]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · rfl
      · rw [repr_eq_zero_of_ne b hb hx hk, zero_smul]
    rw [hx']
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The dimension of the vectors of weight `γ` is the number of basis vectors of weight `γ`. -/
theorem finrank_wtPiece_eq (b : Module.Basis κ ℂ (σ → ℂ)) (hb : ∀ k, b k ∈ WGA.wtPiece w (w' k))
    (γ : TBasis →₀ ℤ) :
    Module.finrank ℂ (WGA.wtPiece w γ) = Fintype.card {k // w' k = γ} := by
  rw [← span_wt_eq b hb γ]
  exact finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)

omit [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] in
private theorem card_filter_eq {ι : Type*} [Fintype ι] (f : ι → TBasis →₀ ℤ) (γ : TBasis →₀ ℤ) :
    Multiset.card (Multiset.filter (fun a => γ = f a) (Finset.univ : Finset ι).val) =
      (Finset.univ.filter fun a => f a = γ).card := by
  rw [Finset.card, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun a _ => eq_comm

/-- **The weights of a basis of weight vectors** are the weights of the coordinates, with
multiplicity. -/
theorem map_weights_eq (b : Module.Basis κ ℂ (σ → ℂ)) (hb : ∀ k, b k ∈ WGA.wtPiece w (w' k)) :
    (Finset.univ : Finset κ).val.map w' = (Finset.univ : Finset σ).val.map w := by
  ext γ
  have h1 := finrank_wtPiece_eq b hb γ
  have h2 := finrank_wtPiece_eq (Pi.basisFun ℂ σ) (w' := w) (fun v u hu => by
    have huv : u ≠ v := fun h => hu (by rw [h])
    simp [huv]) γ
  rw [h1, Fintype.card_subtype, Fintype.card_subtype] at h2
  rw [Multiset.count_map, Multiset.count_map]
  rw [card_filter_eq, card_filter_eq]
  exact h2

/-! ## Extending a family of vectors -/

/-- **A linearly independent family extends to a basis by coordinate vectors.** -/
theorem exists_basis_extend (u : κ → σ → ℂ) (hu : LinearIndependent ℂ u) :
    ∃ (W : Finset σ) (b : Module.Basis (κ ⊕ W) ℂ (σ → ℂ)),
      (∀ k, b (Sum.inl k) = u k) ∧ ∀ v : W, b (Sum.inr v) = Pi.single (v : σ) 1 := by
  classical
  let f : κ ⊕ σ → σ → ℂ := Sum.elim u fun v => Pi.single v 1
  have hs : LinearIndepOn ℂ f (Set.range Sum.inl) := by
    rw [linearIndepOn_range_iff Sum.inl_injective]
    exact hu
  obtain ⟨B, -, hsB, hspan, hB⟩ := exists_linearIndepOn_extension hs (Set.subset_univ _)
  let W : Finset σ := Finset.univ.filter fun v => Sum.inr v ∈ B
  let g : κ ⊕ W → κ ⊕ σ := Sum.elim Sum.inl fun v => Sum.inr (v : σ)
  have hg : Function.Injective g := by
    rintro (a | ⟨a, ha⟩) (c | ⟨c, hc⟩) h
    · simp only [g, Sum.elim_inl, Sum.inl.injEq] at h
      rw [h]
    · simp [g] at h
    · simp [g] at h
    · simp only [g, Sum.elim_inr, Sum.inr.injEq] at h
      subst h
      rfl
  have hrange : Set.range g = B := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rcases y with y | ⟨v, hv⟩
      · exact hsB ⟨y, rfl⟩
      · exact (Finset.mem_filter.mp hv).2
    · intro hx
      rcases x with y | v
      · exact ⟨Sum.inl y, rfl⟩
      · exact ⟨Sum.inr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩, rfl⟩
  have hli : LinearIndependent ℂ (f ∘ g) := by
    rw [← linearIndepOn_range_iff hg, hrange]
    exact hB
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range (f ∘ g)) := by
    rw [Set.range_comp, hrange]
    intro x _
    have hx : x = ∑ v, x v • f (Sum.inr v) := by
      funext u
      simp [f, Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun v _ =>
      Submodule.smul_mem _ _ (hspan ⟨Sum.inr v, Set.mem_univ _, rfl⟩)
  refine ⟨W, Module.Basis.mk hli hsp, fun k => ?_, fun v => ?_⟩
  · rw [Module.Basis.mk_apply]; rfl
  · rw [Module.Basis.mk_apply]; rfl

/-! ## Linear forms of a homogeneous ideal -/

/-- **The linear forms of a homogeneous ideal have a basis of weight vectors.** For an ideal `I`
homogeneous for `w`, there are weight vectors `e_k` of weights `L k` whose linear forms lie in `I`,
are linearly independent and span the linear forms of `I`. -/
theorem exists_linear_wtBasis {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → TBasis →₀ ℤ)
    (I : Ideal (MvPolynomial ι ℂ)) (hI : IsHomogeneousIdeal w I) :
    ∃ (N : ℕ) (e : Fin N → ι → ℂ) (L : Fin N → TBasis →₀ ℤ),
      (∀ k, linForm (e k) ∈ I) ∧ (∀ k, e k ∈ WGA.wtPiece w (L k)) ∧ LinearIndependent ℂ e ∧
        ∀ c : ι → ℂ, linForm c ∈ I → c ∈ Submodule.span ℂ (Set.range e) := by
  let V : Submodule ℂ (ι → ℂ) := (I.restrictScalars ℂ).comap linFormₗ
  have hV : WGA.IsWtHom w V := by
    intro γ c hc
    show linForm _ ∈ I
    have h : linForm (WGA.wtProj w γ c) = weightedHomogeneousComponent w γ (linForm c) := by
      simp only [linForm, map_sum, weightedHomogeneousComponent_C_mul, WGA.wtProj_apply]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_X ℂ w v)]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
    rw [h]
    exact hI _ hc γ
  obtain ⟨N, -⟩ : ∃ N, Module.finrank ℂ V = N := ⟨_, rfl⟩
  obtain ⟨e, L, heV, heL, -, hli, hspan, -⟩ := WGA.Cor44.exists_wtBasis w V hV _ rfl
  refine ⟨_, e, L, heV, heL, ?_, fun c hc => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    exact fun g hg => congrFun (hli g hg)
  · obtain ⟨g, rfl⟩ := hspan c hc
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

end

end WtCoords

end UnionCorr
