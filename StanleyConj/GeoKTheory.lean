import StanleyConj.GeoProduct

/-!
# General facts on `K`-polynomials

Facts on the Hilbert function `hilb` and the `K`-polynomial `𝒦` of `GeoMultidegree.lean`: the
image of `𝒦` under a homomorphism of the grading group, the slice at a nonzerodivisor coordinate,
the graph of a polynomial map, `𝒦(I + (f))` for a nonzerodivisor `f`, and invariance under graded
automorphisms. They are used by the walls of the `K`-polynomial (`GeoKWalls*.lean`). They are the
facts (K1), (K3) and Lemma 17.1 of `stanley/hidden_structure_2/positivity_notes.md` §17. They are
proved here from the definitions, by dimensions of graded pieces.

**Sources.** `positivity_notes.md` §17 (final, 6 December 2026), which is ours and unpublished.
None of the facts is an external result.

* `kPush ρ w I`: the image of the `K`-polynomial under a homomorphism `ρ` of the grading group,
  `δ ↦ Σ_{ρ γ = δ} 𝒦_γ`. For `ρ` with kernel `ℤ w_m` this is "`𝒦` modulo `1 - e^{w_m}`".
* `oneSubProdF s v`: the coefficients of `∏_{i ∈ s} (1 - e^{v i})`.
* `sliceIdeal m I`: the image of `I` under `z_m ↦ 1`, the ideal of the slice `Z_m`.
* `kPush_slice` (Lemma 17.1): if `z_m` is a nonzerodivisor on `ℂ[z]/I`, `ρ(w_m) = 0` and the
  grading `ρ ∘ w` of the other coordinates is positive, then `kPush ρ w I` is the `K`-polynomial of
  the slice for the grading `ρ ∘ w`.
* `kPoly_ker_graph`: the kernel of the map `z_x ↦ z_x` (free `x`), `z_x ↦ p_x` (eliminated `x`),
  with `p_x` a polynomial in the free coordinates of degree `w_x`, has `K`-polynomial
  `∏_{x eliminated} (1 - e^{w_x})`.
* `kPoly_sup_span` (K1): for a homogeneous nonzerodivisor `f` of degree `d` on `ℂ[z]/I`,
  `𝒦(I + (f)) = (1 - e^{d}) 𝒦(I)`.
* `hilb_map_algEquiv` (K3): a graded automorphism preserves the Hilbert function.

The product formula (K2) for Hilbert functions is `ProductAux.hilb_extSum_conv` in
`GeoProduct.lean`.

## Proofs in this file (namespace `KTheory`)

* (K3): `φ` commutes with the homogeneous components (`component_map`), so it restricts to an
  automorphism of each graded piece that maps `I` onto `φ(I)`.
* (K1): `hilb_sup_span`. Multiplication by `f` maps the degree-`(δ - d)` piece onto
  `((I + (f)) ∩ S_δ)/(I ∩ S_δ)`, with kernel `I ∩ S_{δ-d}` because `f` is a nonzerodivisor.
* Graph: on each graded piece the map is onto the graded piece of the polynomial ring in the free
  coordinates (`graphMap_rename`), so `hilb` counts the monomials in the free coordinates
  (`hilb_ker_graph`). The alternating sum of this count over the free coordinates is the
  indicator function of `0` (`altSum_graphCount`, `graphCount_of_forall`).
* Lemma 17.1: fix `χ` positive on every weight, `c = χ(w_m)` and a class `δ'`. For `K ∈ ℤ` let
  `U_K` be the span of the monomials of `ρ`-degree `δ'` and `χ`-degree in `(K - c, K]`
  (`winSub`, `winE`). The substitution `z_m ↦ 1` maps `U_K` to the degree-`δ'` piece of the slice
  ring. An element of `U_K` whose image lies in the slice ideal lies in `I`
  (`mem_of_sliceMap_mem`: homogenize with `liftN`, then cancel a power of `z_m`). For `K ≥ K₀`,
  with `K₀` from `exists_lift_bound`, every element of that piece is an image
  (`liftN_mem_winSub`). So for `K ≥ K₀` the Hilbert function of `I` summed over the window
  `(K - c, K]` of the class is the Hilbert function of the slice (`window_eq`). In `χ`-degree at
  least `K₀ + c`, every polynomial of the class lies in `I + (z_m)` (`hilb_sup_X_eq_zero`). With
  (K1) for `f = z_m` this gives `Σ_{ρ γ = δ'} hilb(I + (z_m))(γ) = hilb(sliceIdeal m I)(δ')`
  with finitely many nonzero terms (`slice_class_sum`), and the alternating sum over the
  coordinates other than `m` gives the lemma. `kPoly_support_finite` is not used.
-/

open MvPolynomial

namespace Geo

noncomputable section

variable {σ G : Type*} [Fintype σ] [DecidableEq σ]

/-- The image of the `K`-polynomial under a homomorphism `ρ`: `δ ↦ Σ_{ρ γ = δ} 𝒦_γ`. -/
def kPush {M : Type*} [AddCommGroup M] (ρ : (G →₀ ℤ) →+ M) (w : σ → G →₀ ℤ)
    (I : Ideal (MvPolynomial σ ℂ)) (δ : M) : ℤ :=
  ∑ᶠ (γ : G →₀ ℤ) (_ : ρ γ = δ), kPoly w I γ

/-- The coefficients of `∏_{i ∈ s} (1 - e^{v i})`: the coefficient of `e^δ` is
`Σ_{T ⊆ s, Σ_{i ∈ T} v i = δ} (-1)^{|T|}`. -/
def oneSubProdF [DecidableEq G] {ι : Type*} (s : Finset ι) (v : ι → G →₀ ℤ) (δ : G →₀ ℤ) : ℤ :=
  ∑ T ∈ s.powerset, (-1) ^ T.card * if ∑ i ∈ T, v i = δ then 1 else 0

/-- The substitution `z_m ↦ 1`. -/
def sliceMap (m : σ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial {x : σ // x ≠ m} ℂ :=
  aeval fun x => if h : x = m then 1 else X ⟨x, h⟩

/-- The ideal of the slice `Z_m = {v : e_m + v ∈ Z}`: the image of `I` under `z_m ↦ 1`. -/
def sliceIdeal (m : σ) (I : Ideal (MvPolynomial σ ℂ)) : Ideal (MvPolynomial {x : σ // x ≠ m} ℂ) :=
  I.map (sliceMap m)

namespace KTheory

section Components

/-- A linear map that preserves the degree of homogeneous polynomials commutes with the
homogeneous components. -/
theorem component_map {τ τ' M : Type*} [AddCommMonoid M] (w : τ → M) (w' : τ' → M)
    (L : MvPolynomial τ ℂ →ₗ[ℂ] MvPolynomial τ' ℂ)
    (hL : ∀ ε f, IsWeightedHomogeneous w f ε → IsWeightedHomogeneous w' (L f) ε)
    (f : MvPolynomial τ ℂ) (γ : M) :
    weightedHomogeneousComponent w' γ (L f) = L (weightedHomogeneousComponent w γ f) := by
  classical
  have hfin := weightedHomogeneousComponent_finsupp (w := w) f
  conv_lhs => rw [← finsum_weightedHomogeneousComponent w f, finsum_eq_sum _ hfin, map_sum,
    map_sum]
  rw [Finset.sum_eq_single γ]
  · exact IsWeightedHomogeneous.weightedHomogeneousComponent_same
      (hL _ _ (weightedHomogeneousComponent_isWeightedHomogeneous _ _))
  · intro ε _ hne
    exact IsWeightedHomogeneous.weightedHomogeneousComponent_ne _
      (hL _ _ (weightedHomogeneousComponent_isWeightedHomogeneous _ _)) (Ne.symm hne)
  · intro hγ
    have hγ0 : weightedHomogeneousComponent w γ f = 0 := by
      by_contra h; exact hγ ((Set.Finite.mem_toFinset hfin).mpr h)
    rw [hγ0, map_zero, map_zero]

omit [Fintype σ] [DecidableEq σ] in
/-- The degree-`δ` component of `a f`, for `f` homogeneous of degree `d`, is the degree-`(δ - d)`
component of `a` times `f`. -/
theorem component_mul_right (w : σ → G →₀ ℤ) {f : MvPolynomial σ ℂ} {d : G →₀ ℤ}
    (hf : IsWeightedHomogeneous w f d) (a : MvPolynomial σ ℂ) (δ : G →₀ ℤ) :
    weightedHomogeneousComponent w δ (a * f) = weightedHomogeneousComponent w (δ - d) a * f := by
  classical
  letI := weightedGradedAlgebra ℂ w
  have h := DirectSum.coe_decompose_mul_add_of_right_mem (weightedHomogeneousSubmodule ℂ w)
    (i := δ - d) (a := a) (b := f) hf
  rw [sub_add_cancel] at h
  have e1 : ∀ (p : MvPolynomial σ ℂ) (γ : G →₀ ℤ),
      (DirectSum.decompose (weightedHomogeneousSubmodule ℂ w) p γ : MvPolynomial σ ℂ) =
        weightedHomogeneousComponent w γ p :=
    fun p γ => weightedDecomposition.decompose'_apply ℂ w p γ
  rw [e1, e1] at h
  exact h

omit [DecidableEq σ] in
/-- The Hilbert function of `I + (f)` for a homogeneous nonzerodivisor `f` of degree `d`:
`hilb(I + (f))(δ) = hilb I δ - hilb I (δ - d)`. -/
theorem hilb_sup_span (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) (f : MvPolynomial σ ℂ)
    (d : G →₀ ℤ) (hf : IsWeightedHomogeneous w f d) (hnzd : ∀ g, f * g ∈ I → g ∈ I)
    (δ : G →₀ ℤ) :
    hilb w (I ⊔ Ideal.span {f}) δ + hilb w I (δ - d) = hilb w I δ := by
  set P := gradedPiece w δ
  set P' := gradedPiece w (δ - d)
  haveI : Module.Finite ℂ P := ProductAux.gradedPiece_finite w hw δ
  haveI : Module.Finite ℂ P' := ProductAux.gradedPiece_finite w hw (δ - d)
  set A := (I.restrictScalars ℂ).comap P.subtype
  set B := ((I ⊔ Ideal.span {f}).restrictScalars ℂ).comap P.subtype
  have hAB : A ≤ B := fun x hx => Ideal.mem_sup_left hx
  have hmul : ∀ h ∈ P', f * h ∈ P := by
    intro h hh
    have := hf.mul hh
    rwa [add_sub_cancel] at this
  let μ : P' →ₗ[ℂ] P :=
    { toFun := fun h => ⟨f * h, hmul h h.2⟩
      map_add' := fun x y => by ext; simp [mul_add]
      map_smul' := fun c x => by ext; simp }
  let ψ : P' →ₗ[ℂ] P ⧸ A := A.mkQ ∘ₗ μ
  have hker : LinearMap.ker ψ = (I.restrictScalars ℂ).comap P'.subtype := by
    ext h
    simp only [ψ, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.restrictScalars_mem, A, μ, LinearMap.coe_mk,
      AddHom.coe_mk]
    exact ⟨hnzd _, fun h' => I.mul_mem_left f h'⟩
  have hrange : LinearMap.range ψ = B.map A.mkQ := by
    apply le_antisymm
    · rintro _ ⟨h, rfl⟩
      refine ⟨μ h, ?_, rfl⟩
      show f * (h : MvPolynomial σ ℂ) ∈ I ⊔ Ideal.span {f}
      exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self f))
    · rintro _ ⟨b, hb, rfl⟩
      have hb' : (b : MvPolynomial σ ℂ) ∈ I ⊔ Ideal.span {f} := hb
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hb'
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      have hbh : IsWeightedHomogeneous w (b : MvPolynomial σ ℂ) δ := b.2
      have hbδ : (b : MvPolynomial σ ℂ) = weightedHomogeneousComponent w δ y +
          f * weightedHomogeneousComponent w (δ - d) a := by
        rw [← hbh.weightedHomogeneousComponent_same, ← hyz, map_add, component_mul_right w hf,
          mul_comm]
      refine ⟨⟨weightedHomogeneousComponent w (δ - d) a,
        weightedHomogeneousComponent_mem _ _ _⟩, ?_⟩
      simp only [ψ, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
      rw [eq_comm, Submodule.Quotient.eq]
      show b - μ _ ∈ A
      show ((b - μ _ : P) : MvPolynomial σ ℂ) ∈ I
      simp only [μ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sub, hbδ, add_sub_cancel_right]
      exact hI y hy δ
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range ψ)
  have h2 := (Submodule.quotientQuotientEquivQuotient A B hAB).finrank_eq
  have h3 := (LinearMap.quotKerEquivRange ψ).finrank_eq
  rw [hker] at h3
  rw [hrange] at h1 h3
  unfold hilb
  rw [← h2, h3]; exact h1

end Components

section AltSum

variable {τ : Type*}

/-- The difference operator `(D_v f)(γ) = f(γ) - f(γ - v)`. -/
def dOp (v : G →₀ ℤ) (f : (G →₀ ℤ) → ℤ) : (G →₀ ℤ) → ℤ := fun γ => f γ - f (γ - v)

/-- The alternating sum `∑_{T ⊆ s} (-1)^{|T|} f(γ - ∑_{m ∈ T} w m)`. -/
def altSum (w : τ → G →₀ ℤ) (s : Finset τ) (f : (G →₀ ℤ) → ℤ) (γ : G →₀ ℤ) : ℤ :=
  ∑ T ∈ s.powerset, (-1) ^ T.card * f (γ - ∑ m ∈ T, w m)

/-- The alternating sum over the empty set is the function itself. -/
theorem altSum_empty (w : τ → G →₀ ℤ) (f : (G →₀ ℤ) → ℤ) : altSum w ∅ f = f := by
  funext γ; simp [altSum]

/-- Adding a coordinate `a` to the alternating sum applies the difference operator `D_{w a}`. -/
theorem altSum_insert [DecidableEq τ] (w : τ → G →₀ ℤ) {a : τ} {s : Finset τ} (ha : a ∉ s)
    (f : (G →₀ ℤ) → ℤ) : altSum w (insert a s) f = altSum w s (dOp (w a) f) := by
  funext γ
  simp only [altSum, dOp]
  rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT => ?_
  have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
  rw [Finset.card_insert_of_notMem haT, Finset.sum_insert haT, pow_succ]
  have : γ - (w a + ∑ m ∈ T, w m) = γ - ∑ m ∈ T, w m - w a := by abel
  rw [this]; ring

/-- The difference operator commutes with the alternating sum. -/
theorem dOp_altSum (w : τ → G →₀ ℤ) (s : Finset τ) (v : G →₀ ℤ) (f : (G →₀ ℤ) → ℤ) :
    dOp v (altSum w s f) = altSum w s (dOp v f) := by
  funext γ
  simp only [dOp, altSum, ← Finset.sum_sub_distrib, ← mul_sub, sub_right_comm]

/-- The alternating sum over a disjoint union is the iterated alternating sum. -/
theorem altSum_union [DecidableEq τ] (w : τ → G →₀ ℤ) {s t : Finset τ} (hst : Disjoint s t)
    (f : (G →₀ ℤ) → ℤ) : altSum w (s ∪ t) f = altSum w s (altSum w t f) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [altSum_empty]
  | insert _ _ ha ih =>
    rename_i a s
    have has : a ∉ s ∪ t := by
      rw [Finset.mem_union, not_or]
      exact ⟨ha, Finset.disjoint_left.mp hst (Finset.mem_insert_self a s)⟩
    rw [Finset.insert_union, altSum_insert w has, altSum_insert w ha,
      ih (Finset.disjoint_of_subset_left (Finset.subset_insert a s) hst), dOp_altSum]

end AltSum

section Graph

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- The monomials in the free coordinates of weight `γ` that vanish outside `t`. -/
def graphSet (w : τ → G →₀ ℤ) (free : τ → Bool) (t : Finset τ) (γ : G →₀ ℤ) :
    Set ({x : τ // free x = true} →₀ ℕ) :=
  {d | Finsupp.weight (fun y : {x : τ // free x = true} => w y.1) d = γ ∧
    ∀ y : {x : τ // free x = true}, y.1 ∉ t → d y = 0}

/-- The number of elements of `graphSet w free t γ`. -/
def graphCount (w : τ → G →₀ ℤ) (free : τ → Bool) (t : Finset τ) (γ : G →₀ ℤ) : ℤ :=
  ((graphSet w free t γ).ncard : ℤ)

omit [DecidableEq τ] in
/-- For a positive grading, `graphSet` is finite. -/
theorem graphSet_finite (w : τ → G →₀ ℤ) (hw : IsPositiveGrading w) (free : τ → Bool)
    (t : Finset τ) (γ : G →₀ ℤ) : (graphSet w free t γ).Finite := by
  obtain ⟨χ, hχ⟩ := hw
  exact (ProductAux.finite_weight_fiber (fun y : {x : τ // free x = true} => w y.1)
    ⟨χ, fun y => hχ y.1⟩ γ).subset fun d hd => hd.1

/-- For a free coordinate `a ∈ t`, `D_{w a}` sends `graphCount t` to `graphCount (t \ {a})`: a
monomial vanishing outside `t` either has exponent `0` at `a` or is `z_a` times a monomial
vanishing outside `t`. -/
theorem graphCount_step (w : τ → G →₀ ℤ) (hw : IsPositiveGrading w) (free : τ → Bool)
    {a : τ} (ha : free a = true) {t : Finset τ} (hat : a ∈ t) :
    dOp (w a) (graphCount w free t) = graphCount w free (t.erase a) := by
  funext γ
  set a' : {x : τ // free x = true} := ⟨a, ha⟩
  have hsplit : graphSet w free t γ =
      graphSet w free (t.erase a) γ ∪ (· + Finsupp.single a' 1) '' graphSet w free t (γ - w a) := by
    ext d
    simp only [graphSet, Set.mem_union, Set.mem_setOf_eq, Set.mem_image, Finset.mem_erase,
      not_and_or, ne_eq, not_not]
    constructor
    · rintro ⟨hd1, hd2⟩
      by_cases hda : d a' = 0
      · left
        refine ⟨hd1, fun y hy => ?_⟩
        rcases hy with hy | hy
        · have : y = a' := Subtype.ext hy
          rw [this, hda]
        · exact hd2 y hy
      · right
        have hle : Finsupp.single a' 1 ≤ d := by
          rw [Finsupp.single_le_iff]; omega
        refine ⟨d - Finsupp.single a' 1, ⟨?_, fun y hy => ?_⟩, tsub_add_cancel_of_le hle⟩
        · have := Finsupp.weight_sub_single_add (w := fun y : {x : τ // free x = true} => w y.1)
            hda
          rw [hd1] at this
          exact eq_sub_of_add_eq this
        · simp [hd2 y hy]
    · rintro (⟨hd1, hd2⟩ | ⟨e, ⟨he1, he2⟩, rfl⟩)
      · exact ⟨hd1, fun y hy => hd2 y (Or.inr hy)⟩
      · refine ⟨?_, fun y hy => ?_⟩
        · rw [map_add, he1, Finsupp.weight_apply, Finsupp.sum_single_index (by simp), one_smul,
            sub_add_cancel]
        · have hya : y ≠ a' := fun h => hy (h ▸ hat)
          simp [he2 y hy, Finsupp.single_apply, Ne.symm hya]
  have hdisj : Disjoint (graphSet w free (t.erase a) γ)
      ((· + Finsupp.single a' 1) '' graphSet w free t (γ - w a)) := by
    rw [Set.disjoint_left]
    rintro d ⟨_, hd2⟩ ⟨e, _, rfl⟩
    have := hd2 a' (by simp [a'])
    simp at this
  simp only [dOp, graphCount]
  rw [hsplit, Set.ncard_union_eq hdisj (graphSet_finite w hw free _ _)
    ((graphSet_finite w hw free _ _).image _),
    Set.ncard_image_of_injective _ (add_left_injective _)]
  push_cast
  ring

/-- The alternating sum over a set `s ⊆ t` of free coordinates sends `graphCount t` to
`graphCount (t \ s)`. -/
theorem altSum_graphCount (w : τ → G →₀ ℤ) (hw : IsPositiveGrading w) (free : τ → Bool)
    (s : Finset τ) (hs : ∀ x ∈ s, free x = true) (t : Finset τ) (hst : s ⊆ t) :
    altSum w s (graphCount w free t) = graphCount w free (t \ s) := by
  induction s using Finset.induction_on generalizing t with
  | empty => simp [altSum_empty]
  | insert _ _ ha ih =>
    rename_i a s
    have hat : a ∈ t := hst (Finset.mem_insert_self a s)
    rw [altSum_insert w ha, graphCount_step w hw free (hs a (Finset.mem_insert_self a s)) hat,
      ih (fun x hx => hs x (Finset.mem_insert_of_mem hx)) (t.erase a) ?_]
    · rw [Finset.sdiff_insert, Finset.erase_sdiff_comm]
    · intro x hx
      rw [Finset.mem_erase]
      exact ⟨fun h => ha (h ▸ hx), hst (Finset.mem_insert_of_mem hx)⟩

omit [Fintype τ] [DecidableEq τ] in
/-- If no free coordinate lies in `t`, only the monomial `1` vanishes outside `t`. -/
theorem graphCount_of_forall [DecidableEq G] (w : τ → G →₀ ℤ) (free : τ → Bool) (t : Finset τ)
    (ht : ∀ y : {x : τ // free x = true}, y.1 ∉ t) (γ : G →₀ ℤ) :
    graphCount w free t γ = if γ = 0 then 1 else 0 := by
  have : graphSet w free t γ = if γ = 0 then {0} else ∅ := by
    ext d
    simp only [graphSet, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hd1, hd2⟩
      have hd0 : d = 0 := Finsupp.ext fun y => hd2 y (ht y)
      subst hd0
      rw [map_zero] at hd1
      subst hd1; simp
    · intro h
      split_ifs at h with hγ
      · rw [Set.mem_singleton_iff] at h
        subst h hγ
        exact ⟨map_zero _, fun _ _ => rfl⟩
      · exact absurd h (Set.notMem_empty d)
  simp only [graphCount, this]
  split_ifs <;> simp

/-- The map `z_x ↦ z_x` (free `x`), `z_x ↦ p_x` (eliminated `x`). -/
abbrev graphMap (free : τ → Bool) (p : τ → MvPolynomial {x : τ // free x = true} ℂ) :
    MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial {x : τ // free x = true} ℂ :=
  aeval fun x => if h : free x = true then (X ⟨x, h⟩ : MvPolynomial {x : τ // free x = true} ℂ)
    else p x

omit [Fintype τ] [DecidableEq τ] in
/-- The map `graphMap` preserves the degree of homogeneous polynomials. -/
theorem graphMap_homogeneous (w : τ → G →₀ ℤ) (free : τ → Bool)
    (p : τ → MvPolynomial {x : τ // free x = true} ℂ)
    (hp : ∀ x, free x = false →
      IsWeightedHomogeneous (fun y : {x : τ // free x = true} => w y.1) (p x) (w x))
    (ε : G →₀ ℤ) (q : MvPolynomial τ ℂ) (hq : IsWeightedHomogeneous w q ε) :
    IsWeightedHomogeneous (fun y : {x : τ // free x = true} => w y.1) (graphMap free p q) ε := by
  have hX : ∀ x, IsWeightedHomogeneous (fun y : {x : τ // free x = true} => w y.1)
      (if h : free x = true then (X ⟨x, h⟩ : MvPolynomial {x : τ // free x = true} ℂ)
        else p x) (w x) := by
    intro x
    split_ifs with h
    · exact isWeightedHomogeneous_X (R := ℂ) (fun y : {x : τ // free x = true} => w y.1) ⟨x, h⟩
    · exact hp x (by simpa using h)
  rw [q.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro d hd
  rw [aeval_monomial, Finsupp.prod, MvPolynomial.algebraMap_eq]
  have h1 := IsWeightedHomogeneous.prod d.support
    (fun i => (if h : free i = true then (X ⟨i, h⟩ : MvPolynomial {x : τ // free x = true} ℂ)
        else p i) ^ d i) (fun i => d i • w i)
    (fun i _ => (hX i).pow (d i))
  have h2 := (isWeightedHomogeneous_C (fun y : {x : τ // free x = true} => w y.1)
    (coeff d q)).mul h1
  rw [zero_add] at h2
  convert h2 using 1
  rw [← hq (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.sum]

omit [Fintype τ] [DecidableEq τ] in
/-- `graphMap` is the identity on the polynomials in the free coordinates. -/
theorem graphMap_rename (free : τ → Bool) (p : τ → MvPolynomial {x : τ // free x = true} ℂ)
    (y : MvPolynomial {x : τ // free x = true} ℂ) :
    graphMap free p (rename Subtype.val y) = y := by
  have : (graphMap free p).comp (rename Subtype.val) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro y
    simp [graphMap, y.2]
  exact congrArg (fun φ : MvPolynomial _ ℂ →ₐ[ℂ] MvPolynomial _ ℂ => φ y) this

omit [DecidableEq τ] in
/-- The Hilbert function of the kernel of `graphMap` counts the monomials in the free
coordinates. -/
theorem hilb_ker_graph (w : τ → G →₀ ℤ) (hw : IsPositiveGrading w) (free : τ → Bool)
    (p : τ → MvPolynomial {x : τ // free x = true} ℂ)
    (hp : ∀ x, free x = false →
      IsWeightedHomogeneous (fun y : {x : τ // free x = true} => w y.1) (p x) (w x))
    (γ : G →₀ ℤ) :
    hilb w (RingHom.ker (graphMap free p)) γ = (graphSet w free Finset.univ γ).ncard := by
  set wF := fun y : {x : τ // free x = true} => w y.1
  have hwF : IsPositiveGrading wF := by
    obtain ⟨χ, hχ⟩ := hw; exact ⟨χ, fun y => hχ y.1⟩
  set P := gradedPiece w γ
  set Q := gradedPiece wF γ
  let ψ : P →ₗ[ℂ] Q := (graphMap free p).toLinearMap.restrict
    (fun q hq => graphMap_homogeneous w free p hp γ q hq)
  have hsurj : Function.Surjective ψ := by
    intro y
    refine ⟨⟨rename (Subtype.val : {x : τ // free x = true} → τ)
        (y : MvPolynomial {x : τ // free x = true} ℂ),
      ProductAux.isWeightedHomogeneous_rename w Subtype.val
        (show IsWeightedHomogeneous (w ∘ Subtype.val)
          (y : MvPolynomial {x : τ // free x = true} ℂ) γ from y.2)⟩, ?_⟩
    apply Subtype.ext
    exact graphMap_rename free p _
  have hker : LinearMap.ker ψ =
      ((RingHom.ker (graphMap free p)).restrictScalars ℂ).comap P.subtype := by
    ext q
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.restrictScalars_mem, RingHom.mem_ker]
    rw [Subtype.ext_iff, ZeroMemClass.coe_zero]
    exact Iff.rfl
  unfold hilb
  rw [← hker, (LinearMap.quotKerEquivOfSurjective ψ hsurj).finrank_eq]
  have hset : graphSet w free Finset.univ γ = {d | Finsupp.weight wF d = γ} := by
    ext d; simp [graphSet, wF]
  rw [hset]
  show Module.finrank ℂ (weightedHomogeneousSubmodule ℂ wF γ) = _
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  haveI : Fintype {d | Finsupp.weight wF d = γ} :=
    (ProductAux.finite_weight_fiber wF hwF γ).fintype
  rw [(AddMonoidAlgebra.supportedEquivFinsupp _).finrank_eq, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

end Graph

section SliceMonomials

omit [Fintype σ] [DecidableEq σ] in
/-- The extension by zero of an exponent on the coordinates `x ≠ m` vanishes at `m`. -/
theorem mapDomain_val_m (m : σ) (d' : {x : σ // x ≠ m} →₀ ℕ) :
    d'.mapDomain Subtype.val m = 0 := by
  rw [Finsupp.mapDomain_notin_range]
  rintro ⟨x, hx⟩; exact x.2 hx

omit [Fintype σ] [DecidableEq σ] in
/-- The extension by zero of an exponent on the coordinates `x ≠ m` agrees with it there. -/
theorem mapDomain_val_apply (m : σ) (d' : {x : σ // x ≠ m} →₀ ℕ) (x : {x : σ // x ≠ m}) :
    d'.mapDomain Subtype.val x.1 = d' x :=
  Finsupp.mapDomain_apply Subtype.val_injective d' x

omit [Fintype σ] in
/-- Restricting `d' + k e_m` to the coordinates `x ≠ m` gives back `d'`. -/
theorem subtypeDomain_mapDomain_add (m : σ) (d' : {x : σ // x ≠ m} →₀ ℕ) (k : ℕ) :
    (d'.mapDomain Subtype.val + Finsupp.single m k).subtypeDomain (· ≠ m) = d' := by
  ext x
  rw [Finsupp.subtypeDomain_apply, Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm x.2),
    add_zero, mapDomain_val_apply]

omit [Fintype σ] in
/-- An exponent is its restriction to the coordinates `x ≠ m`, extended by zero, plus its
`m`-th entry at `m`. -/
theorem decomp_m (m : σ) (d : σ →₀ ℕ) :
    d = (d.subtypeDomain (· ≠ m)).mapDomain Subtype.val + Finsupp.single m (d m) := by
  ext x
  by_cases hx : x = m
  · subst hx; simp [mapDomain_val_m]
  · rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hx), add_zero,
      mapDomain_val_apply m _ ⟨x, hx⟩, Finsupp.subtypeDomain_apply]

omit [Fintype σ] [DecidableEq σ] in
/-- The weight of an exponent extended by zero from the coordinates `x ≠ m`. -/
theorem weight_mapDomain_val {M : Type*} [AddCommMonoid M] (v : σ → M) (m : σ)
    (d' : {x : σ // x ≠ m} →₀ ℕ) :
    Finsupp.weight v (d'.mapDomain Subtype.val) =
      Finsupp.weight (fun x : {x : σ // x ≠ m} => v x.1) d' := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]

/-- The weight of `k e_x` is `k • v x`. -/
theorem weight_single_one {τ M : Type*} [AddCommMonoid M] (v : τ → M) (x : τ) (k : ℕ) :
    Finsupp.weight v (Finsupp.single x k) = k • v x := by
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (zero_smul ℕ (v x))]

omit [Fintype σ] in
/-- The substitution `z_m ↦ 1` is the identity on the polynomials in the coordinates `x ≠ m`. -/
theorem sliceMap_rename (m : σ) (q : MvPolynomial {x : σ // x ≠ m} ℂ) :
    sliceMap m (rename Subtype.val q) = q := by
  have : (sliceMap m).comp (rename Subtype.val) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro x
    simp [sliceMap, x.2]
  exact congrArg (fun φ : MvPolynomial _ ℂ →ₐ[ℂ] MvPolynomial _ ℂ => φ q) this

omit [Fintype σ] in
/-- The substitution `z_m ↦ 1` sends `z_m` to `1`. -/
theorem sliceMap_X_m (m : σ) : sliceMap m (X m) = 1 := by
  simp [sliceMap]

omit [Fintype σ] in
/-- The substitution `z_m ↦ 1` is surjective. -/
theorem sliceMap_surjective (m : σ) : Function.Surjective (sliceMap m) :=
  fun q => ⟨rename Subtype.val q, sliceMap_rename m q⟩

omit [Fintype σ] in
/-- The substitution `z_m ↦ 1` on a monomial deletes the exponent of `z_m`. -/
theorem sliceMap_monomial (m : σ) (d : σ →₀ ℕ) (a : ℂ) :
    sliceMap m (monomial d a) = monomial (d.subtypeDomain (· ≠ m)) a := by
  conv_lhs => rw [decomp_m m d]
  rw [← mul_one a, ← monomial_mul, map_mul, ← rename_monomial, sliceMap_rename,
    ← X_pow_eq_monomial, map_pow, sliceMap_X_m, one_pow, mul_one, mul_one]

omit [Fintype σ] in
/-- `ρ(weight d) = weight_{ρ∘w}(d|_{x ≠ m})` when `ρ(w m) = 0`. -/
theorem weight_subtypeDomain (w : σ → G →₀ ℤ) (m : σ) (ρ : (G →₀ ℤ) →+ (G →₀ ℤ))
    (hρ : ρ (w m) = 0) (d : σ →₀ ℕ) :
    Finsupp.weight (fun x : {x : σ // x ≠ m} => ρ (w x.1)) (d.subtypeDomain (· ≠ m)) =
      ρ (Finsupp.weight w d) := by
  conv_rhs => rw [decomp_m m d]
  rw [map_add, map_add, weight_single_one, map_nsmul, hρ, smul_zero, add_zero,
    weight_mapDomain_val, Finsupp.weight_apply, Finsupp.weight_apply, map_finsuppSum]
  simp [map_nsmul]

omit [Fintype σ] in
/-- `χ(weight d) = χ(weight of d|_{x ≠ m}) + d_m χ(w m)`. -/
theorem chi_weight_decomp (w : σ → G →₀ ℤ) (m : σ) (χ : (G →₀ ℤ) →+ ℤ) (d : σ →₀ ℕ) :
    χ (Finsupp.weight w d) =
      χ (Finsupp.weight w ((d.subtypeDomain (· ≠ m)).mapDomain Subtype.val)) +
        (d m : ℤ) * χ (w m) := by
  conv_lhs => rw [decomp_m m d]
  rw [map_add, map_add, weight_single_one, map_nsmul, nsmul_eq_mul]

omit [DecidableEq σ] in
/-- For a grading `χ ∘ w` positive on every coordinate, finitely many monomials have
`χ`-degree at most `K`. -/
theorem finite_chi_le (w : σ → G →₀ ℤ) (χ : (G →₀ ℤ) →+ ℤ) (hχ : ∀ x, 0 < χ (w x)) (K : ℤ) :
    {d : σ →₀ ℕ | χ (Finsupp.weight w d) ≤ K}.Finite := by
  set v : σ → ℕ := fun x => (χ (w x)).toNat
  have hv0 : ∀ x, v x ≠ 0 := fun x => by have := hχ x; simp only [v]; omega
  have hcast : ∀ d : σ →₀ ℕ, ((Finsupp.weight v d : ℕ) : ℤ) = χ (Finsupp.weight w d) := by
    intro d
    rw [Finsupp.weight_apply, Finsupp.weight_apply, map_finsuppSum, Finsupp.sum, Finsupp.sum,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_nsmul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
    simp only [v, Int.toNat_of_nonneg (hχ x).le]
  apply (Finsupp.finite_of_nat_weight_le v hv0 K.toNat).subset
  intro d hd
  simp only [Set.mem_setOf_eq] at hd ⊢
  have := hcast d
  omega

end SliceMonomials

section Lift

/-- The exponent of `z_m` in the homogenization at level `N`. -/
def liftExp (w : σ → G →₀ ℤ) (χ : (G →₀ ℤ) →+ ℤ) (m : σ) (N : ℤ)
    (d' : {x : σ // x ≠ m} →₀ ℕ) : ℕ :=
  ((N - χ (Finsupp.weight w (d'.mapDomain Subtype.val))) / χ (w m)).toNat

/-- The homogenization at level `N`: `z^{d'} ↦ z^{d'} z_m^k`, with `k` the largest exponent for
which the `χ`-degree is at most `N`. -/
def liftN (w : σ → G →₀ ℤ) (χ : (G →₀ ℤ) →+ ℤ) (m : σ) (N : ℤ) :
    MvPolynomial {x : σ // x ≠ m} ℂ →ₗ[ℂ] MvPolynomial σ ℂ :=
  AddMonoidAlgebra.mapDomainLinearMap ℂ ℂ
    (fun d' => d'.mapDomain Subtype.val + Finsupp.single m (liftExp w χ m N d'))

omit [Fintype σ] [DecidableEq σ] in
/-- The homogenization at level `N` of a monomial. -/
theorem liftN_monomial (w : σ → G →₀ ℤ) (χ : (G →₀ ℤ) →+ ℤ) (m : σ) (N : ℤ)
    (d' : {x : σ // x ≠ m} →₀ ℕ) (a : ℂ) :
    liftN w χ m N (monomial d' a) =
      monomial (d'.mapDomain Subtype.val + Finsupp.single m (liftExp w χ m N d')) a := by
  rw [← single_eq_monomial, ← single_eq_monomial]
  exact AddMonoidAlgebra.mapDomainLinearMap_single _ _ _

omit [Fintype σ] in
/-- The homogenization at level `N` is a right inverse of the substitution `z_m ↦ 1`. -/
theorem sliceMap_liftN (w : σ → G →₀ ℤ) (χ : (G →₀ ℤ) →+ ℤ) (m : σ) (N : ℤ)
    (q : MvPolynomial {x : σ // x ≠ m} ℂ) : sliceMap m (liftN w χ m N q) = q := by
  induction q using MvPolynomial.induction_on' with
  | monomial d' a => rw [liftN_monomial, sliceMap_monomial, subtypeDomain_mapDomain_add]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

omit [Fintype σ] in
/-- On a monomial of `χ`-degree at most `N`, the homogenization at level `N` of its slice
multiplies it by `z_m^t`, `t = ⌊(N - χ(weight d))/χ(w m)⌋`. -/
theorem liftN_sliceMap_monomial (w : σ → G →₀ ℤ) (χ : (G →₀ ℤ) →+ ℤ) (m : σ)
    (hc : 0 < χ (w m)) (N : ℤ) (d : σ →₀ ℕ) (a : ℂ) (hd : χ (Finsupp.weight w d) ≤ N) :
    liftN w χ m N (sliceMap m (monomial d a)) =
      monomial (d + Finsupp.single m ((N - χ (Finsupp.weight w d)) / χ (w m)).toNat) a := by
  rw [sliceMap_monomial, liftN_monomial]
  congr 1
  have hq : 0 ≤ (N - χ (Finsupp.weight w d)) / χ (w m) := Int.ediv_nonneg (by omega) hc.le
  have hexp : liftExp w χ m N (d.subtypeDomain (· ≠ m)) =
      ((N - χ (Finsupp.weight w d)) / χ (w m)).toNat + d m := by
    simp only [liftExp]
    have h1 := chi_weight_decomp w m χ d
    rw [show N - χ (Finsupp.weight w ((d.subtypeDomain (· ≠ m)).mapDomain Subtype.val)) =
      N - χ (Finsupp.weight w d) + (d m : ℤ) * χ (w m) by rw [h1]; ring,
      Int.add_mul_ediv_right _ _ hc.ne']
    omega
  rw [hexp, Finsupp.single_add, add_comm (Finsupp.single m _) (Finsupp.single m (d m)),
    ← add_assoc, ← decomp_m]

omit [Fintype σ] in
/-- For `p` homogeneous of degree `γ` with `χ γ ≤ N`, the homogenization at level `N` of its slice
is `z_m^t p`. -/
theorem liftN_sliceMap_of_mem (w : σ → G →₀ ℤ) (χ : (G →₀ ℤ) →+ ℤ) (m : σ)
    (hc : 0 < χ (w m)) (N : ℤ) (γ : G →₀ ℤ) (hγ : χ γ ≤ N) (p : MvPolynomial σ ℂ)
    (hp : p ∈ gradedPiece w γ) :
    liftN w χ m N (sliceMap m p) = X m ^ ((N - χ γ) / χ (w m)).toNat * p := by
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdγ : Finsupp.weight w d = γ := hp (mem_support_iff.mp hd)
  rw [liftN_sliceMap_monomial w χ m hc N d _ (hdγ ▸ hγ), hdγ, X_pow_eq_monomial, monomial_mul,
    one_mul, add_comm]

end Lift

section Window

/-- The span of the monomials whose degree lies in `E`. -/
def winSub (w : σ → G →₀ ℤ) (E : Set (G →₀ ℤ)) : Submodule ℂ (MvPolynomial σ ℂ) :=
  restrictSupport ℂ {d : σ →₀ ℕ | Finsupp.weight w d ∈ E}

omit [Fintype σ] [DecidableEq σ] in
/-- Membership in `winSub w E`: every monomial has degree in `E`. -/
theorem mem_winSub (w : σ → G →₀ ℤ) (E : Set (G →₀ ℤ)) (f : MvPolynomial σ ℂ) :
    f ∈ winSub w E ↔ ∀ d ∈ f.support, Finsupp.weight w d ∈ E := by
  rw [winSub, mem_restrictSupport_iff]
  exact ⟨fun h d hd => h hd, fun h d hd => h d hd⟩

omit [Fintype σ] [DecidableEq σ] in
/-- A monomial of degree in `E` lies in `winSub w E`. -/
theorem monomial_mem_winSub (w : σ → G →₀ ℤ) (E : Set (G →₀ ℤ)) (d : σ →₀ ℕ) (a : ℂ)
    (hd : Finsupp.weight w d ∈ E) : monomial d a ∈ winSub w E := by
  rw [winSub, monomial_mem_restrictSupport]
  exact Or.inl hd

omit [Fintype σ] [DecidableEq σ] in
/-- For `γ ∈ E`, the degree-`γ` piece lies in `winSub w E`. -/
theorem gradedPiece_le_winSub (w : σ → G →₀ ℤ) (E : Set (G →₀ ℤ)) {γ : G →₀ ℤ} (hγ : γ ∈ E) :
    gradedPiece w γ ≤ winSub w E := by
  intro f hf
  rw [mem_winSub]
  intro d hd
  rw [hf (mem_support_iff.mp hd)]
  exact hγ

omit [Fintype σ] [DecidableEq σ] in
/-- The components of an element of `winSub w E` of degree outside `E` vanish. -/
theorem component_eq_zero_of_winSub (w : σ → G →₀ ℤ) (E : Set (G →₀ ℤ)) {f : MvPolynomial σ ℂ}
    (hf : f ∈ winSub w E) {γ : G →₀ ℤ} (hγ : γ ∉ E) : weightedHomogeneousComponent w γ f = 0 := by
  apply weightedHomogeneousComponent_eq_zero'
  intro d hd hdγ
  exact hγ (hdγ ▸ (mem_winSub w E f).mp hf d hd)

omit [Fintype σ] [DecidableEq σ] in
/-- A polynomial whose homogeneous components lie in a subspace lies in it. -/
theorem mem_of_components (w : σ → G →₀ ℤ) (V : Submodule ℂ (MvPolynomial σ ℂ))
    (f : MvPolynomial σ ℂ) (h : ∀ γ, weightedHomogeneousComponent w γ f ∈ V) : f ∈ V := by
  rw [← finsum_weightedHomogeneousComponent w f,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp f)]
  exact Submodule.sum_mem _ fun γ _ => h γ

omit [Fintype σ] [DecidableEq σ] in
/-- If finitely many monomials have degree in `E`, then `winSub w E` is finite-dimensional. -/
theorem winSub_finite (w : σ → G →₀ ℤ) (E : Set (G →₀ ℤ))
    (hE : {d : σ →₀ ℕ | Finsupp.weight w d ∈ E}.Finite) : Module.Finite ℂ (winSub w E) := by
  haveI : Finite {d : σ →₀ ℕ | Finsupp.weight w d ∈ E} := hE.to_subtype
  exact Module.Finite.equiv (AddMonoidAlgebra.supportedEquivFinsupp _).symm

open Classical in
omit [DecidableEq σ] in
/-- The dimension of `winSub w E` modulo `I` is the sum of the Hilbert function over `E`. -/
theorem finrank_winSub_quot (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) (E : Set (G →₀ ℤ))
    (hE : {d : σ →₀ ℕ | Finsupp.weight w d ∈ E}.Finite) :
    (Module.finrank ℂ (winSub w E ⧸ (I.restrictScalars ℂ).comap (winSub w E).subtype) : ℤ) =
      ∑ᶠ γ, if γ ∈ E then (hilb w I γ : ℤ) else 0 := by
  classical
  obtain ⟨ι, a, dg, Sa, ha, hSa⟩ := ProductAux.exists_adapted_basis w I hI
  set U := winSub w E
  haveI : Module.Finite ℂ U := winSub_finite w E hE
  set T : Set ι := {x | dg x ∈ E}
  have haU : ∀ x ∈ T, a x ∈ U := fun x hx => gradedPiece_le_winSub w E hx (ha x)
  have hT : T.Finite := by
    let v : T → U := fun x => ⟨a x, haU x x.2⟩
    have hv : LinearIndependent ℂ v := by
      apply LinearIndependent.of_comp U.subtype
      exact a.linearIndependent.comp _ Subtype.val_injective
    exact Set.finite_coe_iff.mp (by exact hv.finite_of_isNoetherian)
  have htop : ∀ f, f ∈ Submodule.span ℂ (a '' Set.univ) := fun f => by
    rw [Set.image_univ, a.span_eq]; trivial
  have hU : U = Submodule.span ℂ (a '' T) := by
    apply le_antisymm
    · intro f hf
      apply mem_of_components w
      intro γ
      by_cases hγ : γ ∈ E
      · have := ProductAux.component_mem_span w a dg ha Set.univ (htop f) γ
        refine Submodule.span_mono (Set.image_mono ?_) this
        rintro x ⟨_, hx⟩
        show dg x ∈ E
        rw [show dg x = γ from hx]; exact hγ
      · rw [component_eq_zero_of_winSub w E hf hγ]; exact zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact haU x hx
  have hW : I.restrictScalars ℂ ⊓ U = Submodule.span ℂ (a '' (T ∩ Sa)) := by
    apply le_antisymm
    · rintro f ⟨hf1, hf2⟩
      apply mem_of_components w
      intro γ
      by_cases hγ : γ ∈ E
      · have := ProductAux.component_mem_span w a dg ha Sa (f := f) (hSa ▸ hf1) γ
        refine Submodule.span_mono (Set.image_mono ?_) this
        rintro x ⟨hx1, hx2⟩
        exact ⟨show dg x ∈ E by rw [show dg x = γ from hx2]; exact hγ, hx1⟩
      · rw [component_eq_zero_of_winSub w E hf2 hγ]; exact zero_mem _
    · apply le_inf
      · rw [hSa]; exact Submodule.span_mono (Set.image_mono Set.inter_subset_right)
      · rw [hU]; exact Submodule.span_mono (Set.image_mono Set.inter_subset_left)
  rw [ProductAux.finrank_quot_span a U (I.restrictScalars ℂ) T Sa hT hU hW]
  -- count the basis vectors of `T \ Sa` by degree
  set FF := (hT.diff (t := Sa)).toFinset
  have hfib : ∀ γ ∈ E, ({x | dg x = γ} \ Sa) = ↑(FF.filter fun x => dg x = γ) := by
    intro γ hγ
    ext x
    simp only [FF, Set.mem_diff, Set.mem_setOf_eq, Finset.coe_filter, Set.Finite.mem_toFinset, T]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1 ▸ hγ, h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
  have hsupp : (Function.support fun γ => if γ ∈ E then (hilb w I γ : ℤ) else 0) ⊆
      ↑(FF.image dg) := by
    intro γ hγ
    rw [Function.mem_support] at hγ
    split_ifs at hγ with hE'
    · rw [ProductAux.hilb_eq_ncard w hw I a dg Sa ha hSa γ] at hγ
      obtain ⟨x, hx1, hx2⟩ := Set.nonempty_of_ncard_ne_zero (by exact_mod_cast hγ)
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.Finite.mem_toFinset, FF]
      exact ⟨x, ⟨show dg x ∈ E by rw [show dg x = γ from hx1]; exact hE', hx2⟩, hx1⟩
    · exact absurd rfl hγ
  rw [finsum_eq_sum_of_support_subset _ hsupp, Set.ncard_eq_toFinset_card _ (hT.diff (t := Sa)),
    Finset.card_eq_sum_card_image dg FF]
  push_cast
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hγE : γ ∈ E := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hγ
    simp only [FF, Set.Finite.mem_toFinset, Set.mem_diff, T, Set.mem_setOf_eq] at hx
    exact hx.1
  rw [if_pos hγE, ProductAux.hilb_eq_ncard w hw I a dg Sa ha hSa γ, hfib γ hγE,
    Set.ncard_coe_finset]

omit [Fintype σ] [DecidableEq σ] in
/-- If every polynomial of degree `γ` lies in `J`, then `hilb w J γ = 0`. -/
theorem hilb_eq_zero_of_le (w : σ → G →₀ ℤ) (J : Ideal (MvPolynomial σ ℂ)) (γ : G →₀ ℤ)
    (h : ∀ p ∈ gradedPiece w γ, p ∈ J) : hilb w J γ = 0 := by
  unfold hilb
  have htop : (J.restrictScalars ℂ).comap (gradedPiece w γ).subtype = ⊤ :=
    eq_top_iff.mpr fun p _ => h p p.2
  haveI := (Submodule.Quotient.subsingleton_iff).mpr htop
  exact Module.finrank_zero_of_subsingleton

omit [Fintype σ] [DecidableEq σ] in
/-- `hilb w J γ = 0` when no monomial has degree `γ`. -/
theorem hilb_eq_zero_of_no_monomial (w : σ → G →₀ ℤ) (J : Ideal (MvPolynomial σ ℂ))
    (γ : G →₀ ℤ) (h : ∀ d : σ →₀ ℕ, Finsupp.weight w d ≠ γ) : hilb w J γ = 0 := by
  apply hilb_eq_zero_of_le
  intro p hp
  have : p = 0 := by
    ext d
    rw [coeff_zero]
    by_contra hd
    exact h d (hp hd)
  rw [this]; exact zero_mem _

omit [DecidableEq σ] in
/-- For each `K`, finitely many degrees `γ` with `χ γ ≤ K` have `hilb w J γ ≠ 0`. -/
theorem finite_hilb_ne_zero (w : σ → G →₀ ℤ) (χ : (G →₀ ℤ) →+ ℤ) (hχ : ∀ x, 0 < χ (w x))
    (J : Ideal (MvPolynomial σ ℂ)) (K : ℤ) :
    {γ | χ γ ≤ K ∧ hilb w J γ ≠ 0}.Finite := by
  apply ((finite_chi_le w χ hχ K).image (Finsupp.weight w)).subset
  rintro γ ⟨hγ1, hγ2⟩
  by_contra hcon
  apply hγ2
  apply hilb_eq_zero_of_no_monomial
  intro d hd
  exact hcon ⟨d, by simp only [Set.mem_setOf_eq]; rw [hd]; exact hγ1, hd⟩

end Window

section Slice

/-- The degrees `γ` with `ρ γ = δ'` and `K - χ(w m) < χ γ ≤ K`. -/
def winE (w : σ → G →₀ ℤ) (m : σ) (ρ : (G →₀ ℤ) →+ (G →₀ ℤ)) (χ : (G →₀ ℤ) →+ ℤ)
    (δ' : G →₀ ℤ) (K : ℤ) : Set (G →₀ ℤ) :=
  {γ | ρ γ = δ' ∧ K - χ (w m) < χ γ ∧ χ γ ≤ K}

omit [Fintype σ] in
/-- The slice of a polynomial whose monomials have `ρ`-degree `δ'` has degree `δ'`. -/
theorem sliceMap_mem_gradedPiece (w : σ → G →₀ ℤ) (m : σ) (ρ : (G →₀ ℤ) →+ (G →₀ ℤ))
    (hρ : ρ (w m) = 0) (δ' : G →₀ ℤ) (f : MvPolynomial σ ℂ)
    (hf : ∀ d ∈ f.support, ρ (Finsupp.weight w d) = δ') :
    sliceMap m f ∈ gradedPiece (fun x : {x : σ // x ≠ m} => ρ (w x.1)) δ' := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [sliceMap_monomial]
  apply isWeightedHomogeneous_monomial
  rw [weight_subtypeDomain w m ρ hρ, hf d hd]

omit [Fintype σ] in
/-- The homogenization at level `K` of a polynomial of `ρ`-degree `δ'` lies in the window. -/
theorem liftN_mem_winSub (w : σ → G →₀ ℤ) (χ : (G →₀ ℤ) →+ ℤ) (hχ : ∀ x, 0 < χ (w x)) (m : σ)
    (ρ : (G →₀ ℤ) →+ (G →₀ ℤ)) (hρ : ρ (w m) = 0) (δ' : G →₀ ℤ) (K : ℤ)
    (q : MvPolynomial {x : σ // x ≠ m} ℂ)
    (hq : q ∈ gradedPiece (fun x : {x : σ // x ≠ m} => ρ (w x.1)) δ')
    (hK : ∀ d' ∈ q.support, χ (Finsupp.weight w (d'.mapDomain Subtype.val)) ≤ K) :
    liftN w χ m K q ∈ winSub w (winE w m ρ χ δ' K) := by
  have hc : 0 < χ (w m) := hχ m
  rw [q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d' hd' => ?_
  rw [liftN_monomial]
  apply monomial_mem_winSub
  refine ⟨?_, ?_⟩
  · rw [← weight_subtypeDomain w m ρ hρ, subtypeDomain_mapDomain_add]
    exact hq (mem_support_iff.mp hd')
  · have hK' := hK d' hd'
    set χ0 := χ (Finsupp.weight w (d'.mapDomain Subtype.val))
    have hx : 0 ≤ (K - χ0) / χ (w m) := Int.ediv_nonneg (by omega) hc.le
    have h1 := Int.mul_ediv_add_emod (K - χ0) (χ (w m))
    have h2 := Int.emod_nonneg (K - χ0) hc.ne'
    have h3 := Int.emod_lt_of_pos (K - χ0) hc
    have he : χ (Finsupp.weight w (d'.mapDomain Subtype.val +
        Finsupp.single m (liftExp w χ m K d'))) = χ0 + (K - χ0) / χ (w m) * χ (w m) := by
      rw [map_add, map_add, weight_single_one, map_nsmul, nsmul_eq_mul, liftExp,
        Int.toNat_of_nonneg hx]
    rw [he]
    constructor <;> nlinarith

omit [Fintype σ] [DecidableEq σ] in
/-- Multiplication by `z_m` moves the window up by `χ(w m)`. -/
theorem X_mul_mem_winSub (w : σ → G →₀ ℤ) (χ : (G →₀ ℤ) →+ ℤ) (m : σ)
    (ρ : (G →₀ ℤ) →+ (G →₀ ℤ)) (hρ : ρ (w m) = 0) (δ' : G →₀ ℤ) (K : ℤ)
    (u : MvPolynomial σ ℂ) (hu : u ∈ winSub w (winE w m ρ χ δ' K)) :
    X m * u ∈ winSub w (winE w m ρ χ δ' (K + χ (w m))) := by
  rw [u.as_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [X, monomial_mul, one_mul]
  apply monomial_mem_winSub
  obtain ⟨h1, h2, h3⟩ := (mem_winSub w _ u).mp hu d hd
  rw [map_add, weight_single_one, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · rw [map_add, hρ, zero_add, h1]
  · rw [map_add]; linarith
  · rw [map_add]; linarith

omit [Fintype σ] in
/-- **The kernel.** A polynomial in a window of width `χ(w m)` whose slice lies in the slice
ideal lies in `I`. -/
theorem mem_of_sliceMap_mem (w : σ → G →₀ ℤ) (χ : (G →₀ ℤ) →+ ℤ) (hχ : ∀ x, 0 < χ (w x))
    (m : σ) (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I)
    (hnzd : ∀ f, X m * f ∈ I → f ∈ I) (K : ℤ) (E : Set (G →₀ ℤ))
    (hE : ∀ γ ∈ E, K - χ (w m) < χ γ ∧ χ γ ≤ K) (f : MvPolynomial σ ℂ)
    (hf : f ∈ winSub w E) (hπ : sliceMap m f ∈ sliceIdeal m I) : f ∈ I := by
  have hc : 0 < χ (w m) := hχ m
  obtain ⟨g, hg, hgf⟩ :=
    (Ideal.mem_map_iff_of_surjective (sliceMap m) (sliceMap_surjective m)).mp hπ
  set s := (weightedHomogeneousComponent_finsupp (w := w) g).toFinset
  set t : ℕ := ∑ γ ∈ s, (χ γ - K).toNat
  have hs : ∀ γ ∈ s, χ γ ≤ K + t * χ (w m) := by
    intro γ hγ
    have h1 : (χ γ - K).toNat ≤ t :=
      Finset.single_le_sum (f := fun γ => (χ γ - K).toNat) (fun _ _ => Nat.zero_le _) hγ
    have h2 : (t : ℤ) ≤ t * χ (w m) := le_mul_of_one_le_right (by positivity) hc
    omega
  have h1 : liftN w χ m (K + t * χ (w m)) (sliceMap m f) = X m ^ t * f := by
    rw [f.as_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd1, hd2⟩ := hE _ ((mem_winSub w E f).mp hf d hd)
    have ht : ((K + t * χ (w m) - χ (Finsupp.weight w d)) / χ (w m)).toNat = t := by
      rw [show K + t * χ (w m) - χ (Finsupp.weight w d) =
        (K - χ (Finsupp.weight w d)) + t * χ (w m) by ring, Int.add_mul_ediv_right _ _ hc.ne',
        Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add, Int.toNat_natCast]
    rw [liftN_sliceMap_monomial w χ m hc _ d _ (by nlinarith), ht, X_pow_eq_monomial,
      monomial_mul, one_mul, add_comm (Finsupp.single m t)]
  have h2 : liftN w χ m (K + t * χ (w m)) (sliceMap m g) ∈ I := by
    rw [← finsum_weightedHomogeneousComponent w g,
      finsum_eq_sum _ (weightedHomogeneousComponent_finsupp g), map_sum, map_sum]
    refine Ideal.sum_mem _ fun γ hγ => ?_
    rw [liftN_sliceMap_of_mem w χ m hc _ γ (hs γ hγ) _ (weightedHomogeneousComponent_mem _ _ _)]
    exact I.mul_mem_left _ (hI g hg γ)
  rw [hgf, h1] at h2
  have key : ∀ n : ℕ, X m ^ n * f ∈ I → f ∈ I := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact fun h => ih (hnzd _ (by rw [← mul_assoc, ← pow_succ']; exact h))
  exact key t h2

/-- A bound on the `χ`-degrees of the lifts of the monomials of `ρ`-degree `δ'`. -/
theorem exists_lift_bound (w : σ → G →₀ ℤ) (χ : (G →₀ ℤ) →+ ℤ) (m : σ)
    (ρ : (G →₀ ℤ) →+ (G →₀ ℤ))
    (hpos : IsPositiveGrading (fun x : {x : σ // x ≠ m} => ρ (w x.1))) (δ' : G →₀ ℤ) :
    ∃ K0 : ℤ, ∀ q ∈ gradedPiece (fun x : {x : σ // x ≠ m} => ρ (w x.1)) δ', ∀ d' ∈ q.support,
      χ (Finsupp.weight w (d'.mapDomain Subtype.val)) ≤ K0 := by
  have hD := ProductAux.finite_weight_fiber (fun x : {x : σ // x ≠ m} => ρ (w x.1)) hpos δ'
  set g : ({x : σ // x ≠ m} →₀ ℕ) → ℤ :=
    fun d' => |χ (Finsupp.weight w (d'.mapDomain Subtype.val))| with hg
  refine ⟨∑ d' ∈ hD.toFinset, g d', ?_⟩
  intro q hq d' hd'
  have hmem : d' ∈ hD.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact hq (mem_support_iff.mp hd')
  have h1 : g d' ≤ ∑ d' ∈ hD.toFinset, g d' :=
    Finset.single_le_sum (fun _ _ => abs_nonneg _) hmem
  exact (le_abs_self _).trans h1

open Classical in
/-- **The window identity.** For `K ≥ K0`, with `K0` a bound as in `exists_lift_bound`, the sum
of the Hilbert function of `I` over the window `winE w m ρ χ δ' K` is the Hilbert function of
the slice at `δ'`. -/
theorem window_eq (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w) (m : σ)
    (ρ : (G →₀ ℤ) →+ (G →₀ ℤ)) (hρ : ρ (w m) = 0) (I : Ideal (MvPolynomial σ ℂ))
    (hI : IsHomogeneousIdeal w I) (hnzd : ∀ f, X m * f ∈ I → f ∈ I)
    (χ : (G →₀ ℤ) →+ ℤ) (hχ : ∀ x, 0 < χ (w x)) (δ' : G →₀ ℤ) (K0 : ℤ)
    (hK0 : ∀ q ∈ gradedPiece (fun x : {x : σ // x ≠ m} => ρ (w x.1)) δ', ∀ d' ∈ q.support,
      χ (Finsupp.weight w (d'.mapDomain Subtype.val)) ≤ K0)
    (K : ℤ) (hK : K0 ≤ K) :
    (∑ᶠ γ, if γ ∈ winE w m ρ χ δ' K then (hilb w I γ : ℤ) else 0) =
      hilb (fun x : {x : σ // x ≠ m} => ρ (w x.1)) (sliceIdeal m I) δ' := by
  have hE : {d : σ →₀ ℕ | Finsupp.weight w d ∈ winE w m ρ χ δ' K}.Finite :=
    (finite_chi_le w χ hχ K).subset fun d hd => hd.2.2
  rw [← finrank_winSub_quot w hw I hI _ hE]
  congr 1
  set U := winSub w (winE w m ρ χ δ' K)
  set V0 := gradedPiece (fun x : {x : σ // x ≠ m} => ρ (w x.1)) δ'
  set W := ((sliceIdeal m I).restrictScalars ℂ).comap V0.subtype
  have hUV : ∀ f ∈ U, sliceMap m f ∈ V0 := fun f hf =>
    sliceMap_mem_gradedPiece w m ρ hρ δ' f fun d hd => ((mem_winSub w _ f).mp hf d hd).1
  let πU : U →ₗ[ℂ] V0 := (sliceMap m).toLinearMap.restrict hUV
  let Φ : U →ₗ[ℂ] V0 ⧸ W := W.mkQ ∘ₗ πU
  have hker : LinearMap.ker Φ = (I.restrictScalars ℂ).comap U.subtype := by
    ext f
    simp only [Φ, πU, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.restrictScalars_mem, W, LinearMap.restrict_apply,
      AlgHom.toLinearMap_apply]
    constructor
    · exact mem_of_sliceMap_mem w χ hχ m I hI hnzd K _ (fun γ hγ => hγ.2) f f.2
    · exact fun h => Ideal.mem_map_of_mem _ h
  have hsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W y
    refine ⟨⟨liftN w χ m K v, liftN_mem_winSub w χ hχ m ρ hρ δ' K v v.2
      fun d' hd' => (hK0 v v.2 d' hd').trans hK⟩, ?_⟩
    simp only [Φ, πU, LinearMap.coe_comp, Function.comp_apply]
    congr 1
    apply Subtype.ext
    exact sliceMap_liftN w χ m K _
  unfold hilb
  rw [← hker]
  exact (LinearMap.quotKerEquivOfSurjective Φ hsurj).finrank_eq

omit [Fintype σ] in
/-- **Stabilization.** In the class `δ'`, every polynomial of `χ`-degree at least
`K0 + χ(w m)`, with `K0` a bound as in `exists_lift_bound`, lies in `I + (z_m)`. -/
theorem hilb_sup_X_eq_zero (w : σ → G →₀ ℤ) (m : σ)
    (ρ : (G →₀ ℤ) →+ (G →₀ ℤ)) (hρ : ρ (w m) = 0) (I : Ideal (MvPolynomial σ ℂ))
    (hI : IsHomogeneousIdeal w I) (hnzd : ∀ f, X m * f ∈ I → f ∈ I)
    (χ : (G →₀ ℤ) →+ ℤ) (hχ : ∀ x, 0 < χ (w x)) (δ' : G →₀ ℤ) (K0 : ℤ)
    (hK0 : ∀ q ∈ gradedPiece (fun x : {x : σ // x ≠ m} => ρ (w x.1)) δ', ∀ d' ∈ q.support,
      χ (Finsupp.weight w (d'.mapDomain Subtype.val)) ≤ K0)
    (γ : G →₀ ℤ) (hγ1 : ρ γ = δ') (hγ2 : K0 + χ (w m) ≤ χ γ) :
    hilb w (I ⊔ Ideal.span {X m}) γ = 0 := by
  apply hilb_eq_zero_of_le
  intro p hp
  have hpV : sliceMap m p ∈ gradedPiece (fun x : {x : σ // x ≠ m} => ρ (w x.1)) δ' :=
    sliceMap_mem_gradedPiece w m ρ hρ δ' p fun d hd => by rw [hp (mem_support_iff.mp hd), hγ1]
  set u := liftN w χ m (χ γ - χ (w m)) (sliceMap m p)
  have hu : u ∈ winSub w (winE w m ρ χ δ' (χ γ - χ (w m))) :=
    liftN_mem_winSub w χ hχ m ρ hρ δ' _ _ hpV fun d' hd' => (hK0 _ hpV d' hd').trans (by omega)
  have hXu : X m * u ∈ winSub w (winE w m ρ χ δ' (χ γ)) := by
    have := X_mul_mem_winSub w χ m ρ hρ δ' _ u hu
    rwa [sub_add_cancel] at this
  have hp' : p ∈ winSub w (winE w m ρ χ δ' (χ γ)) :=
    gradedPiece_le_winSub w (winE w m ρ χ δ' (χ γ))
      (show γ ∈ winE w m ρ χ δ' (χ γ) from ⟨hγ1, by linarith [hχ m], le_refl _⟩) hp
  have hf : p - X m * u ∈ I := by
    refine mem_of_sliceMap_mem w χ hχ m I hI hnzd (χ γ) _ (fun γ' hγ' => hγ'.2)
      _ (Submodule.sub_mem _ hp' hXu) ?_
    rw [map_sub, map_mul, sliceMap_X_m, one_mul, sliceMap_liftN, sub_self]
    exact zero_mem _
  rw [show p = (p - X m * u) + X m * u by ring]
  exact Submodule.add_mem _ (Ideal.mem_sup_left hf)
    (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))

open Classical in
/-- **The class sum.** The Hilbert function of `I + (z_m)`, summed over the class `δ'`, is the
Hilbert function of the slice at `δ'`, and the sum has finitely many nonzero terms. -/
theorem slice_class_sum (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w) (m : σ)
    (ρ : (G →₀ ℤ) →+ (G →₀ ℤ)) (hρ : ρ (w m) = 0)
    (hpos : IsPositiveGrading (fun x : {x : σ // x ≠ m} => ρ (w x.1)))
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I)
    (hnzd : ∀ f, X m * f ∈ I → f ∈ I) (δ' : G →₀ ℤ) :
    (Function.support fun γ => if ρ γ = δ' then
        (hilb w (I ⊔ Ideal.span {X m}) γ : ℤ) else 0).Finite ∧
      (∑ᶠ γ, if ρ γ = δ' then (hilb w (I ⊔ Ideal.span {X m}) γ : ℤ) else 0) =
        hilb (fun x : {x : σ // x ≠ m} => ρ (w x.1)) (sliceIdeal m I) δ' := by
  obtain ⟨χ, hχ⟩ := hw
  set c := χ (w m)
  have hc : 0 < c := hχ m
  obtain ⟨K0, hK0⟩ := exists_lift_bound w χ m ρ hpos δ'
  set K := K0 + c
  have hJ : ∀ γ, (hilb w (I ⊔ Ideal.span {X m}) γ : ℤ) = hilb w I γ - hilb w I (γ - w m) := by
    intro γ
    have := hilb_sup_span w ⟨χ, hχ⟩ I hI (X m) (w m) (isWeightedHomogeneous_X ℂ w m) hnzd γ
    omega
  have hstab : ∀ γ, ρ γ = δ' → K ≤ χ γ → hilb w (I ⊔ Ideal.span {X m}) γ = 0 := fun γ h1 h2 =>
    hilb_sup_X_eq_zero w m ρ hρ I hI hnzd χ hχ δ' K0 hK0 γ h1 h2
  have hfin : ∀ (L : Ideal (MvPolynomial σ ℂ)) (K' : ℤ),
      {γ | χ γ ≤ K' ∧ hilb w L γ ≠ 0}.Finite :=
    fun L K' => finite_hilb_ne_zero w χ hχ L K'
  set A : (G →₀ ℤ) → ℤ := fun γ => if ρ γ = δ' ∧ χ γ ≤ K then (hilb w I γ : ℤ) else 0
  set B : (G →₀ ℤ) → ℤ :=
    fun γ => if ρ γ = δ' ∧ χ γ ≤ K then (hilb w I (γ - w m) : ℤ) else 0
  set A' : (G →₀ ℤ) → ℤ := fun γ => if ρ γ = δ' ∧ χ γ ≤ K - c then (hilb w I γ : ℤ) else 0
  set Wn : (G →₀ ℤ) → ℤ := fun γ => if γ ∈ winE w m ρ χ δ' K then (hilb w I γ : ℤ) else 0
  have hA : (Function.support A).Finite := (hfin I K).subset fun γ hγ => by
    simp only [A, Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hγ
    obtain ⟨⟨_, h2⟩, h3⟩ := hγ
    exact ⟨h2, by exact_mod_cast h3⟩
  have hA' : (Function.support A').Finite := (hfin I (K - c)).subset fun γ hγ => by
    simp only [A', Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hγ
    obtain ⟨⟨_, h2⟩, h3⟩ := hγ
    exact ⟨h2, by exact_mod_cast h3⟩
  have hB : (Function.support B).Finite :=
    ((hfin I (K - c)).preimage (f := fun γ => γ - w m) sub_left_injective.injOn).subset
      fun γ hγ => by
        simp only [B, Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hγ
        obtain ⟨⟨_, h2⟩, h3⟩ := hγ
        refine ⟨?_, by exact_mod_cast h3⟩
        show χ (γ - w m) ≤ K - c
        rw [map_sub]; linarith
  have hWn : (Function.support Wn).Finite := (hfin I K).subset fun γ hγ => by
    simp only [Wn, Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hγ
    obtain ⟨⟨_, _, h2⟩, h3⟩ := hγ
    exact ⟨h2, by exact_mod_cast h3⟩
  constructor
  · apply (hfin (I ⊔ Ideal.span {X m}) K).subset
    intro γ hγ
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hγ
    obtain ⟨h1, h2⟩ := hγ
    refine ⟨?_, by exact_mod_cast h2⟩
    by_contra h3
    exact h2 (by rw [hstab γ h1 (by linarith)]; rfl)
  · have h1 : (∑ᶠ γ, if ρ γ = δ' then (hilb w (I ⊔ Ideal.span {X m}) γ : ℤ) else 0) =
        ∑ᶠ γ, (A γ - B γ) := by
      refine finsum_congr fun γ => ?_
      simp only [A, B]
      by_cases h1 : ρ γ = δ'
      · by_cases h2 : χ γ ≤ K
        · rw [if_pos h1, if_pos ⟨h1, h2⟩, if_pos ⟨h1, h2⟩, hJ]
        · rw [if_pos h1, if_neg (fun h => h2 h.2), if_neg (fun h => h2 h.2),
            hstab γ h1 (by linarith)]
          simp
      · rw [if_neg h1, if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1), sub_zero]
    have h2 : ∑ᶠ γ, B γ = ∑ᶠ γ, A' γ := by
      rw [← finsum_comp_equiv (Equiv.addRight (w m))]
      refine finsum_congr fun γ => ?_
      simp only [B, A', Equiv.coe_addRight, map_add, hρ, add_zero, add_sub_cancel_right]
      by_cases h3 : ρ γ = δ' ∧ χ γ ≤ K - c
      · rw [if_pos ⟨h3.1, by linarith [h3.2]⟩, if_pos h3]
      · rw [if_neg (fun h => h3 ⟨h.1, by linarith [h.2]⟩), if_neg h3]
    have h3 : ∑ᶠ γ, A γ = ∑ᶠ γ, A' γ + ∑ᶠ γ, Wn γ := by
      rw [← finsum_add_distrib hA' hWn]
      refine finsum_congr fun γ => ?_
      simp only [A, A', Wn, winE, Set.mem_setOf_eq]
      by_cases h4 : ρ γ = δ'
      · by_cases h5 : χ γ ≤ K - c
        · rw [if_pos ⟨h4, by linarith⟩, if_pos ⟨h4, h5⟩, if_neg (fun h => by linarith [h.2.1]),
            add_zero]
        · by_cases h6 : χ γ ≤ K
          · rw [if_pos ⟨h4, h6⟩, if_neg (fun h => h5 h.2), if_pos ⟨h4, by linarith, h6⟩,
              zero_add]
          · rw [if_neg (fun h => h6 h.2), if_neg (fun h => h5 h.2),
              if_neg (fun h => h6 h.2.2), add_zero]
      · rw [if_neg (fun h => h4 h.1), if_neg (fun h => h4 h.1), if_neg (fun h => h4 h.1),
          add_zero]
    rw [h1, finsum_sub_distrib hA hB, h2, h3, add_sub_cancel_left]
    exact window_eq w ⟨χ, hχ⟩ m ρ hρ I hI hnzd χ hχ δ' K0 hK0 K (le_add_of_nonneg_right hc.le)

/-- If `z_m` is a nonzerodivisor on `ℂ[z]/I`, for a positive grading and a homogeneous ideal `I`,
then `𝒦(I)(γ) = ∑_{T ⊆ σ ∖ {m}} (-1)^{|T|} hilb(I + (z_m))(γ - ∑_{x ∈ T} w_x)`. -/
theorem kPoly_eq_sum_erase (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w) (m : σ)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I)
    (hnzd : ∀ f, X m * f ∈ I → f ∈ I) (γ : G →₀ ℤ) :
    kPoly w I γ = ∑ T ∈ (Finset.univ.erase m).powerset,
      (-1) ^ T.card * (hilb w (I ⊔ Ideal.span {X m}) (γ - ∑ x ∈ T, w x) : ℤ) := by
  have h1 : kPoly w I = altSum w Finset.univ (fun γ => (hilb w I γ : ℤ)) := rfl
  have h2 : altSum w Finset.univ (fun γ => (hilb w I γ : ℤ)) =
      altSum w (Finset.univ.erase m) (dOp (w m) (fun γ => (hilb w I γ : ℤ))) := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ m)]
    exact altSum_insert w (Finset.notMem_erase m _) _
  have h3 : dOp (w m) (fun γ => (hilb w I γ : ℤ)) =
      fun γ => (hilb w (I ⊔ Ideal.span {X m}) γ : ℤ) := by
    funext γ
    have := hilb_sup_span w hw I hI (X m) (w m) (isWeightedHomogeneous_X ℂ w m) hnzd γ
    simp only [dOp]
    omega
  rw [h1, h2, h3]
  rfl

end Slice

end KTheory

/-- **Lemma 17.1 (slice).** Let `z_m` be a nonzerodivisor on `ℂ[z]/I`, `ρ` a homomorphism with
`ρ(w_m) = 0` for which the grading `ρ ∘ w` of the other coordinates is positive. Then the image of
`𝒦(ℂ[z]/I)` under `ρ` is the `K`-polynomial of the slice for the grading `ρ ∘ w`. -/
theorem kPush_slice (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w) (m : σ)
    (ρ : (G →₀ ℤ) →+ (G →₀ ℤ)) (hρ : ρ (w m) = 0)
    (hpos : IsPositiveGrading (fun x : {x : σ // x ≠ m} => ρ (w x.1)))
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I)
    (hnzd : ∀ f, X m * f ∈ I → f ∈ I) :
    kPush ρ w I = kPoly (fun x : {x : σ // x ≠ m} => ρ (w x.1)) (sliceIdeal m I) := by
  classical
  funext δ'
  set F : (G →₀ ℤ) → (G →₀ ℤ) → ℤ :=
    fun δ γ => if ρ γ = δ then (hilb w (I ⊔ Ideal.span {X m}) γ : ℤ) else 0 with hFdef
  have hF : ∀ δ, (Function.support (F δ)).Finite ∧ ∑ᶠ γ, F δ γ =
      hilb (fun x : {x : σ // x ≠ m} => ρ (w x.1)) (sliceIdeal m I) δ :=
    fun δ => KTheory.slice_class_sum w hw m ρ hρ hpos I hI hnzd δ
  have hshift : ∀ (δ v : G →₀ ℤ), (Function.support fun γ => F δ (γ - v)).Finite :=
    fun δ v => ((hF δ).1.preimage (f := fun γ => γ - v) sub_left_injective.injOn).subset
      fun γ hγ => hγ
  have h1 : kPush ρ w I δ' = ∑ᶠ γ, ∑ T ∈ (Finset.univ.erase m).powerset,
      (-1) ^ T.card * F (δ' - ρ (∑ x ∈ T, w x)) (γ - ∑ x ∈ T, w x) := by
    unfold kPush
    refine finsum_congr fun γ => ?_
    rw [finsum_eq_if, KTheory.kPoly_eq_sum_erase w hw m I hI hnzd γ]
    by_cases h : ρ γ = δ'
    · rw [if_pos h]
      refine Finset.sum_congr rfl fun T _ => ?_
      simp [hFdef, map_sub, h]
    · rw [if_neg h]
      symm
      refine Finset.sum_eq_zero fun T _ => ?_
      simp only [hFdef, map_sub, sub_left_inj, if_neg h, mul_zero]
  have h2 : ∀ T : Finset σ, ∑ᶠ γ, (-1) ^ T.card * F (δ' - ρ (∑ x ∈ T, w x)) (γ - ∑ x ∈ T, w x) =
      (-1) ^ T.card * (hilb (fun x : {x : σ // x ≠ m} => ρ (w x.1)) (sliceIdeal m I)
        (δ' - ρ (∑ x ∈ T, w x)) : ℤ) := by
    intro T
    rw [← mul_finsum' _ _ (hshift _ _)]
    congr 1
    have := finsum_comp_equiv (Equiv.subRight (∑ x ∈ T, w x)) (f := F (δ' - ρ (∑ x ∈ T, w x)))
    simp only [Equiv.subRight_apply] at this
    rw [this]
    exact (hF _).2
  rw [h1, finsum_sum_comm _ _ (fun T _ => (hshift (δ' - ρ (∑ x ∈ T, w x)) (∑ x ∈ T, w x)).subset
    fun γ hγ => right_ne_zero_of_mul hγ)]
  simp_rw [h2]
  unfold kPoly
  apply Finset.sum_nbij' (fun T => T.subtype (· ≠ m))
    (fun T' => T'.map (Function.Embedding.subtype _))
  · intro T _; simp
  · intro T' _
    rw [Finset.mem_powerset]
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩
  · intro T hT
    exact Finset.subtype_map_of_mem fun x hx =>
      (Finset.mem_erase.mp (Finset.mem_powerset.mp hT hx)).1
  · intro T' _
    ext y
    simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype,
      Subtype.val_inj, exists_eq_right]
  · intro T hT
    have hall : ∀ x ∈ T, x ≠ m := fun x hx => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT hx)).1
    rw [Finset.card_subtype, Finset.filter_true_of_mem hall, map_sum]
    congr 3
    conv_lhs => rw [← Finset.subtype_map_of_mem hall]
    rw [Finset.sum_map]
    rfl

/-- **The graph of a polynomial map.** Split the coordinates into free ones (`free x = true`) and
eliminated ones, and let `g` send `z_x` to itself for free `x` and to `p_x` for eliminated `x`,
where `p_x` is a polynomial in the free coordinates, homogeneous of degree `w_x`. Then
`𝒦(ℂ[z]/ker g) = ∏_{x eliminated} (1 - e^{w_x})`. -/
theorem kPoly_ker_graph [DecidableEq G] {τ : Type*} [Fintype τ] [DecidableEq τ] (w : τ → G →₀ ℤ)
    (hw : IsPositiveGrading w) (free : τ → Bool)
    (p : τ → MvPolynomial {x : τ // free x = true} ℂ)
    (hp : ∀ x, free x = false →
      IsWeightedHomogeneous (fun y : {x : τ // free x = true} => w y.1) (p x) (w x)) :
    kPoly w (RingHom.ker (aeval (R := ℂ) fun x =>
        if h : free x = true then (X ⟨x, h⟩ : MvPolynomial {x : τ // free x = true} ℂ)
        else p x)) =
      oneSubProdF (Finset.univ.filter fun x => free x = false) w := by
  funext γ
  set Fr : Finset τ := Finset.univ.filter fun x => free x = true
  set El : Finset τ := Finset.univ.filter fun x => free x = false
  have hfun : (fun γ => (hilb w (RingHom.ker (KTheory.graphMap free p)) γ : ℤ)) =
      KTheory.graphCount w free Finset.univ :=
    funext fun γ => by rw [KTheory.hilb_ker_graph w hw free p hp γ]; rfl
  have hu : (Finset.univ : Finset τ) = El ∪ Fr := by
    ext x; cases h : free x <;> simp [El, Fr, h]
  have hdisj : Disjoint El Fr := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [El, Fr, Finset.mem_filter] at hx hx'
    rw [hx.2] at hx'; exact Bool.false_ne_true hx'.2
  show KTheory.altSum w Finset.univ
    (fun γ => (hilb w (RingHom.ker (KTheory.graphMap free p)) γ : ℤ)) γ = _
  rw [hfun, hu, KTheory.altSum_union w hdisj,
    KTheory.altSum_graphCount w hw free Fr (by simp [Fr]) _ Finset.subset_union_right]
  have h0 : KTheory.graphCount w free ((El ∪ Fr) \ Fr) = fun γ => if γ = 0 then 1 else 0 :=
    funext (KTheory.graphCount_of_forall w free _ (by intro y; simp [Fr, y.2]))
  rw [h0]
  simp only [KTheory.altSum, oneSubProdF]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [sub_eq_zero, eq_comm]

/-- **(K1).** For a homogeneous `f` of degree `d` that is a nonzerodivisor on `ℂ[z]/I`,
`𝒦(I + (f)) = (1 - e^{d}) 𝒦(I)`. -/
theorem kPoly_sup_span (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) (f : MvPolynomial σ ℂ)
    (d : G →₀ ℤ) (hf : IsWeightedHomogeneous w f d) (hnzd : ∀ g, f * g ∈ I → g ∈ I) (δ : G →₀ ℤ) :
    kPoly w (I ⊔ Ideal.span {f}) δ = kPoly w I δ - kPoly w I (δ - d) := by
  have h := KTheory.hilb_sup_span w hw I hI f d hf hnzd
  unfold kPoly
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h1 := h (δ - ∑ m ∈ T, w m)
  rw [sub_right_comm] at h1
  rw [← mul_sub]
  congr 1
  omega

/-- **(K3).** An automorphism of `ℂ[z]` that preserves the degree of every homogeneous polynomial
preserves the Hilbert function. -/
theorem hilb_map_algEquiv (w : σ → G →₀ ℤ) (φ : MvPolynomial σ ℂ ≃ₐ[ℂ] MvPolynomial σ ℂ)
    (hφ : ∀ (δ : G →₀ ℤ) (f : MvPolynomial σ ℂ), IsWeightedHomogeneous w f δ →
      IsWeightedHomogeneous w (φ f) δ)
    (I : Ideal (MvPolynomial σ ℂ)) : hilb w (I.map φ) = hilb w I := by
  funext γ
  set P := gradedPiece w γ
  have hcomp : ∀ f, weightedHomogeneousComponent w γ (φ f) =
      φ (weightedHomogeneousComponent w γ f) :=
    fun f => KTheory.component_map w w φ.toLinearMap hφ f γ
  have hto : ∀ f ∈ P, φ f ∈ P := fun f hf => hφ γ f hf
  have hinv : ∀ g ∈ P, φ.symm g ∈ P := by
    intro g hg
    have h1 : φ (weightedHomogeneousComponent w γ (φ.symm g)) = φ (φ.symm g) := by
      rw [← hcomp, AlgEquiv.apply_symm_apply]
      exact IsWeightedHomogeneous.weightedHomogeneousComponent_same hg
    rw [← φ.injective h1]
    exact weightedHomogeneousComponent_mem _ _ _
  let e : P ≃ₗ[ℂ] P :=
    { toFun := fun f => ⟨φ f, hto f f.2⟩
      invFun := fun g => ⟨φ.symm g, hinv g g.2⟩
      map_add' := fun f g => by ext; simp
      map_smul' := fun c f => by ext; simp
      left_inv := fun f => by ext; simp
      right_inv := fun g => by ext; simp }
  unfold hilb
  symm
  refine (Submodule.Quotient.equiv _ _ e ?_).finrank_eq
  ext g
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.restrictScalars_mem]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact Ideal.mem_map_of_mem _ hf
  · intro hg
    rw [Ideal.mem_map_of_equiv] at hg
    obtain ⟨x, hx, hxg⟩ := hg
    refine ⟨⟨φ.symm g, hinv g g.2⟩, ?_, ?_⟩
    · show φ.symm (g : MvPolynomial σ ℂ) ∈ I
      rw [← hxg]; simpa using hx
    · ext; simp [e]

end

end Geo
