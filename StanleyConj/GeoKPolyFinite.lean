import StanleyConj.GeoKTheory

/-!
# The `K`-polynomial has finite support

`kPoly_support_finite`: for a positive grading and a homogeneous ideal, the `K`-polynomial has
finite support, that is, it is a Laurent polynomial. It is a consequence of Hilbert's syzygy
theorem, which gives a finite free resolution, and [KM05, Def. 1.2.2] defines `𝒦` through one.
The proof here is the Hilbert–Serre induction in the multigraded setting. It is used by
`mdeg_extSum` in `GeoProductMdeg.lean` and by the walls in `GeoKWalls*.lean`.

By strong induction on the number of variables, and inside it by Noetherian induction on the
homogeneous ideal `I` (`ℂ[σ]` is Noetherian, so `>` is well founded on its ideals), for a variable
`z_m`:

* `hilb I δ = hilb (I + (z_m)) δ + hilb (I : z_m) (δ - w_m)`, from the exact sequence
  `0 → (ℂ[σ]/(I : z_m))(-w_m) → ℂ[σ]/I → ℂ[σ]/(I + (z_m)) → 0` (multiplication by `z_m`);
* `ℂ[σ]/(I + (z_m))` is `ℂ[σ ∖ m]/J` for the ideal `J` of the remaining variables, with the
  restricted weights, so its `K`-polynomial has finite support by induction on the variables;
* if `z_m` is a nonzerodivisor on `ℂ[σ]/I`, then `𝒦(I)` is the `K`-polynomial of `J` in the
  remaining variables; otherwise `I ⊊ (I : z_m)`, and `(I : z_m)` has finite support by Noetherian
  induction, and `𝒦(I)` is a sum of shifts and difference operators of finitely supported
  functions.

**Sources.** [KM05] A. Knutson and E. Miller, *Gröbner geometry of Schubert polynomials*,
Ann. of Math. 161 (2005), arXiv:math/0110058v3: Definition 1.2.2 (the `K`-polynomial of a finitely
generated graded module, through a free resolution) and the remark after it that for a positive
grading it is the numerator of the Hilbert series.

## Proofs in this file (namespace `KPolyFinite`)

* `hilb_sup_colon`: multiplication by a homogeneous `f` of degree `d` maps the degree-`(δ - d)`
  piece onto `((I + (f)) ∩ S_δ)/(I ∩ S_δ)`, with kernel `(I : f) ∩ S_{δ-d}`. Summed over subsets
  of coordinates this gives `kPoly_sup_colon`.
* `hilb_eq_hilb_comap`: if `z_m ∈ J`, the map `q ↦ q` from the degree-`δ` piece of `ℂ[σ ∖ m]` to
  that of `ℂ[σ]/J` is onto, since `p - p(z', 0) ∈ (z_m)` (`sub_rename_zeroMap_mem`), and its
  kernel is the contraction `J'` in degree `δ`. With the reindexing of subsets
  (`sum_powerset_erase`) this gives `kPoly_of_X_mem` and, from `KTheory.kPoly_eq_sum_erase`,
  `kPoly_of_nzd`.
* `main`: the double induction.
-/

open MvPolynomial

namespace Geo

variable {σ G : Type*} [Fintype σ] [DecidableEq σ]

namespace KPolyFinite

section Colon

omit [Fintype σ] [DecidableEq σ] in
/-- The ideal quotient `(I : f)` of a homogeneous ideal by a homogeneous `f` is homogeneous. -/
theorem isHomogeneousIdeal_colon (w : σ → G →₀ ℤ) {I : Ideal (MvPolynomial σ ℂ)}
    (hI : IsHomogeneousIdeal w I) {f : MvPolynomial σ ℂ} {d : G →₀ ℤ}
    (hf : IsWeightedHomogeneous w f d) : IsHomogeneousIdeal w (I.colon (Ideal.span {f})) := by
  intro g hg γ
  rw [Ideal.mem_colon_span_singleton] at hg ⊢
  have := hI _ hg (γ + d)
  rwa [KTheory.component_mul_right w hf, add_sub_cancel_right] at this

omit [Fintype σ] [DecidableEq σ] in
/-- `I + (f)` is homogeneous for a homogeneous ideal `I` and a homogeneous `f`. -/
theorem isHomogeneousIdeal_sup_span (w : σ → G →₀ ℤ) {I : Ideal (MvPolynomial σ ℂ)}
    (hI : IsHomogeneousIdeal w I) {f : MvPolynomial σ ℂ} {d : G →₀ ℤ}
    (hf : IsWeightedHomogeneous w f d) : IsHomogeneousIdeal w (I ⊔ Ideal.span {f}) := by
  intro g hg γ
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hg
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  rw [map_add, KTheory.component_mul_right w hf]
  exact add_mem (Ideal.mem_sup_left (hI y hy γ))
    (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f)))

omit [Fintype σ] [DecidableEq σ] in
/-- Every ideal `I` of `ℂ[z]` is contained in its ideal quotient `(I : f)` by any polynomial `f`. -/
theorem le_colon (I : Ideal (MvPolynomial σ ℂ)) (f : MvPolynomial σ ℂ) :
    I ≤ I.colon (Ideal.span {f}) := fun _ hg =>
  Ideal.mem_colon_span_singleton.mpr (I.mul_mem_right f hg)

omit [DecidableEq σ] in
/-- **Hilbert function of `I + (f)` and `(I : f)`.** For a homogeneous ideal `I` and a homogeneous
`f` of degree `d`,
`hilb(I + (f))(δ) + hilb(I : f)(δ - d) = hilb I δ`: multiplication by `f` maps the degree-`(δ - d)`
piece onto `((I + (f)) ∩ S_δ)/(I ∩ S_δ)`, with kernel `(I : f) ∩ S_{δ-d}`. -/
theorem hilb_sup_colon (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) (f : MvPolynomial σ ℂ)
    (d : G →₀ ℤ) (hf : IsWeightedHomogeneous w f d) (δ : G →₀ ℤ) :
    hilb w (I ⊔ Ideal.span {f}) δ + hilb w (I.colon (Ideal.span {f})) (δ - d) = hilb w I δ := by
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
  have hker : LinearMap.ker ψ =
      ((I.colon (Ideal.span {f})).restrictScalars ℂ).comap P'.subtype := by
    ext h
    simp only [ψ, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.restrictScalars_mem, A, μ, LinearMap.coe_mk,
      AddHom.coe_mk, Ideal.mem_colon_span_singleton]
    rw [mul_comm]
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
        rw [← hbh.weightedHomogeneousComponent_same, ← hyz, map_add,
          KTheory.component_mul_right w hf, mul_comm]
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

omit [DecidableEq σ] in
/-- **`K`-polynomial of `I + (z_m)` and `(I : z_m)`.** For a homogeneous ideal `I` and a
coordinate `z_m`,
`𝒦(I)(γ) = 𝒦(I + (z_m))(γ) + 𝒦(I : z_m)(γ - w_m)`. -/
theorem kPoly_sup_colon (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w) (m : σ)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) (γ : G →₀ ℤ) :
    kPoly w I γ = kPoly w (I ⊔ Ideal.span {X m}) γ +
      kPoly w (I.colon (Ideal.span {(X m : MvPolynomial σ ℂ)})) (γ - w m) := by
  unfold kPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← mul_add]
  congr 1
  have h := hilb_sup_colon w hw I hI (X m) (w m) (isWeightedHomogeneous_X ℂ w m)
    (γ - ∑ x ∈ T, w x)
  rw [sub_right_comm] at h
  omega

end Colon

section Reduce

/-- The substitution `z_m ↦ 0`. -/
noncomputable def zeroMap (m : σ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial {x : σ // x ≠ m} ℂ :=
  aeval fun x => if h : x = m then 0 else X ⟨x, h⟩

omit [Fintype σ] in
/-- `z_m ↦ 0` is the identity on the polynomials in the coordinates `x ≠ m`. -/
theorem zeroMap_rename (m : σ) (q : MvPolynomial {x : σ // x ≠ m} ℂ) :
    zeroMap m (rename Subtype.val q) = q := by
  have : (zeroMap m).comp (rename Subtype.val) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro x
    simp [zeroMap, x.2]
  exact congrArg (fun φ : MvPolynomial _ ℂ →ₐ[ℂ] MvPolynomial _ ℂ => φ q) this

omit [Fintype σ] in
/-- `z_m ↦ 0` sends `z_m` to `0`. -/
theorem zeroMap_X_m (m : σ) : zeroMap m (X m) = 0 := by
  simp [zeroMap]

omit [Fintype σ] in
/-- `z_m ↦ 0` on a monomial. -/
theorem zeroMap_monomial (m : σ) (d : σ →₀ ℕ) (a : ℂ) :
    zeroMap m (monomial d a) =
      if d m = 0 then monomial (d.subtypeDomain (· ≠ m)) a else 0 := by
  conv_lhs => rw [KTheory.decomp_m m d]
  rw [← mul_one a, ← monomial_mul, map_mul, ← rename_monomial, zeroMap_rename,
    ← X_pow_eq_monomial, map_pow, zeroMap_X_m]
  split_ifs with h
  · rw [h, pow_zero, mul_one, mul_one]
  · rw [zero_pow h, mul_zero]

omit [Fintype σ] in
/-- `p - p(z', 0)` lies in `(z_m)`. -/
theorem sub_rename_zeroMap_mem (m : σ) (p : MvPolynomial σ ℂ) :
    p - rename Subtype.val (zeroMap m p) ∈ Ideal.span {X m} := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [zeroMap_monomial]
    split_ifs with h
    · have hd : (d.subtypeDomain (· ≠ m)).mapDomain Subtype.val = d := by
        conv_rhs => rw [KTheory.decomp_m m d]
        rw [h, Finsupp.single_zero, add_zero]
      rw [rename_monomial, hd, sub_self]
      exact zero_mem _
    · rw [map_zero, sub_zero, KTheory.decomp_m m d, ← mul_one a, ← monomial_mul,
        ← rename_monomial, ← X_pow_eq_monomial]
      exact Ideal.mul_mem_left _ _
        (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _ (Nat.pos_of_ne_zero h))
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hp hq

omit [Fintype σ] in
/-- The weight of the restriction of an exponent with `d m = 0` to the coordinates `x ≠ m`. -/
theorem weight_subtypeDomain_of_eq_zero (w : σ → G →₀ ℤ) (m : σ) (d : σ →₀ ℕ) (h : d m = 0) :
    Finsupp.weight (fun x : {x : σ // x ≠ m} => w x.1) (d.subtypeDomain (· ≠ m)) =
      Finsupp.weight w d := by
  conv_rhs => rw [KTheory.decomp_m m d]
  rw [map_add, KTheory.weight_single_one, h, zero_smul, add_zero, KTheory.weight_mapDomain_val]

omit [Fintype σ] in
/-- `z_m ↦ 0` preserves the degree of homogeneous polynomials. -/
theorem zeroMap_homogeneous (w : σ → G →₀ ℤ) (m : σ) {p : MvPolynomial σ ℂ} {δ : G →₀ ℤ}
    (hp : IsWeightedHomogeneous w p δ) :
    IsWeightedHomogeneous (fun x : {x : σ // x ≠ m} => w x.1) (zeroMap m p) δ := by
  rw [p.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro d hd
  rw [zeroMap_monomial]
  split_ifs with h
  · apply isWeightedHomogeneous_monomial
    rw [weight_subtypeDomain_of_eq_zero w m d h]
    exact hp (mem_support_iff.mp hd)
  · exact isWeightedHomogeneous_zero _ _ _

omit [Fintype σ] [DecidableEq σ] in
/-- `rename f` respects the weighted homogeneous components, for the weights `w` and `w ∘ f`.
A copy of `Degeneration.weightedHomogeneousComponent_rename` (`GeoDegeneration.lean`), which this
file does not import. -/
theorem weightedHomogeneousComponent_rename {τ υ : Type*} (f : τ → υ) (w : υ → G →₀ ℤ)
    (γ : G →₀ ℤ) (φ : MvPolynomial τ ℂ) :
    weightedHomogeneousComponent w γ (rename f φ) =
      rename f (weightedHomogeneousComponent (fun m => w (f m)) γ φ) := by
  have hw : ∀ d : τ →₀ ℕ, Finsupp.weight w (d.mapDomain f) =
      Finsupp.weight (fun m => w (f m)) d := by
    intro d
    rw [Finsupp.weight_apply, Finsupp.weight_apply,
      Finsupp.sum_mapDomain_index (h := fun i (c : ℕ) => c • w i) (fun _ => zero_smul _ _)
        (fun _ _ _ => add_smul _ _ _)]
  induction φ using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [rename_monomial]
    by_cases h : Finsupp.weight (fun m => w (f m)) d = γ
    · rw [IsWeightedHomogeneous.weightedHomogeneousComponent_same
          (isWeightedHomogeneous_monomial _ _ _ ((hw d).trans h)),
        IsWeightedHomogeneous.weightedHomogeneousComponent_same
          (isWeightedHomogeneous_monomial _ _ _ h), rename_monomial]
    · rw [IsWeightedHomogeneous.weightedHomogeneousComponent_ne _
          (isWeightedHomogeneous_monomial _ _ _ rfl)
          (fun h' => h ((hw d).symm.trans h'.symm)),
        IsWeightedHomogeneous.weightedHomogeneousComponent_ne _
          (isWeightedHomogeneous_monomial _ _ _ rfl) (fun h' => h h'.symm), map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]

omit [Fintype σ] [DecidableEq σ] in
/-- The contraction of a homogeneous ideal along `rename f` is homogeneous for `w ∘ f`. A copy of
`Degeneration.isHomogeneousIdeal_comap_rename` (`GeoDegeneration.lean`). -/
theorem isHomogeneousIdeal_comap_rename {τ υ : Type*} (f : τ → υ) (w : υ → G →₀ ℤ)
    (P : Ideal (MvPolynomial υ ℂ)) (hP : IsHomogeneousIdeal w P) :
    IsHomogeneousIdeal (fun m => w (f m)) (P.comap (rename f)) := by
  intro g hg γ
  rw [Ideal.mem_comap] at hg ⊢
  have := hP _ hg γ
  rwa [weightedHomogeneousComponent_rename] at this

omit [Fintype σ] in
/-- **Variable reduction.** If `z_m ∈ J`, the Hilbert function of `J` is that of its contraction
`J'` to the polynomial ring in the coordinates `x ≠ m`, with the restricted weights. -/
theorem hilb_eq_hilb_comap (w : σ → G →₀ ℤ) (m : σ) (J : Ideal (MvPolynomial σ ℂ))
    (hJ : X m ∈ J) (δ : G →₀ ℤ) :
    hilb w J δ = hilb (fun x : {x : σ // x ≠ m} => w x.1)
      (J.comap (rename (Subtype.val : {x : σ // x ≠ m} → σ))) δ := by
  set w' := fun x : {x : σ // x ≠ m} => w x.1
  set P := gradedPiece w δ
  set P' := gradedPiece w' δ
  set A := (J.restrictScalars ℂ).comap P.subtype
  let ρ : P' →ₗ[ℂ] P := (rename (R := ℂ) (Subtype.val : {x : σ // x ≠ m} → σ)).toLinearMap.restrict
    (fun q hq => ProductAux.isWeightedHomogeneous_rename w Subtype.val hq)
  let ψ : P' →ₗ[ℂ] P ⧸ A := A.mkQ ∘ₗ ρ
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective A y
    refine ⟨⟨zeroMap m p, zeroMap_homogeneous w m p.2⟩, ?_⟩
    simp only [ψ, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    show ((ρ _ - p : P) : MvPolynomial σ ℂ) ∈ J
    have h := (Ideal.span_singleton_le_iff_mem J).mpr hJ (sub_rename_zeroMap_mem m (p : _))
    rw [← neg_sub]
    exact neg_mem h
  have hker : LinearMap.ker ψ =
      ((J.comap (rename (Subtype.val : {x : σ // x ≠ m} → σ))).restrictScalars ℂ).comap
        P'.subtype := by
    ext q
    simp only [ψ, ρ, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.restrictScalars_mem, A, LinearMap.restrict_apply,
      Ideal.mem_comap]
    rfl
  unfold hilb
  rw [← hker, (LinearMap.quotKerEquivOfSurjective ψ hsurj).finrank_eq]

/-- Subsets of `σ ∖ {m}` correspond to subsets of the subtype `{x // x ≠ m}`. -/
theorem sum_powerset_erase (m : σ) (v : σ → G →₀ ℤ) (h : (G →₀ ℤ) → ℤ) (γ : G →₀ ℤ) :
    ∑ T ∈ (Finset.univ.erase m).powerset, (-1) ^ T.card * h (γ - ∑ x ∈ T, v x) =
      ∑ T ∈ (Finset.univ : Finset {x : σ // x ≠ m}).powerset,
        (-1) ^ T.card * h (γ - ∑ x ∈ T, v x.1) := by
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
    rw [Finset.card_subtype, Finset.filter_true_of_mem hall]
    congr 3
    conv_lhs => rw [← Finset.subtype_map_of_mem hall]
    rw [Finset.sum_map]
    rfl

/-- If `z_m ∈ J`, the alternating sum over the coordinates other than `m` of the Hilbert function
of `J` is the `K`-polynomial of the contraction `J'` in the coordinates `x ≠ m`. -/
theorem altSum_erase_eq_kPoly (w : σ → G →₀ ℤ) (m : σ) (J : Ideal (MvPolynomial σ ℂ))
    (hJ : X m ∈ J) (γ : G →₀ ℤ) :
    ∑ T ∈ (Finset.univ.erase m).powerset, (-1) ^ T.card * (hilb w J (γ - ∑ x ∈ T, w x) : ℤ) =
      kPoly (fun x : {x : σ // x ≠ m} => w x.1)
        (J.comap (rename (Subtype.val : {x : σ // x ≠ m} → σ))) γ := by
  rw [sum_powerset_erase m w (fun δ => (hilb w J δ : ℤ)) γ]
  unfold kPoly
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [hilb_eq_hilb_comap w m J hJ]

/-- If `z_m ∈ J`, then `𝒦(J)(γ) = 𝒦(J')(γ) - 𝒦(J')(γ - w_m)` for the contraction `J'` of `J` to
the coordinates `x ≠ m`. -/
theorem kPoly_of_X_mem (w : σ → G →₀ ℤ) (m : σ) (J : Ideal (MvPolynomial σ ℂ))
    (hJ : X m ∈ J) (γ : G →₀ ℤ) :
    kPoly w J γ = kPoly (fun x : {x : σ // x ≠ m} => w x.1)
        (J.comap (rename (Subtype.val : {x : σ // x ≠ m} → σ))) γ -
      kPoly (fun x : {x : σ // x ≠ m} => w x.1)
        (J.comap (rename (Subtype.val : {x : σ // x ≠ m} → σ))) (γ - w m) := by
  set H : (G →₀ ℤ) → ℤ := fun δ => (hilb w J δ : ℤ)
  have h1 : kPoly w J = KTheory.altSum w Finset.univ H := rfl
  have h2 : KTheory.altSum w Finset.univ H =
      KTheory.altSum w (Finset.univ.erase m) (KTheory.dOp (w m) H) := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ m)]
    exact KTheory.altSum_insert w (Finset.notMem_erase m _) _
  have h3 : ∀ δ, KTheory.altSum w (Finset.univ.erase m) H δ =
      kPoly (fun x : {x : σ // x ≠ m} => w x.1)
        (J.comap (rename (Subtype.val : {x : σ // x ≠ m} → σ))) δ :=
    fun δ => altSum_erase_eq_kPoly w m J hJ δ
  rw [h1, h2, ← KTheory.dOp_altSum]
  show KTheory.altSum w (Finset.univ.erase m) H γ -
    KTheory.altSum w (Finset.univ.erase m) H (γ - w m) = _
  rw [h3, h3]

/-- If `z_m` is a nonzerodivisor on `ℂ[z]/I`, then `𝒦(I)` is the `K`-polynomial of the
contraction of `I + (z_m)` to the coordinates `x ≠ m`. -/
theorem kPoly_of_nzd (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w) (m : σ)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I)
    (hnzd : ∀ f, X m * f ∈ I → f ∈ I) (γ : G →₀ ℤ) :
    kPoly w I γ = kPoly (fun x : {x : σ // x ≠ m} => w x.1)
      ((I ⊔ Ideal.span {X m}).comap (rename (Subtype.val : {x : σ // x ≠ m} → σ))) γ := by
  rw [KTheory.kPoly_eq_sum_erase w hw m I hI hnzd γ,
    altSum_erase_eq_kPoly w m _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))]

end Reduce

section Support

/-- `γ ↦ f γ - f (γ - v)` has finite support if `f` has. -/
theorem support_dOp_finite {f : (G →₀ ℤ) → ℤ} (hf : (Function.support f).Finite)
    (v : G →₀ ℤ) : (Function.support fun γ => f γ - f (γ - v)).Finite := by
  apply (hf.union (hf.preimage (f := fun γ => γ - v) sub_left_injective.injOn)).subset
  intro γ hγ
  simp only [Function.mem_support, ne_eq, Set.mem_union, Set.mem_preimage] at hγ ⊢
  by_contra hc
  push_neg at hc
  rw [hc.1, hc.2, sub_zero] at hγ
  exact hγ rfl

/-- `γ ↦ f γ + g (γ - v)` has finite support if `f` and `g` have. -/
theorem support_add_shift_finite {f g : (G →₀ ℤ) → ℤ} (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite) (v : G →₀ ℤ) :
    (Function.support fun γ => f γ + g (γ - v)).Finite := by
  apply (hf.union (hg.preimage (f := fun γ => γ - v) sub_left_injective.injOn)).subset
  intro γ hγ
  simp only [Function.mem_support, ne_eq, Set.mem_union, Set.mem_preimage] at hγ ⊢
  by_contra hc
  push_neg at hc
  rw [hc.1, hc.2, add_zero] at hγ
  exact hγ rfl

omit [DecidableEq σ] in
/-- With no coordinates, the `K`-polynomial vanishes outside `0`. -/
theorem kPoly_support_finite_of_isEmpty [IsEmpty σ] (w : σ → G →₀ ℤ)
    (I : Ideal (MvPolynomial σ ℂ)) : (Function.support (kPoly w I)).Finite := by
  apply (Set.finite_singleton 0).subset
  intro γ hγ
  rw [Set.mem_singleton_iff]
  by_contra h0
  apply hγ
  have hu : (Finset.univ : Finset σ) = ∅ := Finset.univ_eq_empty
  have hh : hilb w I γ = 0 := by
    apply KTheory.hilb_eq_zero_of_no_monomial
    intro d hd
    have : d = 0 := Finsupp.ext fun x => isEmptyElim x
    rw [this, map_zero] at hd
    exact h0 hd.symm
  simp [kPoly, hu, hh]

end Support

universe u

/-- For every `n`, every finite type `τ` of `n` coordinates, every positive grading `w` of `ℂ[τ]`
and every `w`-homogeneous ideal `I`, the `K`-polynomial `𝒦(I)` has finite support. -/
theorem main (n : ℕ) : ∀ {τ : Type u} [Fintype τ] [DecidableEq τ], Fintype.card τ = n →
    ∀ (w : τ → G →₀ ℤ), IsPositiveGrading w → ∀ (I : Ideal (MvPolynomial τ ℂ)),
      IsHomogeneousIdeal w I → (Function.support (kPoly w I)).Finite := by
  induction n with
  | zero =>
    intro τ _ _ hcard w _ I _
    haveI : IsEmpty τ := Fintype.card_eq_zero_iff.mp hcard
    exact kPoly_support_finite_of_isEmpty w I
  | succ n ih =>
    intro τ _ _ hcard w hw I hI
    obtain ⟨m⟩ : Nonempty τ := Fintype.card_pos_iff.mp (by omega)
    have hw' : IsPositiveGrading (fun x : {x : τ // x ≠ m} => w x.1) := by
      obtain ⟨χ, hχ⟩ := hw
      exact ⟨χ, fun x => hχ x.1⟩
    have hcard' : Fintype.card {x : τ // x ≠ m} = n := by
      have := Fintype.card_subtype_compl (fun x : τ => x = m)
      rw [Fintype.card_subtype_eq] at this
      rw [show Fintype.card {x : τ // x ≠ m} = Fintype.card {x : τ // ¬ x = m} from rfl, this,
        hcard]
      omega
    have hX : ∀ J : Ideal (MvPolynomial τ ℂ), IsHomogeneousIdeal w J → X m ∈ J →
        (Function.support (kPoly w J)).Finite := by
      intro J hJ hXJ
      have h := ih hcard' (fun x : {x : τ // x ≠ m} => w x.1) hw'
        (J.comap (rename (Subtype.val : {x : τ // x ≠ m} → τ)))
        (isHomogeneousIdeal_comap_rename Subtype.val w J hJ)
      rw [show kPoly w J = fun γ => _ from funext (kPoly_of_X_mem w m J hXJ)]
      exact support_dOp_finite h (w m)
    revert hI
    refine WellFoundedGT.induction
      (motive := fun I => IsHomogeneousIdeal w I → (Function.support (kPoly w I)).Finite) I ?_
    intro I IH hI
    by_cases hC : I.colon (Ideal.span {(X m : MvPolynomial τ ℂ)}) = I
    · have hnzd : ∀ f, X m * f ∈ I → f ∈ I := by
        intro f hf
        rw [← hC, Ideal.mem_colon_span_singleton, mul_comm]
        exact hf
      rw [show kPoly w I = _ from funext (kPoly_of_nzd w hw m I hI hnzd)]
      exact ih hcard' _ hw' _ (isHomogeneousIdeal_comap_rename Subtype.val w _
        (isHomogeneousIdeal_sup_span w hI (isWeightedHomogeneous_X ℂ w m)))
    · have hlt : I < I.colon (Ideal.span {(X m : MvPolynomial τ ℂ)}) :=
        lt_of_le_of_ne (le_colon I (X m)) (Ne.symm hC)
      have hC' := IH _ hlt (isHomogeneousIdeal_colon w hI (isWeightedHomogeneous_X ℂ w m))
      have hJ := hX _ (isHomogeneousIdeal_sup_span w hI (isWeightedHomogeneous_X ℂ w m))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      rw [show kPoly w I = _ from funext (kPoly_sup_colon w hw m I hI)]
      exact support_add_shift_finite hJ hC' (w m)

end KPolyFinite

/-- For a positive grading and a homogeneous ideal, the `K`-polynomial has finite support. This
is the fact that the numerator of the Hilbert series is a Laurent polynomial, which [KM05,
Def. 1.2.2] has from a finite free resolution. It is proved here by induction on the variables. -/
theorem kPoly_support_finite (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) :
    (Function.support (kPoly w I)).Finite :=
  KPolyFinite.main _ rfl w hw I hI

end Geo
